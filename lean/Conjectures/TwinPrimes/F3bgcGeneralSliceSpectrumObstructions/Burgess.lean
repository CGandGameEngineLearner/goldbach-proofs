import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Directions
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
The collision graph. A maximal independent set and its complement
dominate one another in a graph with no isolated vertices.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s h : ℕ} {p Q : R} {C : Finset R}

theorem graph_cut (E : Ix b → Ix b → Prop) (hs : ∀ i j, E i j → E j i)
    (hn : ∀ i, ¬E i i) (hd : ∀ i, ∃ j, E i j) :
    ∃ T : Finset (Ix b), T.card = b ∧ ∀ i ∈ T, ∃ j ∉ T, E i j := by
  let ind := fun A : Finset (Ix b) => ∀ i ∈ A, ∀ j ∈ A, ¬ E i j
  let F := univ.filter ind
  have he : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _,by simp [ind]⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image F Finset.card ⟨_,he⟩
  have hi := (mem_filter.mp ha).2
  have h₁ (i : Ix b) (h : i ∈ A) : ∃ j ∉ A, E i j := by
    obtain ⟨j,hj⟩ := hd i
    exact ⟨j,fun h' => hi i h j h' hj,hj⟩
  have h₂ (i : Ix b) (h : i ∈ Aᶜ) : ∃ j ∉ Aᶜ, E i j := by
    have h' := mem_compl.mp h
    by_contra! hh
    have hr (j : Ix b) (hj : j ∈ A) : ¬ E i j := hh j (by simpa using hj)
    have hj : insert i A ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,fun u hu v hv => ?_⟩
      rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv₁
      · exact hn _
      · exact hr _ hv₁
      · exact fun h => hr _ hu₁ (hs _ _ h)
      · exact hi _ hu₁ _ hv₁
    have hw := hmax _ hj
    rw [card_insert_of_notMem h'] at hw
    omega
  have h₃ : ∃ B : Finset (Ix b), b ≤ B.card ∧ ∀ i ∈ B, ∃ j ∉ B, E i j := by
    by_cases h : b ≤ A.card
    · exact ⟨A,h,h₁⟩
    exact ⟨Aᶜ,by rw [card_compl,Fintype.card_fin]; omega,h₂⟩
  obtain ⟨B,hb,he⟩ := h₃
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hb
  refine ⟨T,hc,fun i hi => ?_⟩
  obtain ⟨j,hj,he⟩ := he _ (ht hi)
  exact ⟨j,fun h => hj (ht h),he⟩

structure Funds (n k b s : ℕ) : Prop extends Scales n k b s where
  indices : (2*b)*(2^b*2^b) ≤ 3^k
  binary : 2^(2*b) ≤ 3^k
  distinct : ∀ Q : R, Q ≠ 0 → Q.natDegree ≤ 20*n → cost (b*2^b) Q ≤ (3:ℝ)^k

structure Target (n s : ℕ) (Q : R) : Prop where
  mon : Q.Monic
  sf : Squarefree Q
  upper : Q.natDegree ≤ 20*n
  large : ∀ p : R, Irreducible p → p ∣ Q → 30000*s ≤ p.natDegree

def Separate (Q : R) (C : Finset R) :=
  ∀ p : R, Irreducible p → p ∣ Q → ∀ x ∈ C, ∀ y ∈ C, p ∣ x-y → x = y

def edge (p : R) (C : Finset R) (w : Word b h) (i j : Ix b) :=
  i ≠ j ∧ ∃ x ∈ C, ∃ y ∈ C, p ∣ val w i+x-(val w j+y)

theorem edge_symm (p : R) (C : Finset R) (w : Word b h) (i j : Ix b)
    (he : edge p C w i j) : edge p C w j i := by
  obtain ⟨hne,x,hx,y,hy,he⟩ := he
  exact ⟨hne.symm,y,hy,x,hx,by rw [← neg_sub]; exact dvd_neg.mpr he⟩

def possible (p : R) (C : Finset R) (w : Word b h) :=
  univ.filter (fun u : Letter h => ∃ j, ∃ x ∈ C, ∃ y ∈ C, p ∣ u.val+x-(val w j+y))

theorem possible_bound (a : Funds n k b s) (hc : C.card ≤ 2^b) (hp : 30000*s ≤ p.natDegree)
    (w : Word b (200000*s)) : (possible p C w).card ≤ 3^(k+170000*s) := by
  let tags := (univ : Finset (Ix b)) ×ˢ (C ×ˢ C)
  have ht : tags.card ≤ 3^k := by
    unfold tags
    rw [card_product,card_univ,Fintype.card_fin,card_product]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hc)).trans a.indices
  refine cover (j := 170000*s)
    (fun u t => p ∣ u.val+t.2.1-(val w t.1+t.2.2)) ht ?_ ?_ le_rfl
  · intro u hu
    obtain ⟨j,x,hx,y,hy,he⟩ := (mem_filter.mp hu).2
    exact ⟨(j,x,y),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩,he⟩
  intro t _ T hT
  rw [← card_image_of_injective T (Subtype.val_injective : Function.Injective
    (fun u : Letter (200000*s) => u.val))]
  refine (count_class (d := p) (H := 200000*s) (image_subset_iff.mpr fun u _ => u.property) ?_).trans
    (nPow (by omega))
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have he := dvd_sub (hT _ hx).2 (hT _ hy).2
  rwa [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at he


def crosses (p : R) (C : Finset R) (T : Finset (Ix b)) (w : Word b h) :=
  ∀ i ∈ T, ∃ j ∉ T, edge p C w i j

theorem possible_fixed {T : Finset (Ix b)} {w v : Word b h} (hw : crosses p C T w)
    (he : ∀ j ∉ T, w j = v j) (i : Ix b) (hi : i ∈ T) :
    w i ∈ possible p C v := by
  obtain ⟨j,hj,_,x,hx,y,hy,h⟩ := hw i hi
  unfold SliceShift.val at h
  rw [he j hj] at h
  exact mem_filter.mpr ⟨mem_univ _,j,x,hx,y,hy,h⟩

theorem words_fiber (a : Funds n k b s) (hc : C.card ≤ 2^b) (hp : 30000*s ≤ p.natDegree)
    {T : Finset (Ix b)} (ht : T.card = b) {S : Finset (Word b (200000*s))}
    (hs : ∀ w ∈ S, crosses p C T w)
    (he : ∀ w ∈ S, ∀ v ∈ S, ∀ j ∉ T, w j = v j) :
    S.card ≤ 3^((k+170000*s)*b) := by
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [h]
  let P := possible p C v
  let φ := fun (w : Word b (200000*s)) (i : T) => w i
  have h₁ : Set.MapsTo φ (S : Set (Word b (200000*s)))
      (Fintype.piFinset fun _ : T => P) :=
    fun w hw => Fintype.mem_piFinset.mpr (fun i => possible_fixed (hs w hw)
      (he _ hw _ hv) i i.property)
  have h₂ : Set.InjOn φ (S : Set (Word b (200000*s))) := by
    intro w hw u hu he'
    funext i
    by_cases h : i ∈ T
    · exact congrFun he' ⟨i,h⟩
    exact he _ hw _ hu i h
  refine (card_le_card_of_injOn φ h₁ h₂).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe,ht,pow_mul]
  exact Nat.pow_le_pow_left (possible_bound a hc hp v) b

theorem words_cross (a : Funds n k b s) (hc : C.card ≤ 2^b) (hp : 30000*s ≤ p.natDegree)
    {T : Finset (Ix b)} (ht : T.card = b) {S : Finset (Word b (200000*s))}
    (hs : ∀ w ∈ S, crosses p C T w) : S.card ≤ 3^((370000*s+k)*b) := by
  let φ := fun (w : Word b (200000*s)) (i : ↥(Tᶜ)) => w i
  have hu : (univ : Finset (↥(Tᶜ) → Letter (200000*s))).card ≤ 3^(200000*s*b) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,card_compl,
      Fintype.card_fin,ht,vCard,show 2*b-b = b by omega,← pow_mul]
  refine pack φ (fun _ _ => mem_univ _) hu (j := (k+170000*s)*b) ?_ (by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  intro y _
  refine words_fiber a hc hp ht (fun _ hw => hs _ (mem_filter.mp hw).1) ?_
  intro w hw v hv i hi
  exact congrFun ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) ⟨i,mem_compl.mpr hi⟩

def tangled (p : R) (C : Finset R) (w : Word b h) := ∀ i, ∃ j, edge p C w i j

theorem tangled_card (a : Funds n k b s) (hc : C.card ≤ 2^b) (hp : 30000*s ≤ p.natDegree)
    {S : Finset (Word b (200000*s))} (hs : ∀ w ∈ S, tangled p C w) :
    S.card ≤ 3^(k+(370000*s+k)*b) := by
  have hu : (univ : Finset (Finset (Ix b))).card ≤ 3^k := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
    exact a.binary
  refine cover (fun w T => T.card = b ∧ crosses p C T w) hu ?_ ?_ le_rfl
  · intro w hw
    obtain ⟨T,ht,he⟩ := graph_cut _ (edge_symm p C w) (fun i h => h.1 rfl) (hs w hw)
    exact ⟨T,mem_univ _,ht,he⟩
  intro T _ V hV
  rcases V.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  exact words_cross a hc hp (hV w hw).2.1 (fun _ hv => (hV _ hv).2.2)

def crowded (Q : R) (C : Finset R) (w : Word b h) :=
  ∃ p : R, p.Monic ∧ Irreducible p ∧ p ∣ Q ∧ tangled p C w

theorem crowded_card (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b) :
    (univ.filter (fun w : Word b (200000*s) => crowded Q C w)).card ≤
      3^(k+(k+(370000*s+k)*b)) := by
  refine cover (fun w p => Irreducible p ∧ tangled p C w)
    (a.small.div Q t.mon.ne_zero t.upper) ?_ ?_ le_rfl
  · intro w hw
    obtain ⟨p,hm,hi,hq,he⟩ := (mem_filter.mp hw).2
    exact ⟨p,(div_mem t.mon.ne_zero).mpr ⟨hm,hq⟩,hi,he⟩
  intro p hp S hS
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  exact tangled_card a hc (t.large _ (hS w hw).2.1 ((div_mem t.mon.ne_zero).mp hp).2)
    (fun _ hv => (hS _ hv).2.2)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Complete character sums with a simple root at every prime. The
isolated root may depend on the prime.
-/

open Polynomial Finset FlatThree SliceShift EEJ UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s h : ℕ} {p Q : R} {C : Finset R} {w : Word b h}

def corner (Q : R) (C : Finset R) (x : R) : ℝ :=
  ∏ c ∈ C, (Jc (x+c) Q : ℝ)

theorem corner_le (Q : R) (C : Finset R) (x : R) : |corner Q C x| ≤ 1 := by
  rw [corner,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Jc_small ..)

def letterEquiv (b : ℕ) (C : Finset R) : Ix (b*C.card) ≃ Ix b × ↥C :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,Nat.mul_assoc])

def offsets (C : Finset R) (w : Word b h) (i : Ix (b*C.card)) : R :=
  SliceShift.val w ((letterEquiv b C i).1)+(letterEquiv b C i).2.val

theorem offsets_prod (hQ : Q ≠ 0) (C : Finset R) (w : Word b h) (z : R) :
    (∏ i, (FullMoment.jacobi3 (z+offsets C w i) Q : ℝ)) =
      ∏ j, corner Q C (z+SliceShift.val w j) := by
  simp only [jc_eq _ _ hQ]
  let f := fun a : Ix b × ↥C => (Jc (z+SliceShift.val w a.1+a.2.val) Q : ℝ)
  refine (Fintype.prod_equiv (letterEquiv b C) _ f (fun i => ?_)).trans ?_
  · dsimp [f,offsets]
    rw [add_assoc]
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun j _ =>
    prod_coe_sort C (fun c => (Jc (z+SliceShift.val w j+c) Q : ℝ))

theorem simple_offset (hp : Irreducible p) (hq : p ∣ Q) (hc : C.Nonempty)
    (hd : Separate Q C) (hw : ¬tangled p C w) :
    ∃ i, ¬p ∣ delta (offsets C w) i := by
  unfold tangled at hw
  push Not at hw
  obtain ⟨i,hi⟩ := hw
  obtain ⟨x,hx⟩ := hc
  let e := letterEquiv b C
  obtain ⟨a,ha⟩ := e.surjective (i,⟨x,hx⟩)
  refine ⟨a,?_⟩
  intro hh
  obtain ⟨j,hj,hv⟩ := hp.prime.exists_mem_finset_dvd hh
  obtain ⟨hn,_⟩ := mem_erase.mp hj
  change p ∣ SliceShift.val w (e j).1+(e j).2.val-
    (SliceShift.val w (e a).1+(e a).2.val) at hv
  rw [ha] at hv
  dsimp only at hv
  by_cases he : (e j).1 = i
  · rw [he,add_sub_add_left_eq_sub] at hv
    apply hn
    apply e.injective
    rw [ha]
    exact Prod.ext he (Subtype.ext (hd _ hp hq _ (e j).2.property _ hx hv))
  exact hi (e j).1 (edge_symm p C w _ _ ⟨he,_,(e j).2.property,x,hx,hv⟩)

theorem locally_simple {r : ℕ} (hr : 1 ≤ r) (v : Ix r → R)
    (hQ : Q.Monic) (hs : Squarefree Q)
    (hd : ∀ p : R, p.Monic → Irreducible p → p ∣ Q → ∃ i, ¬p ∣ delta v i) :
    |FullMoment.symSum v Q| ≤ cost r Q * (3:ℝ)^((Q.natDegree:ℝ)/2) := by
  suffices ∀ M : R, M.Monic → Squarefree M → M ∣ Q →
      |FullMoment.symSum v M| ≤ cost r M * (3:ℝ)^((M.natDegree:ℝ)/2) from
    this Q hQ hs dvd_rfl
  apply FullMoment.monic_squarefree_induction (P := fun M => M ∣ Q →
    |FullMoment.symSum v M| ≤ cost r M * (3:ℝ)^((M.natDegree:ℝ)/2))
  · intro _
    refine (FullMoment.symSum_triv v 1).trans ?_
    simp only [cost,natDegree_one,pow_zero,Nat.cast_zero,zero_div,Real.rpow_zero,mul_one]
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    exact one_le_pow₀ (by linarith)
  · intro p hm hp hq
    obtain ⟨i,hi⟩ := hd p hm hp hq
    rw [cost,normalizedFactors_irreducible hp,Multiset.toFinset_singleton,card_singleton,pow_one]
    exact prime_sum _ _ hm hp hi
  intro u v' hu hv su sv hc h₁ h₂ hq
  have h₃ := h₁ ((dvd_mul_right _ _).trans hq)
  have h₄ := h₂ ((dvd_mul_left _ _).trans hq)
  rw [FullMoment.symSum_mul _ _ _ hu hv hc,abs_mul,cost,FullMoment.coprime_count hu hv su sv hc,
    pow_add,natDegree_mul hu.ne_zero hv.ne_zero,Nat.cast_add,add_div,
    Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  unfold cost at h₃ h₄
  exact (mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

theorem complete_good (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b)
    (hn : C.Nonempty) (hd : Separate Q C) (hw : ¬crowded Q C w) :
    |FullMoment.symSum (offsets C w) Q| ≤ (3:ℝ)^(k+(Q.natDegree+1)/2) := by
  have hr : 1 ≤ b*C.card := Nat.mul_pos a.bpos (card_pos.mpr hn)
  refine (locally_simple hr _ t.mon t.sf (fun _ hm hp hq =>
    simple_offset hp hq hn hd (fun hh => hw ⟨_,hm,hp,hq,hh⟩))).trans ?_
  rw [pow_add]
  have he : cost (b*C.card) Q ≤ (3:ℝ)^k := by
    refine le_trans ?_ (a.distinct Q t.mon.ne_zero t.upper)
    unfold cost
    gcongr
  refine mul_le_mul he ?_ (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (by omega : Q.natDegree ≤ (Q.natDegree+1)/2*2)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
High moments of products of translated symbols, uniformly in
the offsets occurring after repeated differencing.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s h j : ℕ} {p Q : R} {C : Finset R}

def shortCorner (h : ℕ) (Q : R) (C : Finset R) (z : R) : ℝ :=
  ∑ x ∈ V h, corner Q C (z+x)

theorem corner_expand (b h : ℕ) (hQ : Q ≠ 0) (C : Finset R) :
    ∑ z ∈ V Q.natDegree, |shortCorner h Q C z|^(2*b) =
      ∑ w : Word b h, FullMoment.symSum (offsets C w) Q := by
  unfold FullMoment.symSum
  rw [sum_comm (s := univ)]
  change _ = ∑ z ∈ V Q.natDegree, ∑ w : Word b h,
    ∏ i, (FullMoment.jacobi3 (z+offsets C w i) Q : ℝ)
  refine sum_congr rfl fun z _ => ?_
  simp only [offsets_prod hQ]
  let f (_i : Ix b) (u : Letter h) : ℝ := corner Q C (z+u.val)
  refine Eq.trans ?_ (Fintype.prod_sum f)
  have he (i : Ix b) : ∑ u, f i u = shortCorner h Q C z :=
    sum_coe_sort (V h) (fun u => corner Q C (z+u))
  rw [prod_congr rfl (fun i _ => he i),prod_const,card_univ,Fintype.card_fin,
    Even.pow_abs (even_two_mul _)]

theorem word_card (b h : ℕ) : (univ : Finset (Word b h)).card = 3^(h*(2*b)) := by
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,vCard,← pow_mul]

theorem crowded_sum (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b) :
    (∑ w ∈ univ.filter (fun w : Word b (200000*s) => crowded Q C w),
      FullMoment.symSum (offsets C w) Q) ≤ (3:ℝ)^(200000*s*(2*b)) := by
  refine power_sum (crowded_card a t hc)
    (fun w _ => (le_abs_self _).trans (FullMoment.symSum_triv (offsets C w) Q)) ?_
  have hk := a.bk
  have hn := a.bounded
  have hq := t.upper
  have hs := a.sk
  have hw := Nat.mul_le_mul_right b (show 1 ≤ s from a.pos)
  rw [one_mul] at hw
  rw [add_mul,mul_assoc 370000,mul_comm s b,mul_comm k b,
    show 200000*s*(2*b) = 400000*(b*s) by ring]
  have := a.bpos
  have h₁ : s ≤ b*s := Nat.le_mul_of_pos_left _ a.bpos
  omega

theorem corner_moment (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b)
    (hn : C.Nonempty) (hd : Separate Q C) :
    ∑ z ∈ V Q.natDegree, |shortCorner (200000*s) Q C z|^(2*b) ≤
      (3:ℝ)^(200000*s*(2*b)+(k+(Q.natDegree+1)/2)+1) := by
  rw [corner_expand _ _ t.mon.ne_zero,← sum_filter_add_sum_filter_not univ
    (fun w : Word b (200000*s) => crowded Q C w)]
  refine (add_le_add ((crowded_sum a t hc).trans (rPow (Nat.le_add_right _ (k+(Q.natDegree+1)/2))))
    (power_sum ((card_filter_le ..).trans (word_card _ _).le)
      (fun w hw => (le_abs_self _).trans (complete_good a t hc hn hd (mem_filter.mp hw).2))
      le_rfl)).trans (double_rPow le_rfl)

def spikes (s j : ℕ) (Q : R) (C : Finset R) := (V Q.natDegree).filter fun z =>
  (3:ℝ)^(200000*s) < 3^j * |shortCorner (200000*s) Q C z|

theorem spikes_count (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b)
    (hn : C.Nonempty) (hd : Separate Q C) (j : ℕ) :
    (spikes s j Q C).card ≤ 3^(j*(2*b)+(k+(Q.natDegree+1)/2)+1) := by
  have he (z : R) (hz : z ∈ spikes s j Q C) :
      (3:ℝ)^(200000*s*(2*b)) ≤ 3^(j*(2*b)) * |shortCorner (200000*s) Q C z|^(2*b) := by
    rw [pow_mul,pow_mul (3:ℝ) j,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hz).2.le _
  have h := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (corner_moment a t hc hn hd)) (by positivity))
  rw [← pow_add,show j*(2*b)+(200000*s*(2*b)+(k+(Q.natDegree+1)/2)+1) =
    j*(2*b)+(k+(Q.natDegree+1)/2)+1+200000*s*(2*b) by omega,pow_add] at hh
  have h₁ := (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 3^(200000*s*(2*b)))).mp hh
  exact_mod_cast h₁

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Enlarging the set of corners without collisions at the target primes.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s h j : ℕ} {q p Q u : R} {C : Finset R}

def collides (s : ℕ) (Q : R) (C : Finset R) (u : R) :=
  ∃ p ∈ divs Q, 30000*s ≤ p.natDegree ∧ ∃ x ∈ C, ∃ y ∈ C, p ∣ x+u-y

theorem collision_class {S : Finset R} {x y : R}
    (hs : S ⊆ V (100000*s)) (hp : 30000*s ≤ p.natDegree)
    (hc : IsCoprime p q) (he : ∀ z ∈ S, p ∣ x+q*z-y) :
    S.card ≤ 3^(70000*s) := by
  refine (count_class (d := p) hs ?_).trans (nPow (by omega))
  intro z hz w hw
  have hh := dvd_sub (he z hz) (he w hw)
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub,← mul_sub] at hh
  exact hc.dvd_of_dvd_mul_left hh

theorem collisions (a : Funds n k b s) (t : Target n s Q) (hc : C.card ≤ 2^b)
    (hq : IsCoprime Q q) :
    ((V (100000*s)).filter (fun z => collides s Q C (q*z))).card *
      3^(20000*s) ≤ (V (100000*s)).card := by
  have hu : (C ×ˢ C).card ≤ 3^k := by
    rw [card_product]
    exact (Nat.mul_le_mul hc hc).trans ((Nat.le_mul_of_pos_left _
      (show 0 < 2*b by have := a.bpos; omega)).trans a.indices)
  have hs := a.sk
  suffices ((V (100000*s)).filter (fun z => collides s Q C (q*z))).card ≤
      3^(80000*s) by
    refine (Nat.mul_le_mul_right _ this).trans ?_
    rw [← pow_add,vCard]
    exact nPow (by omega)
  refine cover (j := k+70000*s)
    (fun z (p : R) => 30000*s ≤ p.natDegree ∧ ∃ x ∈ C, ∃ y ∈ C, p ∣ x+q*z-y)
    (a.small.div _ t.mon.ne_zero t.upper) (fun _ h => (mem_filter.mp h).2) ?_ (by omega)
  intro p hp S hS
  have he := hq.of_isCoprime_of_dvd_left ((div_mem t.mon.ne_zero).mp hp).2
  refine cover (fun z xy => p ∣ xy.1+q*z-xy.2) hu ?_ ?_ le_rfl
  · intro z hz
    obtain ⟨x,hx,y,hy,ht⟩ := (hS z hz).2.2
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,ht⟩
  intro xy _ T hT
  rcases T.eq_empty_or_nonempty with ht|⟨z,hz⟩
  · simp [ht]
  exact collision_class (fun _ h => (mem_filter.mp (hS _ (hT _ h).1).1).1)
    (hS _ (hT _ hz).1).2.1 he (fun _ h => (hT _ h).2)

def grow (C : Finset R) (u : R) := C ∪ C.image (fun x => x+u)

theorem grow_le (C : Finset R) (u : R) : (grow C u).card ≤ 2*C.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)

theorem grow_nonempty (h : C.Nonempty) (u : R) : (grow C u).Nonempty :=
  h.mono subset_union_left

theorem grow_sep (t : Target n s Q) (hd : Separate Q C) (hu : ¬collides s Q C u) :
    Separate Q (grow C u) := by
  intro p hi hp x hx y hy he
  have hv (x : R) (hx : x ∈ C) (y : R) (hy : y ∈ C) (he : p ∣ x+u-y) : False :=
    hu ⟨nm p,(div_mem t.mon.ne_zero).mpr ⟨nm_monic hi.ne_zero,(nm_dvd hi.ne_zero).trans hp⟩,
      by rw [nm_natDegree hi.ne_zero]; exact t.large p hi hp,
      x,hx,y,hy,(nm_dvd hi.ne_zero).trans he⟩
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hd p hi hp x hx y hy he
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hv z hz x hx (by rw [← neg_sub]; exact dvd_neg.mpr he)).elim
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (hv z hz y hy he).elim
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [add_sub_add_right_eq_sub] at he
    rw [hd p hi hp z hz w hw he]

theorem grow_prod (t : Target n s Q) (hr : 30000*s ≤ Q.natDegree)
    (hu : ¬collides s Q C u) (z : R) :
    corner Q (grow C u) z = corner Q C z * corner Q C (z+u) := by
  have he : Disjoint C (C.image (fun x => x+u)) := by
    refine disjoint_left.mpr fun x hx hh => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact hu ⟨Q,(div_mem t.mon.ne_zero).mpr ⟨t.mon,dvd_rfl⟩,hr,y,hy,y+u,hx,
      by rw [sub_self]; exact dvd_zero _⟩
  have hi : Function.Injective (fun x => x+u) := fun _ _ => add_right_cancel
  rw [corner,grow,prod_union he,prod_image hi.injOn,corner,corner]
  congr 1
  exact prod_congr rfl (fun x _ => by rw [add_comm x,add_assoc])

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Coset Cauchy--Schwarz with exact normalizations.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {H l g : ℕ} {q : R} {F G : R → ℝ} {A : Type} {S : Finset A}

def blend (q : R) (l : ℕ) (G : R → ℝ) (x : R) := ∑ z ∈ V l, G (x+q*z)
def corr (H : ℕ) (G : R → ℝ) (u : R) := ∑ x ∈ V H, G x * G (x+u)

theorem blend_id (hh : q.natDegree+l ≤ H)
    (hf : ∀ x, ∀ z ∈ V l, F (x+q*z) = F x) (G : R → ℝ) :
    ∑ x ∈ V H, F x * blend q l G x = 3^l * ∑ x ∈ V H, F x * G x := by
  rw [← av_translate (V H) (fun x => F x * G x) (fun z => q*z) l
    (fun _ hx _ hz => vAdd hx (vMul le_rfl hz hh))]
  refine sum_congr rfl fun x _ => ?_
  rw [blend,mul_sum]
  exact sum_congr rfl fun z hz => by rw [hf x z hz]

theorem blend_sq (hh : q.natDegree+l ≤ H) (G : R → ℝ) :
    ∑ x ∈ V H, (blend q l G x)^2 = 3^l * ∑ z ∈ V l, corr H G (q*z) := by
  have ht (x : R) (z : R) (hz : z ∈ V l) : blend q l G (x+q*z) = blend q l G x := by
    have he := sum_translate (V l) (fun u => G (x+q*u)) z (fun _ hu => vAdd hu hz)
    unfold blend
    refine Eq.trans ?_ he
    exact sum_congr rfl (fun u _ => by rw [mul_add,add_assoc,add_comm (q*z)])
  simp only [pow_two]
  rw [blend_id hh ht G]
  congr 1
  unfold corr
  rw [sum_comm (s := V l)]
  exact sum_congr rfl fun x _ => by rw [mul_comm,blend,mul_sum]

theorem cs_uniform {U V : A → ℝ} (S : Finset A) (hu : ∀ x ∈ S, |U x| ≤ 1) :
    (∑ x ∈ S, U x * V x)^2 ≤ (S.card:ℝ)*∑ x ∈ S, V x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq S U V).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg (fun _ _ => sq_nonneg _)))
  have h (x : A) (hx : x ∈ S) : U x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hu x hx)
  simpa using sum_le_card_nsmul S _ 1 h

theorem coset_step (hh : q.natDegree+l ≤ H)
    (hs : ∀ x, |F x| ≤ 1) (hf : ∀ x, ∀ z ∈ V l, F (x+q*z) = F x) (G : R → ℝ) :
    3^l * |∑ x ∈ V H, F x * G x|^2 ≤ (3:ℝ)^H * ∑ z ∈ V l, |corr H G (q*z)| := by
  have he := cs_uniform (V := blend q l G) (V H) (fun x _ => hs x)
  rw [blend_id hh hf G,blend_sq hh G,vCard,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,pow_two ((3:ℝ)^l),mul_assoc,mul_left_comm ((3:ℝ)^H)] at he
  rw [sq_abs]
  exact ((mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^l)).mp he).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ _ => le_abs_self _)) (by positivity))

def normSum (S : Finset A) (H : ℕ) (Y : A → R → ℝ) := ∑ w ∈ S, |∑ x ∈ V H, Y w x|

theorem cs_family (hh : q.natDegree+l ≤ H) (U Y : A → R → ℝ)
    (hs : ∀ w x, |U w x| ≤ 1) (hf : ∀ w x, ∀ z ∈ V l, U w (x+q*z) = U w x)
    (hc : 3^(2*g) * (∑ z ∈ V l, ∑ w ∈ S, |corr H (Y w) (q*z)|) ≤
      (3:ℝ)^l * (S.card*3^H)) :
    3^g * normSum S H (fun w x => U w x * Y w x) ≤ (S.card:ℝ)*3^H := by
  let T := fun w => |∑ x ∈ V H, U w x * Y w x|
  have he : (∑ w ∈ S, T w)^2 ≤ (S.card:ℝ) * ∑ w ∈ S, T w^2 := by
    simpa using cs_uniform (V := T) (U := fun _ => 1) S (fun _ _ => by simp)
  have ht := sum_le_sum (s := S) (fun w _ => coset_step hh (hs w) (hf w) (Y w))
  rw [← mul_sum,← mul_sum,sum_comm (s := S) (t := V l)] at ht
  have hu : 3^(2*g) * (3^l * ∑ w ∈ S, T w^2) ≤
      (3:ℝ)^H * (3^l * (S.card*3^H)) := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 3^(2*g))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,mul_comm g]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^l)).mp
  calc
    _ = (S.card:ℝ) * (3^(2*g) * (3^l * ∑ w ∈ S, T w^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ S.card)).trans
      (by ring_nf; exact le_rfl)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Bounded periodic layers, stable under affine substitutions and products.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {q Q : R} {F G : R → ℝ} {L U : List R} {s : ℕ}

structure Period (q : R) (F : R → ℝ) : Prop where
  bd : ∀ x, |F x| ≤ 1
  eq : ∀ x y : R, q ∣ x-y → F x = F y

theorem Period.mul (hf : Period q F) (hg : Period q G) :
    Period q (fun x => F x*G x) :=
  ⟨fun x => prod_small (hf.bd _) (hg.bd _),fun x y h => by rw [hf.eq _ _ h,hg.eq _ _ h]⟩

theorem Period.aff (hf : Period q F) (u a : R) : Period q (fun x => F (u+a*x)) := by
  refine ⟨fun _ => hf.bd _,fun x y h => hf.eq _ _ ?_⟩
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Period.scale {v : ℝ} (hf : Period q F) (hv : |v| ≤ 1) :
    Period q (fun x => v*F x) :=
  ⟨fun x => prod_small hv (hf.bd _),fun x y h => by rw [hf.eq _ _ h]⟩

theorem Period.lift {p : R} (hf : Period p F) (hp : p ∣ q) : Period q F :=
  ⟨hf.bd,fun _ _ h => hf.eq _ _ (hp.trans h)⟩

def Layers : List R → (R → ℝ) → Prop
  | [], F => ∃ c : ℝ, |c| ≤ 1 ∧ ∀ x, F x = c
  | q::L,F => ∃ A B : R → ℝ, Period q A ∧ Layers L B ∧ ∀ x, F x = A x * B x

theorem Layers.bd (hf : Layers L F) (x : R) : |F x| ≤ 1 := by
  induction L generalizing F with
  | nil =>
    obtain ⟨c,hc,h⟩ := hf
    rw [h x]
    exact hc
  | cons q L ih =>
    obtain ⟨A,B,ha,hb,h⟩ := hf
    rw [h x]
    exact prod_small (ha.bd _) (ih hb)

theorem Layers.aff (hf : Layers L F) (u a : R) : Layers L (fun x => F (u+a*x)) := by
  induction L generalizing F with
  | nil =>
    obtain ⟨c,hc,h⟩ := hf
    exact ⟨c,hc,fun _ => h _⟩
  | cons q L ih =>
    obtain ⟨A,B,ha,hb,h⟩ := hf
    exact ⟨_,_,ha.aff u a,ih hb,fun _ => h _⟩

theorem Layers.shift (hf : Layers L F) (u : R) : Layers L (fun x => F (x+u)) := by
  simpa only [one_mul,add_comm u] using hf.aff u 1

theorem Layers.mul (hf : Layers L F) (hg : Layers L G) : Layers L (fun x => F x * G x) := by
  induction L generalizing F G with
  | nil =>
    obtain ⟨c,hc,h⟩ := hf
    obtain ⟨d,hd,h'⟩ := hg
    exact ⟨_,prod_small hc hd,fun _ => by dsimp only; rw [h,h']⟩
  | cons q L ih =>
    obtain ⟨A,B,ha,hb,h⟩ := hf
    obtain ⟨C,D,hc,hd,h'⟩ := hg
    exact ⟨_,_,ha.mul hc,ih hb hd,fun _ => by dsimp only; rw [h,h']; ring⟩

theorem Layers.scale {v : ℝ} (hf : Layers L F) (hv : |v| ≤ 1) :
    Layers L (fun x => v*F x) := by
  cases L with
  | nil =>
    obtain ⟨c,hc,h⟩ := hf
    exact ⟨_,prod_small hv hc,fun _ => by dsimp only; rw [h]⟩
  | cons q L =>
    obtain ⟨A,B,ha,hb,h⟩ := hf
    exact ⟨_,_,ha.scale hv,hb,fun _ => by dsimp only; rw [h,mul_assoc]⟩

theorem Layers.join (hf : Layers L F) (hg : Layers U G) :
    Layers (L++U) (fun x => F x*G x) := by
  induction L generalizing F with
  | nil =>
    obtain ⟨c,hc,h⟩ := hf
    simp only [h,List.nil_append]
    exact hg.scale hc
  | cons q L ih =>
    obtain ⟨A,B,ha,hb,h⟩ := hf
    rw [List.cons_append]
    exact ⟨_,_,ha,ih hb,fun _ => by dsimp only; rw [h,mul_assoc]⟩

theorem Period.layers (hf : Period q F) : Layers [q] F :=
  ⟨F,fun _ => 1,hf,⟨1,by simp,fun _ => rfl⟩,fun _ => (mul_one _).symm⟩

def Ready (s : ℕ) (Q : R) (L : List R) :=
  ∀ q ∈ L, q.natDegree ≤ 80000*s ∧ IsCoprime Q q

theorem ready_join (hl : Ready s Q L) (hu : Ready s Q U) : Ready s Q (L++U) :=
  fun q h => (List.mem_append.mp h).elim (hl q) (hu q)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Uniform incidence estimate after the last differencing step.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H A g : ℕ} {Q t : R} {C : Finset R} {F : Pt → R → ℝ}

structure Capture (n k s H A : ℕ) (Q : R) : Prop extends Target n s Q where
  low : 30000*s ≤ Q.natDegree
  span : A+200000*s ≤ H
  small : H ≤ n
  size : A = 0 ∨ 100000*k ≤ A
  inject : A = 0 ∨ A+H ≤ Q.natDegree
  gap : Q.natDegree/2+10000*s ≤ min (A+H) Q.natDegree

theorem capture (a : Scales n k b s) (t : Target n s Q) (hl : 30000*s ≤ Q.natDegree)
    (hi : 1000000*s ≤ H) (hh : H ≤ n) (hu : Q.natDegree+600000*s ≤ 4*H) :
    ∃ A, Capture n k s H A Q := by
  have hk := a.sk
  by_cases h : 2*H ≤ Q.natDegree+200000*s
  · exact ⟨H-200000*s,t,hl,by omega,hh,.inr (by omega),.inr (by omega),by omega⟩
  exact ⟨0,t,hl,by omega,hh,.inl rfl,.inl rfl,by omega⟩

theorem Capture.ge (a : Scales n k b s) (u : Capture n k s H A Q) :
    3^(A-2*k+H) ≤ ((sample A H Q).card:ℝ) :=
  sample_ge a.small u.size (by have := u.span; have := u.small; omega) u.mon.ne_zero u.upper

theorem Capture.rare (a : Funds n k b s) (u : Capture n k s H A Q)
    (hc : C.card ≤ 2^b) (hn : C.Nonempty) (hd : Separate Q C)
    (hj : (g+1)*(2*b) ≤ s) (t : R) :
    ((sample A H Q).filter (fun w => mark Q t w ∈ spikes s (g+1) Q C)).card *
      3^s ≤ (sample A H Q).card := by
  have hk := a.sk
  have hp := a.pos
  have hw := u.span
  have hv := u.small
  have hh := u.gap
  have he := incidence (t := t) (e := 2*s) (s :=
    (sample A H Q).filter (fun w => mark Q t w ∈ spikes s (g+1) Q C))
    a.small u.mon u.inject (by omega) (by omega) (fun _ h => mem_filter.mp h)
    (spikes_count a u.toTarget hc hn hd (g+1)) (by omega)
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [← pow_add]
  have hl : (3:ℕ)^(A-2*k+H) ≤ (sample A H Q).card := by exact_mod_cast u.ge a.toScales
  exact (nPow (by omega)).trans hl

def kernel (Q t : R) (C : Finset R) (F : Pt → R → ℝ) (w : Pt) (x : R) :=
  F w x * corner Q C (mark Q t w+x)

theorem kernel_le {L : List R} (hf : ∀ w, Layers L (F w)) (Q t : R) (C : Finset R)
    (w : Pt) (x : R) : |kernel Q t C F w x| ≤ 1 :=
  prod_small ((hf w).bd x) (corner_le ..)

theorem kernel_nil (a : Funds n k b s) (u : Capture n k s H A Q)
    (hc : C.card ≤ 2^b) (hn : C.Nonempty) (hd : Separate Q C)
    (hj : (g+1)*(2*b) ≤ s) (hf : ∀ w, Layers [] (F w)) (t : R) :
    3^g * normSum (sample A H Q) (200000*s) (kernel Q t C F) ≤
      ((sample A H Q).card:ℝ)*3^(200000*s) := by
  let Y := fun w => |∑ x ∈ V (200000*s), kernel Q t C F w x|
  have hg : g+1 ≤ s := (Nat.le_mul_of_pos_right _ (show 0 < 2*b by have := a.bpos; omega)).trans hj
  have h₁ (w : Pt) (_ : w ∈ sample A H Q) : |Y w| ≤ 3^0*(3:ℝ)^(200000*s) := by
    unfold Y
    rw [abs_abs,pow_zero,one_mul]
    simpa only [vCard,Nat.cast_pow,Nat.cast_ofNat] using
      abs_sum_card (V (200000*s)) (kernel Q t C F w) (fun x _ => kernel_le hf _ _ _ _ x)
  have h₂ (w : Pt) (hw : w ∈ sample A H Q) (he : mark Q t w ∉ spikes s (g+1) Q C) :
      (3:ℝ)^(g+1)*|Y w| ≤ 3^(200000*s) := by
    have hz : 3^(g+1) * |shortCorner (200000*s) Q C (mark Q t w)| ≤ (3:ℝ)^(200000*s) :=
      le_of_not_gt fun hh => he (mem_filter.mpr ⟨(mark_ok u.mon t hw).1,hh⟩)
    obtain ⟨c,hc',hf'⟩ := hf w
    unfold Y kernel
    simp only [hf',← mul_sum,abs_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hc')
      (by positivity)).trans hz
  have he := sparse_sum Y _ (by positivity : (0:ℝ) ≤ 3^(200000*s))
    (u.rare a hc hn hd hj t) (w := 0) (by omega) h₁ h₂
  rw [abs_of_nonneg (sum_nonneg (fun _ _ => abs_nonneg _))] at he
  exact he

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Removing periodic layers by differencing in the short variable.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H A g : ℕ} {Q q t : R} {C : Finset R} {F : Pt → R → ℝ} {L : List R}

def multiplyShift (F : Pt → R → ℝ) (u : R) (w : Pt) (x : R) :=
  F w x * F w (x+u)

theorem corr_kernel (u : Capture n k s H A Q) (t : R) (F : Pt → R → ℝ) {v : R}
    (he : ¬collides s Q C v) (w : Pt) :
    corr (200000*s) (kernel Q t C F w) v =
      ∑ x ∈ V (200000*s), kernel Q t (grow C v) (multiplyShift F v) w x := by
  refine sum_congr rfl fun x _ => ?_
  simp only [kernel,multiplyShift,grow_prod u.toTarget u.low he,add_assoc]
  ring

theorem corr_total {h : ℕ} (S : Finset Pt) (Y : Pt → R → ℝ) (v : R)
    (hy : ∀ w x, |Y w x| ≤ 1) :
    ∑ w ∈ S, |corr h (Y w) v| ≤ (S.card:ℝ)*3^h := by
  have he (w : Pt) (_ : w ∈ S) : |corr h (Y w) v| ≤ (3:ℝ)^h := by
    unfold corr
    refine (abs_sum_card _ _ (fun _ _ => prod_small (hy w _) (hy w _))).trans ?_
    simp [vCard]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ he

theorem kernel_step (a : Funds n k b s) (u : Capture n k s H A Q)
    (hc : C.card ≤ 2^b) (hq : q.natDegree ≤ 80000*s ∧ IsCoprime Q q)
    (hg : 2*g+1 ≤ 20000*s)
    (U Y : Pt → R → ℝ) (hp : ∀ w, Period q (U w)) (hy : ∀ w, Layers L (Y w))
    (t : R)
    (hh : ∀ v, ¬collides s Q C v →
      3^(2*g+1) * normSum (sample A H Q) (200000*s)
        (kernel Q t (grow C v) (multiplyShift Y v)) ≤ ((sample A H Q).card:ℝ)*3^(200000*s)) :
    3^g * normSum (sample A H Q) (200000*s)
      (fun w x => U w x * kernel Q t C Y w x) ≤ ((sample A H Q).card:ℝ)*3^(200000*s) := by
  let S := sample A H Q
  let B := (S.card:ℝ)*3^(200000*s)
  let W := kernel Q t C Y
  let f := fun z : R => ∑ w ∈ S, |corr (200000*s) (W w) (q*z)|
  have hn (z : R) : 0 ≤ f z := sum_nonneg fun _ _ => abs_nonneg _
  have ht (z : R) (_ : z ∈ V (100000*s)) : |f z| ≤ 3^0 * B := by
    rw [abs_of_nonneg (hn z),pow_zero,one_mul]
    exact corr_total S W _ (kernel_le hy _ _ _)
  have hv (z : R) (_ : z ∈ V (100000*s)) (he : ¬collides s Q C (q*z)) :
      3^(2*g+1)*|f z| ≤ B := by
    rw [abs_of_nonneg (hn z)]
    unfold f W
    simp only [corr_kernel u t Y he]
    exact hh _ he
  have hd := sparse_sum f _ (by unfold B; positivity : 0 ≤ B) (collisions a u.toTarget hc hq.2)
    (g := 2*g) (w := 0) (by omega) ht hv
  rw [abs_of_nonneg (sum_nonneg (fun z _ => hn z)),vCard,Nat.cast_pow,Nat.cast_ofNat] at hd
  refine cs_family (q := q) (l := 100000*s) (by have := hq.1; omega) U W
    (fun w => (hp w).bd) ?_ hd
  intro w x z _
  exact (hp w).eq _ _ (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)

theorem kernel_gain (a : Funds n k b s) (u : Capture n k s H A Q)
    (hc : C.card*2^L.length ≤ 2^b) (hn : C.Nonempty) (hd : Separate Q C)
    (hj : (2^L.length*(g+1))*(2*b) ≤ s) (hr : Ready s Q L)
    (hf : ∀ w, Layers L (F w)) (t : R) :
    3^g * normSum (sample A H Q) (200000*s) (kernel Q t C F) ≤
      ((sample A H Q).card:ℝ)*3^(200000*s) := by
  induction L generalizing C g F with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one,one_mul] at hc hj
    exact kernel_nil a u hc hn hd hj hf _
  | cons q L ih =>
    have hq := hr q (by simp)
    have hr' : Ready s Q L := fun y hy => hr y (by simp [hy])
    have h₁ : C.card ≤ 2^b := (Nat.le_mul_of_pos_right _ (by positivity)).trans hc
    have h₂ : g+1 ≤ s := (Nat.le_mul_of_pos_left _ (by positivity)).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < 2*b by have := a.bpos; omega)).trans hj)
    simp only [Layers] at hf
    choose U Y hp hy he using hf
    have huv : kernel Q t C F = fun w x => U w x * kernel Q t C Y w x := by
      funext w x
      rw [kernel,kernel,he,mul_assoc]
    rw [huv]
    refine kernel_step a u h₁ hq (by omega) U Y hp hy t ?_
    intro v hv
    refine ih ?_ (grow_nonempty hn v) (grow_sep u.toTarget hd hv) ?_ hr' ?_
    · refine (Nat.mul_le_mul_right _ (grow_le C v)).trans ?_
      rw [List.length_cons,pow_succ] at hc
      exact (show 2*C.card*2^L.length = C.card*(2^L.length*2) by ring).le.trans hc
    · rw [List.length_cons,pow_succ] at hj
      rw [show 2^L.length*(2*g+1+1) = 2^L.length*2*(g+1) by ring]
      exact hj
    · exact fun w => (hy w).mul ((hy w).shift v)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Burgess amplification with periodic factors.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H A h : ℕ} {Q t : R} {F : R → ℝ} {L : List R}

theorem real_amplify (hw : A+h ≤ H) (Q : R) (f : R → ℝ) :
    (((sample A H Q).card:ℝ) * 3^h)*(∑ x ∈ V H, f x) =
      3^H*∑ w ∈ sample A H Q, ∑ z ∈ V h, f (w.2+w.1*z) := by
  have he := amplify_eq hw Q (fun x => (f x : ℂ))
  apply Complex.ofReal_injective
  simpa only [shortSum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using he

def lineMask (F : R → ℝ) (Q : R) (w : Pt) (x : R) :=
  (Jc w.1 Q : ℝ)*F (w.2+w.1*x)

theorem kernel_one (hq : Q.Monic) (F : R → ℝ) (t : R) {w : Pt}
    (hw : w ∈ sample A H Q) (x : R) :
    F (w.2+w.1*x)*(Jc (w.2+w.1*x+t) Q : ℝ) =
      kernel Q t {0} (lineMask F Q) w x := by
  have hd : Q ∣ w.2+w.1*x+t-w.1*(mark Q t w+x) := by
    rw [show w.2+w.1*x+t-w.1*(mark Q t w+x) = w.2+t-w.1*mark Q t w by ring]
    exact (mark_ok hq t hw).2
  rw [kernel,corner,lineMask,prod_singleton,add_zero,jc_mod hq.ne_zero hd,
    J_mul_left hq.ne_zero,Int.cast_mul]
  ring

theorem Funds.power (a : Funds n k b s) (hl : L.length ≤ b) :
    2^L.length*(10000*(b*k)+1)*(2*b) ≤ s := by
  have hp := a.bpos
  have hk := a.small.big
  have hb : 0 < b*k := Nat.mul_pos hp (by omega)
  calc
    _ ≤ 2^b*(20000*(b*k))*(2*b) := by gcongr; omega
    _ = 40000*(b*(b*(2^b*k))) := by ring
    _ ≤ s := le_trans (Nat.mul_le_mul_right _ (by decide : 40000 ≤ 100000000)) a.tiny

theorem sample_gain (a : Funds n k b s) (u : Capture n k s H A Q)
    (hl : L.length ≤ b) (hr : Ready s Q L) (hf : Layers L F) (t : R) :
    3^(10000*(b*k))*|∑ w ∈ sample A H Q, ∑ x ∈ V (200000*s),
      F (w.2+w.1*x)*(Jc (w.2+w.1*x+t) Q : ℝ)| ≤ (sample A H Q).card * (3:ℝ)^(200000*s) := by
  have he : Separate Q {0} := by
    intro p _ _ x hx y hy _
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
  have hw (w : Pt) : Layers L (lineMask F Q w) :=
    (hf.aff w.2 w.1).scale (Jc_small _ _)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  have hh (w : Pt) (hw : w ∈ sample A H Q) :
      |∑ x ∈ V (200000*s), F (w.2+w.1*x)*(Jc (w.2+w.1*x+t) Q : ℝ)| =
        |∑ x ∈ V (200000*s), kernel Q t {0} (lineMask F Q) w x| := by
    simp only [kernel_one u.mon F t hw]
  rw [sum_congr rfl hh]
  exact kernel_gain a u (by rw [card_singleton,one_mul]; gcongr)
    (singleton_nonempty _) he (a.power hl) hr hw t

theorem burgess (a : Funds n k b s) (u : Target n s Q)
    (h₁ : 30000*s ≤ Q.natDegree) (h₂ : Q.natDegree+600000*s ≤ 4*H)
    (h₃ : 1000000*s ≤ H) (h₄ : H ≤ n)
    (hl : L.length ≤ b) (hr : Ready s Q L) (hf : Layers L F) (t : R) :
    3^(10000*(b*k))*|∑ x ∈ V H, F x*(Jc (x+t) Q : ℝ)| ≤ (3:ℝ)^H := by
  obtain ⟨A,hA⟩ := capture a.toScales u h₁ h₃ h₄ h₂
  have hh : (0:ℝ) < (sample A H Q).card * (3:ℝ)^(200000*s) :=
    mul_pos ((by positivity : (0:ℝ) < 3^(A-2*k+H)).trans_le (hA.ge a.toScales)) (by positivity)
  apply (mul_le_mul_iff_right₀ hh).mp
  have he := congrArg abs (real_amplify hA.span Q (fun x => F x*(Jc (x+t) Q : ℝ)))
  rw [abs_mul,abs_of_pos hh,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^H)] at he
  rw [mul_left_comm,he,mul_left_comm,mul_comm _ ((3:ℝ)^H)]
  exact mul_le_mul_of_nonneg_left (sample_gain a hA hl hr hf t) (by positivity)

end GenThree
end
end
