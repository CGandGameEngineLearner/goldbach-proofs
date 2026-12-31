import Mathlib
namespace GF1355
private theorem swap (p : ℤ →₀ ℝ) (Y : Finset ℤ) (t : ℤ) :
    (∑ j ∈ p.support, p j * (if t-j ∈ Y then (1:ℝ) else 0)) =
      ∑ y ∈ Y, p (t-y) := by
  classical
  have h (j : ℤ) : p j * (if t-j ∈ Y then (1:ℝ) else 0) =
      ∑ y ∈ Y, if t-y = j then p j else 0 := by
    simp only [show ∀ y : ℤ, t-y = j ↔ y = t-j by intro; omega,Finset.sum_ite_eq']
    split <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [Finset.sum_ite_eq,Finsupp.mem_support_iff]
  split <;> simp_all
private theorem conv (p : ℤ →₀ ℝ) (A Y : Finset ℤ) (t : ℤ) :
    (∑ j ∈ p.support, p j * (∑ i ∈ A, if t-j-i ∈ Y then (1:ℝ) else 0)) =
      ∑ i ∈ A, ∑ y ∈ Y, p (t-i-y) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [show ∀ j, t-j-i = t-i-j by intro;omega]
  exact swap p Y _
private theorem lower (p : ℤ →₀ ℝ) (A : Finset ℤ) :
    ∃ b : ℤ, ∀ t, (∑ i ∈ A, p (t-i)) ≠ 0 → b ≤ t := by
  let D := (p.support ×ˢ A).image (fun a => a.1 + a.2)
  obtain ⟨b,hb⟩ := (D.finite_toSet).bddBelow
  refine ⟨b,fun t ht => hb ?_⟩
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact Finset.mem_image.mpr ⟨(t-i,i), Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr hi',hi⟩,sub_add_cancel t i⟩
private theorem first (p : ℤ →₀ ℝ) (F : ℤ → ℝ) (k : ℤ) (hp : k ∈ p.support)
    (hmin : ∀ j ∈ p.support, k ≤ j)
    (m : ℤ) (hm : F m ≠ 0) (hl : ∀ i, F i ≠ 0 → m ≤ i) :
    (∑ j ∈ p.support, p j * F (m+k-j)) ≠ 0 ∧
    ∀ t : ℤ, (∑ j ∈ p.support, p j * F (t-j)) ≠ 0 → m + k ≤ t := by
  constructor
  · rw [Finset.sum_eq_single_of_mem k hp,add_sub_cancel_right]
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hp) hm
    · intro j hj hne
      have hj' := hmin _ hj
      have hz : F (m+k-j) = 0 := by by_contra H;have := hl _ H;omega
      rw [hz,mul_zero]
  · intro t ht
    obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have := hl (t-j) (right_ne_zero_of_mul hj')
    have := hmin j hj
    omega
private theorem lowerPair (A Y : Finset ℤ) :
    ∃ b : ℤ, ∀ t, (∑ i ∈ A, if t-i ∈ Y then (1:ℝ) else 0) ≠ 0 → b ≤ t := by
  let D := (Y ×ˢ A).image (fun a => a.1 + a.2)
  obtain ⟨b,hb⟩ := (D.finite_toSet).bddBelow
  refine ⟨b,fun t ht => hb ?_⟩
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hm : t-i ∈ Y := by by_contra hn;simp [hn] at hi'
  exact Finset.mem_image.mpr ⟨(t-i,i), Finset.mem_product.mpr ⟨hm,hi⟩,sub_add_cancel t i⟩
private theorem find (f g : ℤ → ℝ)
    (hf : ∃ b : ℤ, ∀ t, f t ≠ 0 → b ≤ t)
    (hg : ∃ b : ℤ, ∀ t, g t ≠ 0 → b ≤ t)
    (hne : ¬ ∀ t, f t = g t) :
    ∃ b, f b - g b ≠ 0 ∧ ∀ t : ℤ, f t - g t ≠ 0 → b ≤ t := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  push Not at hne
  obtain ⟨i,hi⟩ := hne
  refine Int.exists_least_of_bdd ⟨min a b,?_⟩ ⟨i,sub_ne_zero.mpr hi⟩
  intro t ht
  by_cases h : f t = 0
  · exact (min_le_right a b).trans (hb t (fun h' => ht (by rw [h,h',sub_zero])))
  exact (min_le_left a b).trans (ha t h)
set_option maxHeartbeats 1500000 in
theorem lead (p w : ℤ →₀ ℝ) (hp : p ≠ 0) (_hw : w ≠ 0) (A B : Finset ℤ) :
    let mul := fun (h : ℤ →₀ ℝ) (A : Finset ℤ) (z : ℤ) => ∑ i ∈ A, h (z-i)
    let eqn := fun (X Y : Finset ℤ) => ∀ z : ℤ, mul w X z = mul p Y z
    ¬eqn A B → ∃ z : ℤ, ∀ (X Y : Finset ℤ), eqn X Y → ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
      (∑ i ∈ A, if x+(z-i) ∈ Y then (1:ℝ) else 0) ≠
      (∑ j ∈ B, if x+(z-j) ∈ X then (1:ℝ) else 0) := by
  intro mul eqn h
  let E := fun t => mul w A t - mul p B t
  obtain ⟨m,hm,hm'⟩ := find (mul w A) (mul p B) (lower w A) (lower p B) h
  let k := p.support.min' (Finsupp.support_nonempty_iff.mpr hp)
  have hk : k ∈ p.support := Finset.min'_mem _ _
  have hk' : ∀ j ∈ p.support, k ≤ j := fun j hj => Finset.min'_le _ j hj
  refine ⟨m-k,?_⟩
  intro X Y he x hx hsm
  let F := fun t : ℤ => ∑ i ∈ A, if t-i ∈ Y then (1:ℝ) else 0
  let G := fun t : ℤ => ∑ i ∈ B, if t-i ∈ X then (1:ℝ) else 0
  let H := fun t => F t - G t
  have idn (t : ℤ) : (∑ j ∈ p.support, p j * H (t-j)) = ∑ u ∈ X, E (t-u) := by
    unfold H F G E mul
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,conv,conv,Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm (s := X)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [mul,sub_right_comm t i] using (he (t-i)).symm
    · rw [Finset.sum_comm (s := X)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [sub_right_comm t i]
  have h0 : (∑ j ∈ p.support, p j * H (m+x-j)) ≠ 0 := by
    rw [idn,Finset.sum_eq_single_of_mem x hx,add_sub_cancel_right]
    · exact hm
    · intro u hu hne
      by_contra hne'
      have := hm' _ hne'
      have := hsm _ hu
      omega
  have hne : ¬∀ t, F t = G t := by
    intro ha
    apply h0
    exact Finset.sum_eq_zero fun i _ => by simp [H,ha]
  obtain ⟨a,ha,ha'⟩ := find F G (lowerPair A Y) (lowerPair B X) hne
  obtain ⟨hl,hl'⟩ := first p H k hk hk' a ha ha'
  have up := hl' _ h0
  rw [idn] at hl
  obtain ⟨u,hu,hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have := hm' _ hu'
  have hx' := hsm _ hu
  have e : ∀ i, x + (m-k-i) = a-i := by intro;omega
  simp_rw [e]
  exact sub_ne_zero.mp ha
end GF1355

theorem GF1355.pascal (a b : ℕ) (h : 1 ≤ a+b) :
      (Nat.choose (a+b-1) (a-1) * b^(a-1) * a^b * b * (if a=0 then 0 else 1)) +
      (Nat.choose (a+b-1) a * (b-1)^a * (a+1)^(b-1) * (a+1) * (if b=0 then 0 else 1)) ≤
      Nat.choose (a+b) a * b^a * (a+1)^b := by
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ite_false, mul_one]
      rw [show a.succ + b.succ - 1 = a.succ + b by omega,show a.succ + b.succ = (a.succ+b)+1 by omega,Nat.choose_succ_succ]
      rw [add_mul,add_mul]
      apply Nat.add_le_add
      · calc
          _ = Nat.choose (a.succ+b) a * b.succ^a.succ * a.succ^b.succ := by rw [pow_succ b.succ]; simp only [Nat.succ_eq_add_one]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      · calc
          _ = Nat.choose (a.succ+b) a.succ * b^a.succ * (a.succ+1)^b.succ := by rw [pow_succ (a.succ+1)]; simp only [Nat.succ_eq_add_one]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

namespace GF1355
private abbrev Node := Finset ℤ × Finset ℤ
private def left (z : Node → ℤ) (a : Node) : Finset Node :=
  (a.2.filter fun j => z a - j ∉ a.1).image fun j => (insert (z a - j) a.1, a.2)
private def right (z : Node → ℤ) (a : Node) : Finset Node :=
  (a.1.filter fun j => z a - j ∉ a.2).image fun j => (a.1, insert (z a - j) a.2)
private def grow (z : Node → ℤ) (F : Finset Node) :=
  F.biUnion fun a => left z a ∪ right z a
private def valid (d : ℕ) (F : Finset Node) :=
  (∀ T ∈ F, (0:ℤ) ∈ T.1 ∧ T.1.card + T.2.card = d) ∧
    (∀ a b : ℕ, 1 ≤ a → a+b=d →
      (F.filter fun T => T.1.card = a).card ≤ Nat.choose (d-1) (a-1) * b^(a-1) * a^b)

private theorem pair_count (A B : Finset ℤ) (z : ℤ) :
    (∑ i ∈ A, if z-i ∈ B then (1:ℝ) else 0) =
      ∑ j ∈ B, if z-j ∈ A then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun i _ => z-i) (fun j _ => z-j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hb, by rwa [sub_sub_cancel]⟩
  · intro j hj
    obtain ⟨hj,ha⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨ha, by rwa [sub_sub_cancel]⟩
  · exact fun i _ => sub_sub_cancel _ _
  · exact fun j _ => sub_sub_cancel _ _

private theorem extend (z : Node → ℤ) (T : Node) (X Y : Finset ℤ) (x : ℤ)
    (hx : ∀ i ∈ T.1, x+i ∈ X) (hy : ∀ j ∈ T.2, x+j ∈ Y)
    (he : (∑ i ∈ T.1, if x+(z T-i) ∈ Y then (1:ℝ) else 0) ≠
      (∑ j ∈ T.2, if x+(z T-j) ∈ X then (1:ℝ) else 0)) :
    ∃ t ∈ left z T ∪ right z T, (∀ i ∈ t.1, x+i ∈ X) ∧ (∀ i ∈ t.2, x+i ∈ Y) := by
  by_cases h : ∃ i ∈ T.1, z T-i ∉ T.2 ∧ x+(z T-i) ∈ Y
  · obtain ⟨i,hi,ha,hb⟩ := h
    refine ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨hi,ha⟩,rfl⟩),hx,?_⟩
    exact fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ hb) (hy j)
  by_cases g : ∃ j ∈ T.2, z T-j ∉ T.1 ∧ x+(z T-j) ∈ X
  · obtain ⟨j,hj,ha,hb⟩ := g
    refine ⟨_,Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨hj,ha⟩,rfl⟩),?_,hy⟩
    exact fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e.symm ▸ hb) (hx i)
  exfalso
  apply he
  refine Eq.trans ?_ ((pair_count T.1 T.2 (z T)).trans ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hy' : z T-i ∈ T.2
    · simp only [ite_eq_left hy', ite_eq_left (hy _ hy')]
    · simp only [ite_eq_right hy', ite_eq_right (show x+(z T-i) ∉ Y from fun e => h ⟨i,hi,hy',e⟩)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hx' : z T-j ∈ T.1
    · simp only [ite_eq_left hx', ite_eq_left (hx _ hx')]
    · simp only [ite_eq_right hx', ite_eq_right (show x+(z T-j) ∉ X from fun e => g ⟨j,hj,hx',e⟩)]

private theorem lsize {z : Node → ℤ} {T t : Node} (h : t ∈ left z T) :
    t.1.card = T.1.card + 1 ∧ t.2 = T.2 ∧ T.1 ⊆ t.1 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2,rfl,Finset.subset_insert _ _⟩

private theorem rsize {z : Node → ℤ} {T t : Node} (h : t ∈ right z T) :
    t.2.card = T.2.card + 1 ∧ t.1 = T.1 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2,rfl⟩

private theorem advance (z : Node → ℤ) {k : ℕ} {F : Finset Node} (h : valid k F)
    (hp : ∀ a b : ℕ, 1 ≤ a+b →
      (Nat.choose (a+b-1) (a-1) * b^(a-1) * a^b * b * (if a=0 then 0 else 1)) +
      (Nat.choose (a+b-1) a * (b-1)^a * (a+1)^(b-1) * (a+1) * (if b=0 then 0 else 1)) ≤
      Nat.choose (a+b) a * b^a * (a+1)^b) (hk : 1 ≤ k) :
    valid (k+1) (grow z F) := by
  constructor
  · intro t ht
    obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨h0,hk'⟩ := h.1 T hT
    rcases Finset.mem_union.mp ht with l | r
    · obtain ⟨e,g,m⟩ := lsize l
      exact ⟨m h0,by rw [e,g]; omega⟩
    · obtain ⟨e,g⟩ := rsize r
      exact ⟨g.symm ▸ h0,by rw [e,g]; omega⟩
  · rintro (_|a) b ha hb
    · omega
    have he : a+b=k := by omega
    subst k
    let L := (F.filter fun T => T.1.card = a).biUnion (left z)
    let R := (F.filter fun T => T.1.card = a+1).biUnion (right z)
    have sub : ((grow z F).filter fun T => T.1.card = a+1) ⊆ L ∪ R := by
      intro t ht
      obtain ⟨ht,he'⟩ := Finset.mem_filter.mp ht
      obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp ht
      rcases Finset.mem_union.mp ht with l | r
      · rw [(lsize l).1] at he'
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨T, Finset.mem_filter.mpr ⟨hT, Nat.succ.inj he'⟩, l⟩)
      · rw [(rsize r).2] at he'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨T, Finset.mem_filter.mpr ⟨hT,he'⟩, r⟩)
    rw [Nat.add_sub_cancel, Nat.succ_sub_one]
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add ?_ ?_).trans (hp a b hk)))
    · by_cases h0 : a = 0
      · have hL : L = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro t ht
          obtain ⟨T,hT,_⟩ := Finset.mem_biUnion.mp ht
          obtain ⟨hT,he⟩ := Finset.mem_filter.mp hT
          have := Finset.card_pos.mpr ⟨0,(h.1 _ hT).1⟩
          omega
        simp [hL]
      rw [ite_eq_right h0,mul_one]
      refine (Finset.card_biUnion_le_card_mul _ _ b ?_).trans
        (Nat.mul_le_mul_right _ (h.2 a b (by omega) rfl))
      intro T hT
      obtain ⟨hT,he⟩ := Finset.mem_filter.mp hT
      have hk' := (h.1 T hT).2
      exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by omega))
    · by_cases h0 : b = 0
      · have hR : R = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro t ht
          obtain ⟨T,hT,_⟩ := Finset.mem_biUnion.mp ht
          obtain ⟨hT,he⟩ := Finset.mem_filter.mp hT
          have := (h.1 _ hT).2
          omega
        simp [hR]
      rw [ite_eq_right h0,mul_one]
      refine (Finset.card_biUnion_le_card_mul _ _ (a+1) ?_).trans
        (Nat.mul_le_mul_right _ (h.2 (a+1) (b-1) (by omega) (by omega)))
      intro T hT
      exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.mem_filter.mp hT).2.le)
end GF1355
namespace GF1355
theorem tree (eqn : Finset ℤ → Finset ℤ → Prop) (d : ℕ) (hd : 1 ≤ d)
    (hmin : ∀ X Y : Finset ℤ, X.Nonempty → eqn X Y → d ≤ X.card + Y.card)
    (lead : ∀ A B : Finset ℤ, ¬ eqn A B → ∃ z : ℤ, ∀ X Y : Finset ℤ,
      eqn X Y → ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
      (∑ i ∈ A, if x+(z-i) ∈ Y then (1:ℝ) else 0) ≠
        (∑ j ∈ B, if x+(z-j) ∈ X then (1:ℝ) else 0))
    (pascal : ∀ a b : ℕ, 1 ≤ a+b →
      (Nat.choose (a+b-1) (a-1) * b^(a-1) * a^b * b * (if a=0 then 0 else 1)) +
      (Nat.choose (a+b-1) a * (b-1)^a * (a+1)^(b-1) * (a+1) * (if b=0 then 0 else 1)) ≤
      Nat.choose (a+b) a * b^a * (a+1)^b) :
    ∃ F : Finset (Finset ℤ × Finset ℤ),
      (∀ T ∈ F, 0 ∈ T.1 ∧ T.1.card + T.2.card = d) ∧
      (∀ a b : ℕ, 1 ≤ a → a+b=d →
        (F.filter fun T => T.1.card = a).card ≤ Nat.choose (d-1) (a-1) * b^(a-1) * a^b) ∧
      ∀ X Y : Finset ℤ, X.Nonempty → eqn X Y →
      ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
      ∃ T ∈ F, (∀ i ∈ T.1, x+i ∈ X) ∧ (∀ i ∈ T.2, x+i ∈ Y) := by
  classical
  have hlead (T : Node) : ∃ z : ℤ, ¬ eqn T.1 T.2 → ∀ X Y : Finset ℤ,
      eqn X Y → ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
      (∑ i ∈ T.1, if x+(z-i) ∈ Y then (1:ℝ) else 0) ≠
        (∑ j ∈ T.2, if x+(z-j) ∈ X then (1:ℝ) else 0) := by
    by_cases h : eqn T.1 T.2
    · exact ⟨0, fun nh => (nh h).elim⟩
    obtain ⟨z,hz⟩ := lead T.1 T.2 h
    exact ⟨z,fun _ => hz⟩
  choose z hz using hlead
  have main (k : ℕ) (hk : 1 ≤ k) : k ≤ d →
      ∃ F : Finset Node, valid k F ∧
        ∀ X Y : Finset ℤ, eqn X Y → ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
        ∃ T ∈ F, (∀ i ∈ T.1, x+i ∈ X) ∧ (∀ i ∈ T.2, x+i ∈ Y) := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨{({0},∅)},⟨by simp,?_⟩,?_⟩
      · intro a b ha hb
        obtain rfl : a = 1 := by omega
        obtain rfl : b = 0 := by omega
        simp
        exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_singleton _))
      · intro X Y _ x hx _
        exact ⟨_,Finset.mem_singleton_self _,by simpa,by simp⟩
    | succ k hk ih =>
      intro hk'
      obtain ⟨F,hF,hcover⟩ := ih (by omega)
      refine ⟨grow z F, advance z hF pascal hk,?_⟩
      intro X Y he x hx hx'
      obtain ⟨T,hT,hxT,hyT⟩ := hcover X Y he x hx hx'
      obtain ⟨h0,hsize⟩ := hF.1 T hT
      have nh : ¬eqn T.1 T.2 := fun h => absurd (hmin _ _ ⟨0,h0⟩ h) (by omega)
      obtain ⟨t,ht,hu,hv⟩ := extend z T X Y x hxT hyT (hz T nh X Y he x hx hx')
      exact ⟨t, Finset.mem_biUnion.mpr ⟨T,hT,ht⟩, hu,hv⟩
  obtain ⟨F,hF,h⟩ := main d hd le_rfl
  exact ⟨F,hF.1,hF.2,fun X Y _ => h X Y⟩
end GF1355

set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Gf04 : (open scoped Classical in
∀ p w : ℤ →₀ ℝ, p ≠ 0 → w ≠ 0 → ∀ d : ℕ, 1 ≤ d →
let mul := fun (h : ℤ →₀ ℝ) (A : Finset ℤ) (z : ℤ) => ∑ i ∈ A, h (z-i)
let eqn := fun (X Y : Finset ℤ) => ∀ z : ℤ, mul w X z = mul p Y z
(∀ X Y : Finset ℤ, X.Nonempty → eqn X Y → d ≤ X.card + Y.card) →
∃ F : Finset (Finset ℤ × Finset ℤ),
 (∀ T ∈ F, 0 ∈ T.1 ∧ T.1.card + T.2.card = d) ∧
 (∀ a b : ℕ, 1 ≤ a → a+b=d →
   (F.filter fun T => T.1.card = a).card ≤ Nat.choose (d-1) (a-1) * b^(a-1) * a^b) ∧
 ∀ X Y : Finset ℤ, X.Nonempty → eqn X Y →
 ∀ x ∈ X, (∀ u ∈ X, x ≤ u) →
 ∃ T ∈ F, (∀ i ∈ T.1, x+i ∈ X) ∧ (∀ i ∈ T.2, x+i ∈ Y)) := by
  intro p w hp hw d hd mul eqn hmin
  exact GF1355.tree eqn d hd hmin (GF1355.lead p w hp hw) GF1355.pascal

