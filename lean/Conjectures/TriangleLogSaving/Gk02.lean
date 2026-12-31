import Mathlib

namespace GK

def D (k : ℕ) := 4*k+1
def P (k : ℕ) : Finset ℕ := {0, D k, 3*D k}
def Q (k : ℕ) : Finset ℕ := {20*D k, 21*D k, 23*D k}
def X (k j : ℕ) : Finset ℕ :=
  {4*D k+j,11*D k+j,12*D k-j,13*D k-j,14*D k-j,15*D k-j,18*D k-j,19*D k-j}
def Y (k j : ℕ) : Finset ℕ := {8*D k+j,10*D k+j,11*D k+j,12*D k-j,14*D k-j,15*D k-j}
def LX (k : ℕ) := Finset.Icc 1 k
def LY (k : ℕ) := Finset.Icc (k+1) (2*k)
def E (k : ℕ) := ((LX k).biUnion (X k)) ∪ ((LY k).biUnion (Y k))
def J (k : ℕ) := Finset.Icc 1 (23*D k)
def C (R : Type) [Ring R] (k d x : ℕ) : R :=
   (((P k).filter fun p => Nat.dist p x = d).card : R) -
   (((Q k).filter fun q => Nat.dist q x = d).card : R)
def row {R : Type} [Ring R] (k d : ℕ) (w : ℕ → R) :=
  ∑ x ∈ E k, C R k d x * w x
def good {R : Type} [Ring R] {A : Type} [AddCommGroup A]
    (k : ℕ) (π : R →+ A) (F : Finset ℕ) : Prop :=
  ∀ w : ℕ → R, (∀ x ∈ F, π (w x) = 0) → (∀ d ∈ J k, π (row k d w) = 0) →
    ∀ x ∈ E k, π (w x) = 0

theorem xSub {k j : ℕ} (hj : j ∈ LX k) : X k j ⊆ E k :=
  fun _ hx => Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))

theorem ySub {k j : ℕ} (hj : j ∈ LY k) : Y k j ⊆ E k :=
  fun _ hx => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))

theorem xBound {k j : ℕ} (hj : j ∈ LX k) : 1 ≤ j ∧ j ≤ 2*k := by
  rw [LX, Finset.mem_Icc] at hj
  omega

theorem yBound {k j : ℕ} (hj : j ∈ LY k) : 1 ≤ j ∧ j ≤ 2*k := by
  rw [LY, Finset.mem_Icc] at hj
  omega

theorem eCases {k x : ℕ} (h : x ∈ E k) :
    (∃ j ∈ LX k, x ∈ X k j) ∨ (∃ j ∈ LY k, x ∈ Y k j) := by
  simpa only [E, Finset.mem_union, Finset.mem_biUnion] using h

end GK

namespace GK

variable {k j i r s : ℕ}

theorem plusMod (r : ℕ) (hj : j ≤ 2*k) : (r*D k+j) % D k = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (show j < D k by unfold D; omega)]

theorem minusMod (hr : 0 < r) (hj : 1 ≤ j ∧ j ≤ 2*k) :
    (r*D k-j) % D k = D k-j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_mul, Nat.add_sub_assoc (by unfold D; omega), Nat.mul_comm r, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show D k - j < D k by unfold D; omega)]

def tag (k j x : ℕ) : Prop := x % D k = j ∨ x % D k = D k - j

theorem tagUniq {x : ℕ} (hi : 1 ≤ i ∧ i ≤ 2*k) (hj : 1 ≤ j ∧ j ≤ 2*k)
    (h : tag k i x) (h' : tag k j x) : i = j := by
  unfold tag D at *
  omega

theorem tagX {x : ℕ} (hj : j ∈ LX k) (hx : x ∈ X k j) : tag k j x := by
  have h := xBound hj
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (plusMod _ h.2)
  · exact .inl (plusMod _ h.2)
  all_goals exact .inr (minusMod (by decide) h)

theorem tagY {x : ℕ} (hj : j ∈ LY k) (hx : x ∈ Y k j) : tag k j x := by
  have h := yBound hj
  simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (plusMod _ h.2)
  · exact .inl (plusMod _ h.2)
  · exact .inl (plusMod _ h.2)
  all_goals exact .inr (minusMod (by decide) h)

end GK

namespace GK

variable {k j d r : ℕ} (R : Type) [Ring R]

def mark (R : Type) [Ring R] (d x : ℕ) : R := if x = d then 1 else 0

def wave (R : Type) [Ring R] (k j d r : ℕ) : R :=
  mark R d (r*D k+j) - mark R d ((20-r)*D k-j)

theorem center {x : ℕ} (h₁ : 3*D k ≤ x) (h₂ : x ≤ 20*D k) :
    C R k d x = mark R d x + (mark R d (x-D k) + mark R d (x-3*D k)) -
      (mark R d (20*D k-x) + (mark R d (21*D k-x) + mark R d (23*D k-x))) := by
  unfold C P Q
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter]
  have h : 0 < D k := by unfold D; omega
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  simp only [mark, Nat.dist_eq_sub_of_le (show 0 ≤ x by omega),
    Nat.dist_eq_sub_of_le (show D k ≤ x by omega), Nat.dist_eq_sub_of_le h₁,
    Nat.dist_eq_sub_of_le_right h₂, Nat.dist_eq_sub_of_le_right (show x ≤ 21*D k by omega),
    Nat.dist_eq_sub_of_le_right (show x ≤ 23*D k by omega), Nat.sub_zero]

theorem cp (hj : 1 ≤ j ∧ j ≤ 2*k) (hr : 4 ≤ r ∧ r ≤ 11) :
    C R k d (r*D k+j) = wave R k j d r + (wave R k j d (r-1) + wave R k j d (r-3)) := by
  have hD : 2*k < D k := by unfold D; omega
  have h₁ := Nat.mul_le_mul_right (D k) hr.1
  have h₂ := Nat.mul_le_mul_right (D k) hr.2
  rw [center R (by omega) (by omega)]
  unfold wave
  rw [show 20-(r-1) = 21-r by omega, show 20-(r-3) = 23-r by omega]
  simp only [Nat.sub_mul, Nat.one_mul]
  rw [show r*D k+j-D k = r*D k-D k+j by omega,
    show r*D k+j-3*D k = r*D k-3*D k+j by omega,
    show 20*D k-(r*D k+j) = 20*D k-r*D k-j by omega,
    show 21*D k-(r*D k+j) = 21*D k-r*D k-j by omega,
    show 23*D k-(r*D k+j) = 23*D k-r*D k-j by omega]
  abel

theorem cm (hj : 1 ≤ j ∧ j ≤ 2*k) (hr : 12 ≤ r ∧ r ≤ 19) :
    C R k d (r*D k-j) = -(wave R k j d (20-r) + (wave R k j d (21-r) + wave R k j d (23-r))) := by
  have hD : 2*k < D k := by unfold D; omega
  have h₁ := Nat.mul_le_mul_right (D k) hr.1
  have h₂ := Nat.mul_le_mul_right (D k) hr.2
  rw [center R (by omega) (by omega)]
  unfold wave
  rw [show 20-(20-r) = r by omega, show 20-(21-r) = r-1 by omega, show 20-(23-r) = r-3 by omega]
  simp only [Nat.sub_mul, Nat.one_mul]
  rw [show r*D k-j-D k = r*D k-D k-j by omega,
    show r*D k-j-3*D k = r*D k-3*D k-j by omega,
    show 20*D k-(r*D k-j) = 20*D k-r*D k+j by omega,
    show 21*D k-(r*D k-j) = 21*D k-r*D k+j by omega,
    show 23*D k-(r*D k-j) = 23*D k-r*D k+j by omega]
  abel

end GK

namespace GK
def property : Prop :=
  ∀ (k : ℕ) (R A : Type) [Ring R] [AddCommGroup A] (π : R →+ A) (F : Finset ℕ),
    good k π F ↔
      ((∀ c : R, π (c+c) = 0 → π c = 0) ∨ (∀ j ∈ LX k, ∃ x ∈ F, x ∈ X k j)) ∧
      ((∀ c : R, π (c+c+c) = 0 → π c = 0) ∨ (∀ j ∈ LY k, ∃ x ∈ F, x ∈ Y k j))
end GK

namespace GK

theorem hitLower (I : Finset ℕ) (A : ℕ → Finset ℕ) (F : Finset ℕ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hh : ∀ i ∈ I, ∃ x ∈ F, x ∈ A i) : I.card ≤ F.card := by
  choose! f hf hg using hh
  refine Finset.card_le_card_of_injOn f (fun i hi => hf i hi) ?_
  intro i hi j hj eq
  by_contra hne
  exact Finset.disjoint_left.mp (hd i hi j hj hne) (hg i hi) (eq.symm ▸ hg j hj)

theorem hitUpper (I : Finset ℕ) (A : ℕ → Finset ℕ) (E : Finset ℕ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hn : ∀ i ∈ I, (A i).Nonempty) (he : ∀ i ∈ I, A i ⊆ E) :
    ∃ F ⊆ E, F.card=I.card ∧ ∀ i ∈ I, ∃ x ∈ F, x ∈ A i := by
  choose! f hf using hn
  have hh : ∀ i ∈ I, ∃ x ∈ I.image f, x ∈ A i :=
    fun i hi => ⟨f i, Finset.mem_image_of_mem f hi,hf i hi⟩
  refine ⟨I.image f, ?_, le_antisymm Finset.card_image_le (hitLower I A _ hd hh), hh⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact he i hi (hf i hi)

end GK

namespace GK

variable {k i j : ℕ} (R : Type) [Ring R]

theorem waveAt (u r : ℕ) (hi : 1 ≤ i ∧ i ≤ 2*k) (hj : 1 ≤ j ∧ j ≤ 2*k) :
    wave R k j (u*D k+i) r =
      if j = i then if r = u then 1 else 0 else 0 := by
  have h₁ : (20-r)*D k-j ≠ u*D k+i := by
    intro he
    by_cases hr : 0 < 20-r
    · have e := congrArg (· % D k) he
      rw [minusMod hr hj, plusMod u hi.2] at e
      unfold D at e
      omega
    rw [show 20-r = 0 by omega, zero_mul, Nat.zero_sub] at he
    omega
  unfold wave mark
  rw [ite_eq_right h₁, sub_zero]
  by_cases h : j = i
  · subst j
    have hD : 0 < D k := by unfold D; omega
    simp only [Nat.add_right_cancel_iff, Nat.mul_left_inj hD.ne', ↓reduceIte]
  have e : r*D k+j ≠ u*D k+i := by
    intro h'
    have hd := congrArg (· % D k) h'
    rw [plusMod r hj.2, plusMod u hi.2] at hd
    exact h hd
  rw [ite_eq_right e, ite_eq_right h]

theorem offX {x : ℕ} (u : ℕ) (hi : 1 ≤ i ∧ i ≤ 2*k)
    (hj : j ∈ LX k) (hne : j ≠ i) (hx : x ∈ X k j) :
    C R k (u*D k+i) x = 0 := by
  have h := xBound hj
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first | rw [cp R h (by decide)] | rw [cm R h (by decide)]
    simp [fun r => waveAt R u r hi h, hne]

theorem offY {x : ℕ} (u : ℕ) (hi : 1 ≤ i ∧ i ≤ 2*k)
    (hj : j ∈ LY k) (hne : j ≠ i) (hx : x ∈ Y k j) :
    C R k (u*D k+i) x = 0 := by
  have h := yBound hj
  simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first | rw [cp R h (by decide)] | rw [cm R h (by decide)]
    simp [fun r => waveAt R u r hi h, hne]

variable {R : Type} [Ring R]

theorem locX (w : ℕ → R) (hj : j ∈ LX k) (u : ℕ) :
    row k (u*D k+j) w = ∑ x ∈ X k j, C R k (u*D k+j) x * w x := by
  symm
  refine Finset.sum_subset (xSub hj) ?_
  intro x hx hn
  rcases eCases hx with ⟨a, ha, hax⟩ | ⟨a, ha, hax⟩
  · have e : a ≠ j := fun h => hn (h ▸ hax)
    rw [offX R u (xBound hj) ha e hax, zero_mul]
  have e : a ≠ j := by
    rw [LX, Finset.mem_Icc] at hj
    rw [LY, Finset.mem_Icc] at ha
    omega
  rw [offY R u (xBound hj) ha e hax, zero_mul]

theorem locY (w : ℕ → R) (hj : j ∈ LY k) (u : ℕ) :
    row k (u*D k+j) w = ∑ x ∈ Y k j, C R k (u*D k+j) x * w x := by
  symm
  refine Finset.sum_subset (ySub hj) ?_
  intro x hx hn
  rcases eCases hx with ⟨a, ha, hax⟩ | ⟨a, ha, hax⟩
  · have e : a ≠ j := by
      rw [LY, Finset.mem_Icc] at hj
      rw [LX, Finset.mem_Icc] at ha
      omega
    rw [offX R u (yBound hj) ha e hax, zero_mul]
  have e : a ≠ j := fun h => hn (h ▸ hax)
  rw [offY R u (yBound hj) ha e hax, zero_mul]

end GK

namespace GK

variable {k j d : ℕ} {R : Type} [Ring R]

def polyX (k j : ℕ) (w : ℕ → R) (t : ℕ → R) : R :=
  (t 4 + (t 3 + t 1)) * w (4*D k+j) +
    (t 11 + (t 10 + t 8)) * w (11*D k+j) +
    -(t 8 + (t 9 + t 11)) * w (12*D k-j) +
    -(t 7 + (t 8 + t 10)) * w (13*D k-j) +
    -(t 6 + (t 7 + t 9)) * w (14*D k-j) +
    -(t 5 + (t 6 + t 8)) * w (15*D k-j) +
    -(t 2 + (t 3 + t 5)) * w (18*D k-j) +
    -(t 1 + (t 2 + t 4)) * w (19*D k-j)

set_option maxHeartbeats 1000000 in
theorem expX (w : ℕ → R) (hj : j ∈ LX k) :
    (∑ x ∈ X k j, C R k d x * w x) = polyX k j w (wave R k j d) := by
  have h := xBound hj
  have hD : 2*j < D k := by unfold D; omega
  unfold X polyX
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton]
  rw [cp R (r := 4) h (by decide),
    cp R (r := 11) h (by decide),
    cm R (r := 12) h (by decide),
    cm R (r := 13) h (by decide),
    cm R (r := 14) h (by decide),
    cm R (r := 15) h (by decide),
    cm R (r := 18) h (by decide),
    cm R (r := 19) h (by decide)]
  abel

def polyY (k j : ℕ) (w : ℕ → R) (t : ℕ → R) : R :=
  (t 8 + (t 7 + t 5)) * w (8*D k+j) +
    (t 10 + (t 9 + t 7)) * w (10*D k+j) +
    (t 11 + (t 10 + t 8)) * w (11*D k+j) +
    -(t 8 + (t 9 + t 11)) * w (12*D k-j) +
    -(t 6 + (t 7 + t 9)) * w (14*D k-j) +
    -(t 5 + (t 6 + t 8)) * w (15*D k-j)

set_option maxHeartbeats 1000000 in
theorem expY (w : ℕ → R) (hj : j ∈ LY k) :
    (∑ x ∈ Y k j, C R k d x * w x) = polyY k j w (wave R k j d) := by
  have h := yBound hj
  have hD : 2*j < D k := by unfold D; omega
  unfold Y polyY
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton]
  rw [cp R (r := 8) h (by decide),
    cp R (r := 10) h (by decide),
    cp R (r := 11) h (by decide),
    cm R (r := 12) h (by decide),
    cm R (r := 14) h (by decide),
    cm R (r := 15) h (by decide)]
  abel

end GK

namespace GK

variable {k j : ℕ} {R A : Type} [Ring R] [AddCommGroup A]
    (π : R →+ A) (w : ℕ → R)

theorem rowsX (hw : ∀ d ∈ J k, π (row k d w) = 0) (hj : j ∈ LX k)
    (u : ℕ) (hu : u ≤ 11) :
    π (polyX k j w (fun r => if r = u then 1 else 0)) = 0 := by
  have h := xBound hj
  have hD : 2*k < D k := by unfold D; omega
  have hmul := Nat.mul_le_mul_right (D k) hu
  have hd : u*D k+j ∈ J k := by rw [J, Finset.mem_Icc]; omega
  have he := hw _ hd
  rw [locX w hj, expX w hj] at he
  have hh : wave R k j (u*D k+j) = (fun r => if r = u then 1 else 0) := by
    funext r
    rw [waveAt R u r h h, ite_eq_left rfl]
  rwa [hh] at he

theorem rowsY (hw : ∀ d ∈ J k, π (row k d w) = 0) (hj : j ∈ LY k)
    (u : ℕ) (hu : u ≤ 11) :
    π (polyY k j w (fun r => if r = u then 1 else 0)) = 0 := by
  have h := yBound hj
  have hD : 2*k < D k := by unfold D; omega
  have hmul := Nat.mul_le_mul_right (D k) hu
  have hd : u*D k+j ∈ J k := by rw [J, Finset.mem_Icc]; omega
  have he := hw _ hd
  rw [locY w hj, expY w hj] at he
  have hh : wave R k j (u*D k+j) = (fun r => if r = u then 1 else 0) := by
    funext r
    rw [waveAt R u r h h, ite_eq_left rfl]
  rwa [hh] at he

end GK

namespace GK

variable {k j : ℕ} {R A : Type} [Ring R] [AddCommGroup A]
    (π : R →+ A) (w : ℕ → R)

theorem upperX (hw : ∀ d ∈ J k, π (row k d w) = 0) (hj : j ∈ LX k) : 
    π (w (4*D k+j) + w (4*D k+j)) = 0 ∧
    ∀ x ∈ X k j, π (w x) = 0 ↔ π (w (4*D k+j)) = 0 := by
  have e1 := rowsX π w hw hj 1 (by decide)
  have e3 := rowsX π w hw hj 3 (by decide)
  have e2 := rowsX π w hw hj 2 (by decide)
  have e5 := rowsX π w hw hj 5 (by decide)
  have e6 := rowsX π w hw hj 6 (by decide)
  have e7 := rowsX π w hw hj 7 (by decide)
  have e10 := rowsX π w hw hj 10 (by decide)
  have e11 := rowsX π w hw hj 11 (by decide)
  norm_num [polyX] at e1 e3 e2 e5 e6 e7 e10 e11
  rw [← sub_eq_add_neg, sub_eq_zero] at e1 e3 e10 e11
  rw [← neg_add_rev, neg_eq_zero] at e2 e5 e6 e7
  rw [← e1, ← e3] at e2
  have hn := (eq_neg_of_add_eq_zero_left e2).symm
  have f := eq_neg_of_add_eq_zero_right e5
  rw [← e3, hn] at f
  have e := eq_neg_of_add_eq_zero_right e6
  rw [f, hn] at e
  have d := eq_neg_of_add_eq_zero_right e7
  rw [e, hn] at d
  rw [d] at e10
  rw [e10] at e11
  refine ⟨by rwa [map_add], ?_⟩
  intro x hx
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [← e1, ← e3, e10, ← e11, f, e, d]

theorem upperY (hw : ∀ d ∈ J k, π (row k d w) = 0) (hj : j ∈ LY k) :
    π (w (8*D k+j) + w (8*D k+j) + w (8*D k+j)) = 0 ∧
    ∀ x ∈ Y k j, π (w x) = 0 ↔ π (w (8*D k+j)) = 0 := by
  have e5 := rowsY π w hw hj 5 (by decide)
  have e6 := rowsY π w hw hj 6 (by decide)
  have e7 := rowsY π w hw hj 7 (by decide)
  have e10 := rowsY π w hw hj 10 (by decide)
  have e11 := rowsY π w hw hj 11 (by decide)
  have e9 := rowsY π w hw hj 9 (by decide)
  norm_num [polyY] at e5 e6 e7 e10 e11 e9
  rw [← sub_eq_add_neg, sub_eq_zero] at e5 e11
  rw [← neg_add_rev, neg_eq_zero, ← e5] at e6
  have e := eq_neg_of_add_eq_zero_right e6
  have c := eq_neg_of_add_eq_zero_right e10
  rw [e, neg_neg] at e7
  rw [← e11, c, e, neg_neg, neg_neg] at e9
  have hb := add_right_cancel (add_right_cancel (e9.trans e7.symm))
  rw [hb] at e7 c
  rw [c] at e11
  refine ⟨by rwa [map_add, map_add], ?_⟩
  intro x hx
  simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [← e5, e, hb, c, ← e11, neg_eq_zero]

end GK

namespace GK

variable {k j : ℕ} {R A : Type} [Ring R] [AddCommGroup A] (π : R →+ A)

private theorem waveZero {c : R} (h : π c = 0) (k j d r : ℕ) :
    π (wave R k j d r * c) = 0 := by
  unfold wave mark
  simp only [sub_mul, ite_mul, one_mul, zero_mul, map_sub]
  split_ifs <;> simp [h]

theorem neededX (F : Finset ℕ) (hg : good k π F) (c : R) (hc : π (c+c) = 0) (hne : π c ≠ 0)
    (hj : j ∈ LX k) : ∃ x ∈ F, x ∈ X k j := by
  by_contra! none
  let w (x : ℕ) := if x ∈ X k j then c else 0
  have hf (x : ℕ) (hx : x ∈ F) : π (w x) = 0 := by simp [w, none x hx]
  have hd (d : ℕ) (_ : d ∈ J k) : π (row k d w) = 0 := by
    have sub : row k d w = ∑ x ∈ X k j, C R k d x * c := by
      refine (Finset.sum_subset (xSub hj) ?_).symm.trans ?_
      · intro x _ hx
        simp [w, hx]
      exact Finset.sum_congr rfl fun x hx => by simp [w, hx]
    rw [sub, expX (fun _ => c) hj]
    let t := wave R k j d
    have alg : polyX k j (fun _ => c) t =
        -(t 2 * (c+c) + t 5 * (c+c) + t 6 * (c+c) +
          t 7 * (c+c) + t 8 * (c+c) + t 9 * (c+c)) := by
      simp only [polyX, add_mul, neg_mul, mul_add]
      abel
    rw [alg]
    simp only [map_neg, map_add, t, waveZero π hc, add_zero, neg_zero]
  have hx : 4*D k+j ∈ X k j := by simp [X]
  have hz := hg w hf hd _ (xSub hj hx)
  exact hne (by simpa only [w, ite_eq_left hx] using hz)

theorem neededY (F : Finset ℕ) (hg : good k π F) (c : R) (hc : π (c+c+c) = 0) (hne : π c ≠ 0)
    (hj : j ∈ LY k) : ∃ x ∈ F, x ∈ Y k j := by
  by_contra! none
  let f (x : ℕ) := if x = 11*D k+j ∨ x = 12*D k-j ∨ x = 14*D k-j then -c else c
  let w (x : ℕ) := if x ∈ Y k j then f x else 0
  have hf (x : ℕ) (hx : x ∈ F) : π (w x) = 0 := by simp [w, none x hx]
  have h := yBound hj
  have hD : 2*j < D k := by unfold D; omega
  have h₁ : f (8*D k+j) = c := ite_eq_right (by omega)
  have h₂ : f (10*D k+j) = c := ite_eq_right (by omega)
  have h₃ : f (11*D k+j) = -c := ite_eq_left (.inl rfl)
  have h₄ : f (12*D k-j) = -c := ite_eq_left (.inr (.inl rfl))
  have h₅ : f (14*D k-j) = -c := ite_eq_left (.inr (.inr rfl))
  have h₆ : f (15*D k-j) = c := ite_eq_right (by omega)
  have hd (d : ℕ) (_ : d ∈ J k) : π (row k d w) = 0 := by
    have sub : row k d w = ∑ x ∈ Y k j, C R k d x * f x := by
      refine (Finset.sum_subset (ySub hj) ?_).symm.trans ?_
      · intro x _ hx
        simp [w, hx]
      exact Finset.sum_congr rfl fun x hx => by simp [w, hx]
    rw [sub, expY f hj]
    let t := wave R k j d
    have alg : polyY k j f t = t 7 * (c+c+c) + t 9 * (c+c+c) := by
      simp only [polyY, h₁, h₂, h₃, h₄, h₅, h₆, add_mul, neg_mul, mul_add, mul_neg, neg_neg]
      abel
    rw [alg]
    simp only [map_add, t, waveZero π hc, add_zero]
  have hx : 8*D k+j ∈ Y k j := by simp [Y]
  have hz := hg w hf hd _ (ySub hj hx)
  exact hne (by simpa only [w, ite_eq_left hx, h₁] using hz)

end GK

namespace GK

theorem proven : property := by
  intro k R A _ _ π F
  constructor
  · intro hg
    constructor
    · by_cases h : ∀ c : R, π (c+c) = 0 → π c = 0
      · exact .inl h
      push Not at h
      obtain ⟨c, hc, hne⟩ := h
      exact .inr (fun _ hj => neededX π F hg c hc hne hj)
    by_cases h : ∀ c : R, π (c+c+c) = 0 → π c = 0
    · exact .inl h
    push Not at h
    obtain ⟨c, hc, hne⟩ := h
    exact .inr (fun _ hj => neededY π F hg c hc hne hj)
  rintro ⟨hx, hy⟩ w hf hw x hxe
  rcases eCases hxe with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
  · obtain ⟨hc, he⟩ := upperX π w hw hj
    apply (he x h).mpr
    rcases hx with hzero | hit
    · exact hzero _ hc
    obtain ⟨y, hyf, hyx⟩ := hit j hj
    exact (he y hyx).mp (hf y hyf)
  obtain ⟨hc, he⟩ := upperY π w hw hj
  apply (he x h).mpr
  rcases hy with hzero | hit
  · exact hzero _ hc
  obtain ⟨y, hyf, hyx⟩ := hit j hj
  exact (he y hyx).mp (hf y hyf)

end GK

namespace GK

private def finishHit (I : Finset ℕ) (A : ℕ → Finset ℕ) (F : Finset ℕ) :=
  ∀ j ∈ I, ∃ x ∈ F, x ∈ A j

private def finishCell (k j : ℕ) := if j ≤ k then X k j else Y k j

private theorem finishCard (k b : ℕ) (I : Finset ℕ) (pred : Finset ℕ → Prop)
    (hI : I ⊆ Finset.Icc 1 (2*k)) (hc : I.card = b)
    (heq : ∀ F, pred F ↔ finishHit I (finishCell k) F) :
    (∃ F ⊆ E k, F.card = b ∧ pred F) ∧ (∀ F ⊆ E k, pred F → b ≤ F.card) := by
  have htag (i : ℕ) (hi : i ∈ I) (x : ℕ) (hx : x ∈ finishCell k i) : tag k i x := by
    have hh := Finset.mem_Icc.mp (hI hi)
    unfold finishCell at hx
    split at hx
    · exact tagX (Finset.mem_Icc.mpr (by omega)) hx
    · exact tagY (Finset.mem_Icc.mpr (by omega)) hx
  have hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (finishCell k i) (finishCell k j) := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (tagUniq (Finset.mem_Icc.mp (hI hi)) (Finset.mem_Icc.mp (hI hj))
      (htag i hi x hx) (htag j hj x hy))
  have hn (i : ℕ) (_ : i ∈ I) : (finishCell k i).Nonempty := by
    unfold finishCell
    split
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_insert_self _ _⟩
  have he (i : ℕ) (hi : i ∈ I) : finishCell k i ⊆ E k := by
    have hh := Finset.mem_Icc.mp (hI hi)
    unfold finishCell
    split
    · exact xSub (Finset.mem_Icc.mpr (by omega))
    · exact ySub (Finset.mem_Icc.mpr (by omega))
  constructor
  · obtain ⟨F,hF,heF,hh⟩ := hitUpper I _ _ hd hn he
    exact ⟨F,hF,heF.trans hc,(heq F).mpr hh⟩
  · intro F _ hh
    rw [← hc]
    exact hitLower I _ F hd ((heq F).mp hh)

private theorem finishX (k : ℕ) (F : Finset ℕ) :
    finishHit (LX k) (finishCell k) F ↔ finishHit (LX k) (X k) F := by
  unfold finishHit
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [finishCell, ite_eq_left (Finset.mem_Icc.mp hi).2]

private theorem finishY (k : ℕ) (F : Finset ℕ) :
    finishHit (LY k) (finishCell k) F ↔ finishHit (LY k) (Y k) F := by
  unfold finishHit
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have h := Finset.mem_Icc.mp hi
  rw [finishCell, ite_eq_right (show ¬i ≤ k by omega)]

private theorem finishXY (k : ℕ) (F : Finset ℕ) :
    finishHit (Finset.Icc 1 (2*k)) (finishCell k) F ↔
      finishHit (LX k) (X k) F ∧ finishHit (LY k) (Y k) F := by
  rw [← finishX, ← finishY]
  constructor
  · intro h
    exact ⟨fun i hi => h i (Finset.mem_Icc.mpr (xBound hi)),
      fun i hi => h i (Finset.mem_Icc.mpr (yBound hi))⟩
  · rintro ⟨h1,h2⟩ i hi
    have h := Finset.mem_Icc.mp hi
    by_cases he : i ≤ k
    · exact h1 i (Finset.mem_Icc.mpr ⟨h.1,he⟩)
    · exact h2 i (Finset.mem_Icc.mpr (by omega))

private def modHom (p : ℕ) : ℤ →+ ZMod p :=
  (Int.castRingHom (ZMod p)).toAddMonoidHom

private theorem modHom_zero (p : ℕ) (z : ℤ) :
    modHom p z = 0 ↔ (p:ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z p

private theorem finishTwo {p : ℕ} (hp : p.Prime) :
    (∀ c : ℤ, modHom p (c+c) = 0 → modHom p c = 0) ↔ p ≠ 2 := by
  constructor
  · rintro h rfl
    have h1 := h 1 ((modHom_zero _ _).mpr (by decide))
    exact (by decide : ¬ (↑(2:ℕ) : ℤ) ∣ 1) ((modHom_zero _ _).mp h1)
  · intro h c hc
    let : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hn : ¬ p ∣ 2 := fun h' => h ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h')
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    rw [map_add, ← two_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left h2

private theorem finishThree {p : ℕ} (hp : p.Prime) :
    (∀ c : ℤ, modHom p (c+c+c) = 0 → modHom p c = 0) ↔ p ≠ 3 := by
  constructor
  · rintro h rfl
    have h1 := h 1 ((modHom_zero _ _).mpr (by decide))
    exact (by decide : ¬ (↑(3:ℕ) : ℤ) ∣ 1) ((modHom_zero _ _).mp h1)
  · intro h c hc
    let : Fact p.Prime := ⟨hp⟩
    have h3 : (3 : ZMod p) ≠ 0 := by
      have hn : ¬ p ∣ 3 := fun h' => h ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h')
      simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp hn
    have he : (3 : ZMod p) * modHom p c = 0 := by
      rw [map_add, map_add] at hc
      calc
        _ = modHom p c + modHom p c + modHom p c := by ring
        _ = 0 := hc
    exact (mul_eq_zero.mp he).resolve_left h3

private noncomputable def realHom : ℝ →+ (ℝ ⧸ AddSubgroup.zmultiples (1:ℝ)) :=
  QuotientAddGroup.mk' _

private theorem realHom_zero (x : ℝ) :
    realHom x = 0 ↔ ∃ a : ℤ, x = (a:ℝ) := by
  change (x : ℝ ⧸ AddSubgroup.zmultiples (1:ℝ)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr (fun _ => eq_comm)

private theorem realTwo :
    ¬ (∀ c : ℝ, realHom (c+c) = 0 → realHom c = 0) := by
  intro h
  have hx := h (1/2) ((realHom_zero _).mpr ⟨1,by norm_num⟩)
  obtain ⟨a,ha⟩ := (realHom_zero _).mp hx
  have hz : 2*a = 1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  omega

private theorem realThree :
    ¬ (∀ c : ℝ, realHom (c+c+c) = 0 → realHom c = 0) := by
  intro h
  have hx := h (1/3) ((realHom_zero _).mpr ⟨1,by norm_num⟩)
  obtain ⟨a,ha⟩ := (realHom_zero _).mp hx
  have hz : 3*a = 1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  omega

theorem finish (hprop : GK.property) : (open scoped Classical in
∀ k : ℕ, 1 ≤ k →
let D := 4*k+1
let n := 23*D
let P : Finset ℕ := {0,D,3*D}
let Q : Finset ℕ := {20*D,21*D,23*D}
let X := fun j : ℕ => ({4*D+j,11*D+j,12*D-j,13*D-j,14*D-j,15*D-j,18*D-j,19*D-j} : Finset ℕ)
let Y := fun j : ℕ => ({8*D+j,10*D+j,11*D+j,12*D-j,14*D-j,15*D-j} : Finset ℕ)
let E := ((Finset.Icc 1 k).biUnion X) ∪ ((Finset.Icc (k+1) (2*k)).biUnion Y)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
  ∀ x ∈ E, w x = 0
let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
  ∀ x ∈ E, Z (w x)
let C := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℤ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℤ)
let test := fun (p : ℕ) (F : Finset ℕ) => ∀ z : ℕ → ℤ,
  (∀ x ∈ F, (p:ℤ) ∣ z x) →
  (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ E, C d x * z x) →
  ∀ x ∈ E, (p:ℤ) ∣ z x
recover ∅ ∧
(∀ p : ℕ, p.Prime →
  let b := if p = 2 ∨ p = 3 then k else 0
  (∃ F ⊆ E, F.card = b ∧ test p F) ∧
  (∀ F ⊆ E, test p F → b ≤ F.card)) ∧
(∃ F ⊆ E, F.card = 2*k ∧ saturate F) ∧
(∀ F ⊆ E, saturate F → 2*k ≤ F.card)) := by
  classical
  intro k _ D n P Q X Y E M J Z recover saturate C test
  have teq (p : ℕ) (hp : p.Prime) (F : Finset ℕ) :
      test p F ↔ (p ≠ 2 ∨ finishHit (LX k) (GK.X k) F) ∧
        (p ≠ 3 ∨ finishHit (LY k) (GK.Y k) F) := by
    have ht : test p F ↔ good k (modHom p) F := by
      simp only [good, modHom_zero]
      rfl
    rw [ht, hprop, finishTwo hp, finishThree hp]
    rfl
  have seq (F : Finset ℕ) :
      saturate F ↔ finishHit (Finset.Icc 1 (2*k)) (finishCell k) F := by
    have hs : saturate F ↔ good k realHom F := by
      simp only [good, realHom_zero]
      rfl
    rw [hs, hprop, finishXY]
    simp only [realTwo, realThree, false_or]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change good k (AddMonoidHom.id ℝ) ∅
    apply (hprop k _ _ _ _).mpr
    constructor
    · left
      intro c hc
      change c+c = 0 at hc
      change c = 0
      linarith
    · left
      intro c hc
      change c+c+c = 0 at hc
      change c = 0
      linarith
  · intro p hp b
    by_cases he : p = 2
    · refine finishCard k b (LX k) (test p) (fun _ h => Finset.mem_Icc.mpr (xBound h)) ?_ ?_
      · simp [LX, Nat.card_Icc,b,he]
      · intro F
        rw [teq p hp F,finishX]
        simp [he]
    by_cases hf : p = 3
    · refine finishCard k b (LY k) (test p) (fun _ h => Finset.mem_Icc.mpr (yBound h)) ?_ ?_
      · simp only [LY,Nat.card_Icc,b,ite_eq_left (Or.inr hf : p = 2 ∨ p = 3)]
        omega
      · intro F
        rw [teq p hp F,finishY]
        simp [hf]
    · refine finishCard k b ∅ (test p) (Finset.empty_subset _) ?_ ?_
      · simp [b,he,hf]
      · intro F
        rw [teq p hp F]
        simp [he,hf,finishHit]
  · exact finishCard k (2*k) (Finset.Icc 1 (2*k)) saturate (Finset.Subset.refl _)
      (by rw [Nat.card_Icc]; omega) seq

end GK

theorem Conjectures.TriangleLogSaving.Gk02 : (open scoped Classical in
∀ k : ℕ, 1 ≤ k →
let D := 4*k+1
let n := 23*D
let P : Finset ℕ := {0,D,3*D}
let Q : Finset ℕ := {20*D,21*D,23*D}
let X := fun j : ℕ => ({4*D+j,11*D+j,12*D-j,13*D-j,14*D-j,15*D-j,18*D-j,19*D-j} : Finset ℕ)
let Y := fun j : ℕ => ({8*D+j,10*D+j,11*D+j,12*D-j,14*D-j,15*D-j} : Finset ℕ)
let E := ((Finset.Icc 1 k).biUnion X) ∪ ((Finset.Icc (k+1) (2*k)).biUnion Y)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
  ∀ x ∈ E, w x = 0
let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
  ∀ x ∈ E, Z (w x)
let C := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℤ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℤ)
let test := fun (p : ℕ) (F : Finset ℕ) => ∀ z : ℕ → ℤ,
  (∀ x ∈ F, (p:ℤ) ∣ z x) →
  (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ E, C d x * z x) →
  ∀ x ∈ E, (p:ℤ) ∣ z x
recover ∅ ∧
(∀ p : ℕ, p.Prime →
  let b := if p = 2 ∨ p = 3 then k else 0
  (∃ F ⊆ E, F.card = b ∧ test p F) ∧
  (∀ F ⊆ E, test p F → b ≤ F.card)) ∧
(∃ F ⊆ E, F.card = 2*k ∧ saturate F) ∧
(∀ F ⊆ E, saturate F → 2*k ≤ F.card)) := by
  exact GK.finish GK.proven
