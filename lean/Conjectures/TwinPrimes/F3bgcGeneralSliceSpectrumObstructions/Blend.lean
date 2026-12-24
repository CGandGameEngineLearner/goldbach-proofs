import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Charges
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Intervals for the labels. The integer centres separate all subset sums.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

def five : Block := {0,1,2,3,4}
def four : Block := {0,1,2,3}

theorem sum_five {A : Type} [AddCommMonoid A] (f : I → A) :
    ∑ i ∈ five, f i = f 0+(f 1+(f 2+(f 3+f 4))) := by
  rw [five,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]

theorem sum_four {A : Type} [AddCommMonoid A] (f : I → A) :
    ∑ i ∈ four, f i = f 0+(f 1+(f 2+f 3)) := by
  rw [four,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]

theorem five_card : five.card = 5 := by decide
theorem four_card : four.card = 4 := by decide
theorem five_mem (i : I) : i ∈ five := by fin_cases i <;> decide
theorem four_mem {i : I} : i ∈ four ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  simp only [four,mem_insert,mem_singleton]

def narrow (c m : I → ℕ) (S : Block) (L : ℕ) :=
  ∀ i ∈ S, m i ≤ c i * (100*L) + 8*L ∧ c i * (100*L) ≤ m i + 8*L

def separates (S : Block) (c : I → ℕ) :=
  ∀ B ⊆ S, ∀ C ⊆ S, degreeOf c B = degreeOf c C → B = C

variable {S B C : Block} {m c : I → ℕ} {L n : ℕ}

theorem narrow.sum (a : narrow c m S L) (hB : B ⊆ S) :
    degreeOf m B ≤ degreeOf c B * (100*L) + 40*L ∧
    degreeOf c B * (100*L) ≤ degreeOf m B + 40*L := by
  have h₁ := sum_le_sum (s := B) fun i hi => (a _ (hB hi)).1
  have h₂ := sum_le_sum (s := B) fun i hi => (a _ (hB hi)).2
  have hb : B.card ≤ 5 := by simpa [I] using card_le_univ B
  have he : B.card*(8*L) ≤ 40*L := (Nat.mul_le_mul_right _ hb).trans (by omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul] at h₁ h₂
  exact ⟨h₁.trans (Nat.add_le_add_left he _),h₂.trans (Nat.add_le_add_left he _)⟩

theorem narrow.separates (a : narrow c m S L) (hL : 0 < L) (h : separates S c) :
    separates S m := by
  intro B hb C hc he
  apply h B hb C hc
  have x := a.sum hb
  have y := a.sum hc
  by_contra ne
  rcases lt_or_gt_of_ne ne with hl|hl
  · have hx := Nat.mul_le_mul_right (100*L) (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hx
    omega
  have hx := Nat.mul_le_mul_right (100*L) (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at hx
  omega

theorem byDigits (S : Block) (c : I → ℕ)
    (h : ∀ u : I → ℤ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) →
      (∑ i ∈ S, (c i:ℤ)*u i) = 0 → ∀ i ∈ S, u i = 0) : separates S c := by
  intro B hb C hc he
  let u (i : I) := (if i ∈ B then (1:ℤ) else 0) - (if i ∈ C then 1 else 0)
  have hu (i : I) : -1 ≤ u i ∧ u i ≤ 1 := by unfold u; split_ifs <;> norm_num
  have he' : (∑ i ∈ S, (c i:ℤ)*u i) = 0 := by
    simp only [u,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_mem,
      inter_eq_right.mpr hb,inter_eq_right.mpr hc,sub_eq_zero]
    exact_mod_cast he
  have hh := h u hu he'
  ext i
  by_cases hi : i ∈ S
  · have hg := hh i hi
    by_cases h₁ : i ∈ B <;> by_cases h₂ : i ∈ C <;> simp [u,h₁,h₂] at hg ⊢
  exact iff_of_false (mt (@hb i) hi) (mt (@hc i) hi)

def cFive : I → ℕ := ![1001,1002,1004,1008,1016]
def cFour (t : ℕ) : I → ℕ := ![2391-t,t,1310,1330,0]

theorem cFive_size (i : I) : 1001 ≤ cFive i ∧ cFive i ≤ 1016 := by
  fin_cases i <;> decide

theorem digitsFive : separates five cFive := by
  refine byDigits _ _ fun u hu he i _ => ?_
  rw [sum_five] at he
  change 1001*u 0+(1002*u 1+(1004*u 2+(1008*u 3+1016*u 4))) = 0 at he
  have ha := hu 0
  have hb := hu 1
  have hc := hu 2
  have hd := hu 3
  have he' := hu 4
  have hs : u 0+u 1+u 2+u 3+u 4 = 0 := by omega
  have hy : u 0=0 ∧ u 1=0 ∧ u 2=0 ∧ u 3=0 ∧ u 4=0 := by omega
  fin_cases i
  · exact hy.1
  · exact hy.2.1
  · exact hy.2.2.1
  · exact hy.2.2.2.1
  exact hy.2.2.2.2

theorem digitsFour_aux {t : ℕ} (ht : (1001 ≤ t ∧ t ≤ 1016) ∨ t = 1150)
    {a b c d : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (he : ((2391-t:ℕ):ℤ)*a+((t:ℤ)*b+(1310*c+1330*d)) = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  rcases ht with ht|rfl
  · have h₁ : |(t:ℤ)-1001| ≤ 15 := abs_le.mpr (by omega)
    have h₂ : |b-a| ≤ 2 := abs_le.mpr (by omega)
    have h₃ : |((t:ℤ)-1001)*(b-a)| ≤ 30 := by
      rw [abs_mul]
      exact mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)
    have h₄ := abs_le.mp h₃
    rw [Nat.cast_sub (by omega : t ≤ 2391),Nat.cast_ofNat] at he
    have h₅ : 1390*a + 1001*b + 1310*c + 1330*d + ((t:ℤ)-1001)*(b-a) = 0 := by
      linear_combination he
    have hs : a+b+c+d = 0 := by omega
    have hy : b=0 := by omega
    have hz : a=0 := by omega
    rw [hy,hz,mul_zero,mul_zero] at he
    omega
  norm_num at he
  have hs : a+b+c+d = 0 := by omega
  omega

theorem digitsFour {t : ℕ} (ht : (1001 ≤ t ∧ t ≤ 1016) ∨ t = 1150) :
    separates four (cFour t) := by
  refine byDigits _ _ fun u hu he i hi => ?_
  rw [sum_four] at he
  have h := digitsFour_aux ht (hu 0) (hu 1) (hu 2) (hu 3) he
  rcases four_mem.mp hi with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
A coupled collection of degree vectors. The free coordinates are
the offsets of the four non-root labels and two additional offsets.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

abbrev Coord := Fin 7
abbrev Box (L : ℕ) := Coord → Fin L

structure Frame (n L : ℕ) : Prop where
  pos : 0 < L
  lo : 503100 * L ≤ n
  hi : n ≤ 503101 * L

variable {L n : ℕ} {x : Box L} {i : I} {j : Option I}

theorem getFrame (h : 503100*503100 ≤ n) : Frame n (n/503100) :=
  ⟨by omega,by omega,by omega⟩

def tally (x : Box L) := 403000*L+(x 1).val+(x 2).val+(x 3).val+(x 4).val

def mFive (n : ℕ) (x : Box L) : I → ℕ :=
  ![n - tally x,100200*L+(x 1).val,100400*L+(x 2).val,
    100800*L+(x 3).val,101600*L+(x 4).val]

def center (j : Option I) : ℕ := match j with
  | none => 1150
  | some i => cFive i

def shared (n : ℕ) (x : Box L) (j : Option I) : ℕ := match j with
  | none => 115000*L+(x 1).val
  | some i => mFive n x i

def tallyFour (n : ℕ) (x : Box L) (j : Option I) :=
  264000*L+(x 5).val+(x 6).val+shared n x j

def mFour (n : ℕ) (j : Option I) (x : Box L) : I → ℕ :=
  ![n - tallyFour n x j,shared n x j,131000*L+(x 5).val,133000*L+(x 6).val,0]

theorem center_range (j : Option I) : (1001 ≤ center j ∧ center j ≤ 1016) ∨ center j = 1150 := by
  cases j with
  | none => exact Or.inr rfl
  | some i => exact Or.inl (cFive_size i)

theorem Frame.tally (h : Frame n L) (x : Box L) : Counter.tally x ≤ n := by
  have := h.lo
  unfold Counter.tally
  omega

theorem Frame.coverFive (h : Frame n L) (x : Box L) :
    100100*L ≤ mFive n x i + 4*L ∧ mFive n x i ≤ 101601*L := by
  have := h.lo
  have := h.hi
  fin_cases i <;> simp [mFive,Counter.tally] <;> omega

theorem Frame.windowFive (h : Frame n L) (x : Box L) (i : I) :
    mFive n x i ≤ cFive i * (100*L) + 4*L ∧ cFive i * (100*L) ≤ mFive n x i + 4*L := by
  have := h.lo
  have := h.hi
  fin_cases i <;> simp [mFive,cFive,Counter.tally] <;> omega

theorem Frame.labelFive (h : Frame n L) (x : Box L) :
    Labels n five (mFive n x) := by
  refine ⟨five_mem _,?_,fun i _ => ?_,?_⟩
  · have ht := h.tally x
    rw [degreeOf,sum_five]
    simp [mFive]
    unfold Counter.tally at *
    omega
  · have hx := h.coverFive (i := i) x
    have := h.lo
    have := h.hi
    have := h.pos
    omega
  have hw : narrow cFive (mFive n x) five L := by
    intro i _
    have := h.windowFive x i
    omega
  exact hw.separates h.pos digitsFive

theorem Frame.sharedRange (h : Frame n L) (x : Box L) (j : Option I) :
    100096*L ≤ shared n x j ∧ shared n x j ≤ 115001*L := by
  cases j with
  | none => simp only [shared]; omega
  | some i => have := h.coverFive (i := i) x; simp only [shared]; omega

theorem Frame.windowFour (h : Frame n L) (x : Box L) (j : Option I) :
    narrow (cFour (center j)) (mFour n j x) four L := by
  have hx : shared n x j ≤ center j * (100*L) + 4*L ∧
      center j * (100*L) ≤ shared n x j + 4*L := by
    cases j with
    | none => simp only [center,shared]; omega
    | some i => exact h.windowFive x i
  have hc : center j ≤ 2391 := by have := center_range j; omega
  have hl := h.lo
  have hu := h.hi
  intro i hi
  rcases four_mem.mp hi with rfl|rfl|rfl|rfl
  · simp [mFour,cFour,tallyFour,Nat.sub_mul]
    omega
  · simp [mFour,cFour]; omega
  · simp [mFour,cFour]; omega
  · simp [mFour,cFour]; omega

theorem Frame.big (h : Frame n L) (x : Box L) (j : Option I)
    (hi : i ∈ four) (h₁ : i ≠ 1 ∨ j = none) :
    2*n < 9 * mFour n j x i ∧ 3 * mFour n j x i < n := by
  have hl := h.lo
  have hu := h.hi
  have := h.pos
  have hx := h.sharedRange x j
  rcases four_mem.mp hi with rfl|rfl|rfl|rfl
  · simp [mFour,tallyFour]; omega
  · rw [h₁.resolve_left (by simp)]
    simp [mFour,shared]; omega
  · simp [mFour]; omega
  · simp [mFour]; omega

theorem Frame.labelFour (h : Frame n L) (x : Box L) (j : Option I) :
    Labels n four (mFour n j x) := by
  refine ⟨by decide,?_,fun i hi => ?_,(h.windowFour x j).separates h.pos
    (digitsFour (center_range j))⟩
  · have ht := h.sharedRange x j
    have := h.lo
    rw [degreeOf,sum_four]
    simp [mFour,tallyFour]
    omega
  by_cases he : i = 1
  · subst i
    have hl := h.lo
    have hu := h.hi
    have := h.pos
    have := h.sharedRange x j
    simp [mFour]; omega
  have := h.big x j hi (.inl he)
  omega

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Exact cancellation before averaging. The four-label measures share a
single label with the five-label measure, or have all four labels large.
-/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter
open FlatThree

def blend (A : Option I → ℝ) (v : ℝ) := -15 * A none + 4 * (∑ i ∈ five, A (some i)) - 4*v

def sample {L : ℕ} (n : ℕ) (x : Box L) (q : ℕ → R) (F : R) :=
  blend (fun j => charge four (mFour n j x) q F) (charge five (mFive n x) q F)

variable {n L : ℕ} {q : ℕ → R} {d : R}

theorem blend_const (v : ℝ) : blend (fun _ => v) v = v := by
  simp only [blend,sum_const,nsmul_eq_mul,five_card,Nat.cast_ofNat]
  ring

theorem blend_cancel (f : I → ℝ) :
    blend (fun j => match j with
      | none => 0
      | some i => -f i) (-(∑ i ∈ five, f i)) = 0 := by
  simp only [blend,sum_neg_distrib]
  ring

theorem blend_sum {α : Type} (s : Finset α) (w : α → ℝ)
    (A : α → Option I → ℝ) (v : α → ℝ) :
    ∑ F ∈ s, w F * blend (A F) (v F) =
      blend (fun j => ∑ F ∈ s, w F * A F j) (∑ F ∈ s, w F * v F) := by
  simp only [blend,mul_sub,mul_add,mul_left_comm (w _) (-15:ℝ),mul_left_comm (w _) (4:ℝ),
    sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := s) (t := five)]

theorem Frame.samplePrime (h : Frame n L) (x : Box L) (b : Table n q) (hp : d ∈ primes n) :
    sample n x q d = if q n = d then 1 else 0 := by
  have he (j : Option I) := (h.labelFour x j).chargePrime b hp
  simp only [sample,he,(h.labelFive x).chargePrime b hp,blend_const]

theorem Frame.samplePlain (h : Frame n L) (x : Box L) (b : Table n q) (hd : d.Monic)
    (hl : 3 * d.natDegree ≤ 2*n) :
    ∑ F ∈ multiples n d, sample n x q F = 0 := by
  have he (j : Option I) := (h.labelFour x j).chargePlain b hd hl
  have hw := blend_sum (multiples n d) (fun _ => 1) (fun F j => charge four (mFour n j x) q F)
    (charge five (mFive n x) q)
  simp only [one_mul,he,(h.labelFive x).chargePlain b hd hl,blend_const] at hw
  exact hw

theorem Frame.noSpot (h : Frame n L) (x : Box L) (b : Table n q)
    (hl : 9*d.natDegree ≤ 2*n) (j : Option I) (i : I) (hi : i ∈ four)
    (h₁ : i ≠ 1 ∨ j = none) :
    spot q d (mFour n j x i) = 0 := by
  have hu := (h.labelFour x j).deg b (singleton_subset_iff.mpr hi) (singleton_nonempty _)
  rw [stone,dSingle] at hu
  have := h.big x j hi h₁
  refine ite_eq_right fun he => ?_
  rw [he] at hu
  omega

theorem Frame.fourShort (h : Frame n L) (x : Box L) (b : Table n q) (hd : d.Monic)
    (hl : 9*d.natDegree ≤ 2*n) (hn : d ≠ 1) (j : Option I) :
    ∑ F ∈ multiples n d, mu F * charge four (mFour n j x) q F =
      match j with
      | none => 0
      | some i => -spot q d (mFive n x i) := by
  rw [(h.labelFour x j).chargeShort b hd hl hn]
  cases j with
  | none =>
    rw [sum_eq_zero fun i hi => h.noSpot x b hl none i hi (.inr rfl),neg_zero]
  | some i =>
    rw [sum_eq_single_of_mem 1 (by decide : (1:I) ∈ four)
      (fun l hl' hne => h.noSpot x b hl (some i) l hl' (.inl hne))]
    rfl

theorem Frame.sampleSigned (h : Frame n L) (x : Box L) (b : Table n q) (hd : d.Monic)
    (hl : 9*d.natDegree ≤ 2*n) :
    ∑ F ∈ multiples n d, mu F * sample n x q F = 0 := by
  unfold sample
  rw [blend_sum]
  by_cases hn : d = 1
  · subst d
    have he (j : Option I) := (h.labelFour x j).chargeUnit b
    simp only [he,(h.labelFive x).chargeUnit b,four_card,five_card,blend,sum_const,
      nsmul_eq_mul,Nat.cast_ofNat]
    norm_num
  simp only [h.fourShort x b hd hl hn,(h.labelFive x).chargeShort b hd hl hn]
  exact blend_cancel (fun i => spot q d (mFive n x i))

end GenThree.Counter
end
end
