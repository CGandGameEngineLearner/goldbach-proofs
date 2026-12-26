import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
-- SPDX-License-Identifier: Apache-2.0

/- Ydigit -/
section
namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section

def stem (b : Bool) : Fin 12 → ℤ :=
  if b then ![-524,244,-116,244,-620,748,-620,268,-116,268,-524,748]
  else ![-620,748,-620,268,-116,268,-524,748,-524,244,-116,244]

def root (b : Bool) : Fin 12 → ℤ :=
  if b then ![-138,106,-10,234,-386,362,-258,10,-106,162,-362,386]
  else ![-386,362,-258,10,-106,162,-362,386,-138,106,-10,234]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedSums :
(((∀ b i, stem b (i+1) = root b (i+1) - root b i) ∧
(∀ b i, -620 ≤ stem b i ∧ stem b i ≤ 748)) ∧
((∀ b, (∑ i, (root b i)^2) = 749360) ∧
((∀ b, (∑ i, (stem b i)^2) = 2726592) ∧
(∀ b, (∑ i, stem b i) = 0)))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩

theorem step : ∀ b i, stem b (i+1) = root b (i+1) - root b i := verifiedSums.1.1
theorem height : ∀ b i, -620 ≤ stem b i ∧ stem b i ≤ 748 := verifiedSums.1.2
theorem square_root : ∀ b, (∑ i, (root b i)^2) = 749360 := verifiedSums.2.1
theorem square_stem : ∀ b, (∑ i, (stem b i)^2) = 2726592 := verifiedSums.2.2.1
theorem stem_zero : ∀ b, (∑ i, stem b i) = 0 := verifiedSums.2.2.2

def core (b : Bool) (i : Fin 12) := (stem b i : ℝ)/2765
def anti (b : Bool) (i : Fin 12) := (root b i : ℝ)/2765

lemma split (b : Bool) (i : Fin 12) :
    core b (i+1) = anti b (i+1) - anti b i := by
  simp only [core,anti,step,Int.cast_sub,sub_div]

lemma ranged (b : Bool) (i : Fin 12) : core b i ∈ Set.Icc (-0.225:ℝ) 0.271 := by
  have hh : (-620:ℝ) ≤ stem b i ∧ (stem b i:ℝ) ≤ 748 := by exact_mod_cast height b i
  unfold core
  constructor <;> linarith only [hh.1,hh.2]

def flag (b : Bool) (i j k l : Fin 12) : ℕ :=
  let z := lift i+lift j+(105*79-lift k-lift l)
  if z % 3=0 ∧ (start b + z) % 5 ≠ 0 ∧ (start b + z) % 7 ≠ 0 then 1 else 0

def plus (b : Bool) (i : Fin 12) := ∑ j, ∑ k, ∑ l, flag b i j k l
def minus (b : Bool) (k : Fin 12) := ∑ i, ∑ j, ∑ l, flag b i j k l
def east (b : Bool) : Fin 12 → ℕ :=
  if b then ![504,462,408,480,462,504,408,440,504,504,374,480]
  else ![408,480,462,504,408,440,504,504,374,480,504,462]
def west (b : Bool) : Fin 12 → ℕ :=
  if b then ![374,480,504,462,408,480,462,504,408,440,504,504]
  else ![462,504,408,440,504,504,374,480,504,462,408,480]

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedTotals :
(((∀ b i, plus b i = east b i) ∧
(∀ b i, minus b i = west b i)) ∧
((∀ b, ∑ i, east b i = 5530) ∧
(∀ b i, 12*((east b i:ℤ)+west b i)-4*2765 = stem b i))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
(by decide +kernel)⟩⟩

theorem plus_exact : ∀ b i, plus b i = east b i := verifiedTotals.1.1
theorem minus_exact : ∀ b i, minus b i = west b i := verifiedTotals.1.2
theorem plus_total : ∀ b, ∑ i, east b i = 5530 := verifiedTotals.2.1
theorem balance : ∀ b i, 12*((east b i:ℤ)+west b i)-4*2765 = stem b i := verifiedTotals.2.2

end
end Linnik2.Mint.Violet
end

/- Yclock -/
section
namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section

def yes (z d : R105) : ℕ :=
  if d.val % 3=0 ∧ (z+d).val % 5 ≠ 0 ∧ (z+d).val % 7 ≠ 0 then 1 else 0

def four (z : R105) (i j k l : Fin 12) :=
  yes z (expn i+expn j-expn k-expn l)

lemma view (z d : ℕ) :
    yes z d = if d % 3=0 ∧ (z+d) % 5 ≠ 0 ∧ (z+d) % 7 ≠ 0 then 1 else 0 := by
  unfold yes R105
  rw [←Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 105)]

lemma lifted (b : Bool) (i j k l : Fin 12) :
    four (start b) i j k l = flag b i j k l := by
  have h : ∀ u : Fin 12, lift u ≤ 4096 := by decide +kernel
  have ha := h k
  have hb := h l
  unfold flag four
  dsimp only
  rw [←view,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,show ((105:ℕ):R105) = 0 by decide]
  unfold expn
  ring_nf

lemma recovered (b : Bool) (i : Fin 12) :
    24*((∑ j, ∑ k, ∑ l, (four (start b) i j k l : ℝ))+
        (∑ j, ∑ k, ∑ l, (four (start b) j k i l : ℝ)))/5530 - 4 = core b i := by
  simp only [lifted,←Nat.cast_sum]
  change 24*((plus b i:ℝ)+minus b i)/5530-4 = core b i
  rw [plus_exact,minus_exact,core,←balance]
  push_cast
  ring

lemma see (j : Fin 12) (z d : R105) :
    yes (mul j*z) (mul j*d) = yes z d := by
  have h : ∀ j z, (mul j*z).val % 3 = z.val % 3 ∧
      ((mul j*z).val % 5 ≠ 0 ↔ z.val % 5 ≠ 0) ∧
      ((mul j*z).val % 7 ≠ 0 ↔ z.val % 7 ≠ 0) := by decide +kernel
  unfold yes
  simp only [←mul_add,(h j d).1,(h j (z+d)).2.1,(h j (z+d)).2.2]

lemma turn (z : R105) (r i j k l : Fin 12) :
    four (mul r*z) (i+r) (j+r) (k+r) (l+r) =
    if flip r then four z k l i j else four z i j k l := by
  simp only [four,tune]
  split
  · exact Eq.trans (congrArg (yes (mul r*z)) (show
        -(mul r * expn i) + -(mul r * expn j) - -(mul r * expn k) - -(mul r * expn l)
          = mul r * (expn k+expn l-expn i-expn j) by ring)) (see ..)
  · exact Eq.trans (congrArg (yes (mul r*z)) (show
        mul r * expn i + mul r * expn j - mul r * expn k - mul r * expn l
          = mul r * (expn i+expn j-expn k-expn l) by ring)) (see ..)

def counts (z : R105) (i : Fin 12) :=
  ∑ j, ∑ k, ∑ l, ((four z i j k l:ℝ)+four z k l i j)
def score (z : R105) (i : Fin 12) := 24*counts z i/5530-4

lemma cycle (F : Fin 12 → Fin 12 → Fin 12 → ℝ) :
    (∑ j, ∑ k, ∑ l, F k l j) = ∑ j, ∑ k, ∑ l, F j k l := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma counts_eq (z : R105) (i : Fin 12) :
    counts z i = (∑ j, ∑ k, ∑ l, (four z i j k l:ℝ))+
        (∑ j, ∑ k, ∑ l, (four z j k i l:ℝ)) := by
  simp only [counts,sum_add_distrib]
  rw [cycle (fun j k l => (four z j k i l:ℝ))]

lemma counts_orbit (z : R105) (r i : Fin 12) :
    counts (mul r*z) (i+r) = counts z i := by
  symm
  unfold counts
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun j => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k => ?_
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun l => ?_
  simp only [Equiv.coe_addRight,turn]
  split <;> ring

lemma score_orbit (b : Bool) (r i : Fin 12) :
    score (mul r*start b) (i+r) = core b i := by
  rw [score,counts_orbit,counts_eq,recovered]

theorem score_exists {z : R105} (h3 : z.val % 3=1) (h5 : z.val % 5 ≠ 0) (h7 : z.val % 7 ≠ 0) :
    ∃ b r, ∀ i, score z i = core b (i-r) := by
  obtain ⟨b,r,h⟩ := orbits z h3 h5 h7
  refine ⟨b,r,fun i => ?_⟩
  rw [h,←score_orbit b r (i-r),sub_add_cancel]

end
end Linnik2.Mint.Violet
end
