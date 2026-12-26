import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U80
-- SPDX-License-Identifier: Apache-2.0
/-
Source: Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual,
contributed by @quietsmile, commit c2bccb448e7789569ae89675e0cd08da77cf2cee.
VioletArithmetic, VioletClock, VioletPlanes, VioletMoment0, VioletMoment1, VioletMoment2.
Regrouped proof sections and shared their local declarations. The ledger
is imported through the compatible short-variance modules.
-/

namespace Linnik2.Blue.Violet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

section
/- Ystart BluePairs -/
def fromThree (i j : ℕ) : Prop := change i j % 3 = 0
def panel (l : ℕ) :=
  (shifts l ×ˢ shifts l).filter (fun p => p.1 ≠ p.2 ∧ fromThree p.1 p.2)

end
section
/- BlueCount -/
def off (f : ℕ → ℝ) (i j : ℕ) := if fromThree i j then f (change i j) else 0
def score (l : ℕ) (f : ℕ → ℝ) := 𝔼 p : Slot l, 𝔼 u : Slot l, off f (amount p) (amount u)
def sides (l : ℕ) (f : ℕ → ℝ) := ∑ p ∈ panel l, f (change p.1 p.2)

lemma sides_eq (l : ℕ) (f : ℕ → ℝ) :
    sides l f + ((shifts l).card:ℝ) * f 0 = ∑ i ∈ shifts l, ∑ j ∈ shifts l, off f i j := by
  have he (i j : ℕ) : off f i j =
      (if i ≠ j ∧ fromThree i j then f (change i j) else 0) +
      (if i = j then f 0 else 0) := by
    by_cases hij : i = j
    · simp [off,hij,fromThree,change]
    simp [off,hij]
  unfold sides panel
  rw [sum_filter,sum_product]
  simp_rw [he,sum_add_distrib]
  simp [Finset.inter_self]

lemma score_expand (l : ℕ) (f : ℕ → ℝ) :
    (l:ℝ)^4 * score l f =
      ∑ p : Slot l, ∑ u : Slot l, off f (amount p) (amount u) := by
  have he : (l:ℝ)^4 = (Fintype.card (Slot l):ℝ)*(Fintype.card (Slot l):ℝ) := by
    simp [Slot]
    ring
  rw [he,score,mul_assoc,Fintype.card_mul_expect,mul_sum]
  simp_rw [Fintype.card_mul_expect]

end
section
/- BlueDelay -/
lemma off_swap (F : ℕ → ℝ) (i j : ℕ) : off F i j = off F j i := by
  have h : change i j = change j i := add_comm ..
  by_cases e : fromThree i j
  · have e' : fromThree j i := by unfold fromThree at *; rwa [← h]
    simp [off,e,e',h]
  · have e' : ¬ fromThree j i := by unfold fromThree at *; rwa [← h]
    simp [off,e,e']

def fringe (l : ℕ) (F : ℕ → ℝ) (j : ℕ) := ∑ i : Fin l, off F j (amount (i,i))

lemma score_formula (l : ℕ) (F : ℕ → ℝ) :
    (l:ℝ)^4 * score l F =
      4*(sides l F + ((shifts l).card:ℝ)*F 0) + 2*∑ i ∈ shifts l, fringe l F i + ∑ u : Slot l, fringe l F (amount u) := by
  rw [score_expand,upper_pair (l:=l) (fun i => ∑ u : Slot l, off F i (amount u))]
  have h₁ (i : ℕ) : ∑ u : Slot l, off F i (amount u) =
      2*∑ j ∈ shifts l, off F i j + fringe l F i := upper_pair (l:=l) (off F i)
  have h₂ : (∑ i : Fin l, ∑ u : Slot l, off F (amount (i,i)) (amount u)) =
      ∑ u : Slot l, fringe l F (amount u) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => off_swap ..
  rw [h₂,sides_eq]
  simp_rw [h₁,sum_add_distrib,←mul_sum]
  ring

lemma sides_le {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) :
    4*sides l F ≤ (l:ℝ)^4 * score l F := by
  have h (i : ℕ) : 0 ≤ fringe l F i := by
    refine sum_nonneg fun j _ => ?_
    unfold off
    split
    · exact hf _
    exact le_rfl
  rw [score_formula]
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg (shifts l).card) (hf 0))) (by norm_num : (0:ℝ) ≤ 4)) ?_
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun i _ => h i))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => h _))

lemma sides_ge {F : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) (hu : ∀ n, F n ≤ A) (hA : 0 ≤ A) :
    (l:ℝ)^4 * score l F ≤ 4*sides l F + 6*(l:ℝ)^3*A := by
  have h (i : ℕ) : 0 ≤ fringe l F i := by
    refine sum_nonneg fun j _ => ?_
    unfold off
    split
    · exact hf _
    exact le_rfl
  have he : 2*∑ i ∈ shifts l, fringe l F i ≤ ∑ u : Slot l, fringe l F (amount u) := by
    rw [upper_pair]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => h _)
  have hU : (∑ u : Slot l, fringe l F (amount u)) ≤ (l:ℝ)^3*A := by
    refine le_trans (b:=∑ _ : Slot l, ∑ _ : Fin l, A) ?_ ?_
    · refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
      unfold off
      split
      · exact hu _
      exact hA
    simp [Slot]
    exact le_of_eq (by ring)
  rw [score_formula]
  have hcard : (shifts l).card ≤ l^3 := by
    rw [shifts_eq]
    refine card_image_le.trans (le_trans (b:=Fintype.card (Slot l)) (card_le_univ _) ?_)
    simp only [Slot,Fintype.card_prod,Fintype.card_fin,←sq]
    rcases Nat.eq_zero_or_pos l with h|h
    · simp [h]
    exact Nat.pow_le_pow_right h (by decide)
  have hc : ((shifts l).card:ℝ) ≤ (l:ℝ)^3 := by exact_mod_cast hcard
  linarith only [he,hU,mul_le_mul hc (hu 0) (hf 0) (by positivity)]

end
section
/- BlueRows -/
lemma sides_even {p : ℕ × ℕ} (hp : p ∈ panel l) :
    Even (change p.1 p.2) ∧ 0 < change p.1 p.2 := by
  obtain ⟨hp',hne,_⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp'
  rw [shifts_eq] at h₁ h₂
  obtain ⟨u,_,hu⟩ := mem_image.mp h₁
  obtain ⟨v,_,hv⟩ := mem_image.mp h₂
  obtain ⟨x,hx⟩ := even_amount u
  obtain ⟨y,hy⟩ := even_amount v
  rw [Nat.even_iff,change]
  omega

lemma off_iff : fromThree i j ↔ i % 3 = j % 3 := by unfold fromThree change;omega

theorem strip_apart (p q : Slot (l/2)) :
    fromThree (amount (strip 0 (by decide) p)) (amount (strip 0 (by decide) q)) := by
  have h₁ := (strip_congr p.1.val).1
  have h₂ := (strip_congr p.2.val).1
  have h₃ := (strip_congr q.1.val).1
  have h₄ := (strip_congr q.2.val).1
  rw [off_iff]
  simp only [amount,strip,add_zero]
  omega

end
section
/- BlueBaseline -/
lemma floor_mass (hl : 4 ≤ l) :
    (1:ℝ)/40 ≤ score l (fun _ => 1) := by
  have h (i j : ℕ) : 0 ≤ off (fun _ => 1) i j := by unfold off;split <;> norm_num
  have hb : 2*(l:ℝ) ≤ 5*(↑(l/2):ℝ) := by exact_mod_cast (by omega : 2*l ≤ 5*(l/2))
  apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)^4 by have : 0 < l := (by omega); positivity)
  rw [score_expand]
  calc
    _ ≤ (↑(l/2):ℝ)^4 := by
      have := pow_le_pow_left₀ (by positivity) hb 4
      linarith only [this,show 0 ≤ (↑(l/2):ℝ)^4 by positivity]
    _ = ∑ _ : Slot (l/2), ∑ _ : Slot (l/2), (1:ℝ) := by simp [Slot]; ring
    _ ≤ ∑ p : Slot (l/2), ∑ u : Slot l,
        off (fun _ => 1) (amount (strip (l:=l) 0 (by decide) p)) (amount u) := by
      refine sum_le_sum fun p _ => ?_
      refine le_trans ?_ (strip_le (l:=l) (r:=0) (by decide) (U:=fun u =>
        off (fun _ => 1) (amount (strip 0 (by decide) p)) (amount u)) (fun u => h _ _))
      exact sum_le_sum fun u _ => by rw [off,ite_eq_left (strip_apart p u)]
    _ ≤ _ := strip_le (l:=l) (r:=0) (by decide) (U:=fun p => ∑ u : Slot l,
        off (fun _ => 1) (amount p) (amount u)) (fun _ => sum_nonneg fun _ _ => h ..)

lemma score_compare {F G : ℕ → ℝ} (hh : ∀ h, F h ≤ G h) :
    score l F ≤ score l G := by
  refine expect_le_expect fun p _ => expect_le_expect fun u _ => ?_
  by_cases e : fromThree (amount p) (amount u)
  · rw [off,ite_eq_left e,off,ite_eq_left e]
    exact hh _
  simp [off,e]

end
section
/- BlueBound -/
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]

lemma score_affine (l : ℕ) (F : ℕ → ℝ) :
    score l (fun i => A*F i+C) = A * score l F + C * score l (fun _ => 1) := by
  simp only [score,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  unfold off
  split <;> ring

lemma score_one (hl : 0 < l) : score l (fun _ => 1) ≤ 1 := by
  let : NeZero l := ⟨hl.ne'⟩
  unfold score
  refine expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => ?_
  unfold off
  split <;> norm_num

theorem actual_bound (hx : N < X) (hl : 0 < l) :
    4*sides l (actual N) ≤ (l:ℝ)^4 * ((X:ℝ) * score l (corr (P X)) + debt X) := by
  refine (sides_le (actual_nonneg N)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (score_compare (F:=actual N) (G:=fun h => (X:ℝ) * corr (P X) h + debt X)
    (fun h => corr_bound h hx)).trans ?_
  rw [score_affine]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by unfold debt;positivity) (score_one hl))

end
section
/- BlueFloor -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

lemma S_mass (hl : 324 ≤ l) : (l:ℝ)^4 * (C2/81) ≤ 4 * sides l S := by
  let F := fun _ : ℕ => (1:ℝ)
  have h₀ := floor_mass (l:=l) (by omega)
  have h₁ := sides_ge (l:=l) (F:=F) (A:=1) (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one
  have h₂ : (l:ℝ)^4 * (1/162) ≤ 4*sides l F := by
    have hb := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (l:ℝ)^4 by positivity)
    have hc : (324:ℝ) ≤ l := by exact_mod_cast hl
    unfold F at *
    linarith only [hb,h₁,show 0 ≤ (l:ℝ)^3 by positivity,mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (l:ℝ)^3)]
  have h₃ : 2 * C2 * sides l F ≤ sides l S := by
    rw [sides,sides,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [show F (change p.1 p.2) = 1 from rfl,mul_one]
    exact S_low _
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ C2_pos.le]

lemma rate_mass (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l : ℕ, (l:ℝ)^4 * score l (rates q) ≤
      exp (4/(q:ℝ)) * (4*sides l S) + 6*(l:ℝ)^3*A := by
  obtain ⟨A,hA,h₀,h₁⟩ := rates_bound q
  refine ⟨A,hA,fun l => (sides_ge h₀ h₁ hA).trans (add_le_add ?_ le_rfl)⟩
  rw [mul_left_comm _ 4]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sides,sides,mul_sum]
  exact sum_le_sum fun p hp => rates_high hq (sides_even hp).1 (sides_even hp).2

end
section
/- Ycyclic BlueExtend -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)

def block (F : ℕ → ℝ) (p : Window l) := off F (amount p.1) (amount p.2)
lemma block_sum (l : ℕ) (F : ℕ → ℝ) :
    (l:ℝ)^4*score l F = ∑ p : Window l, block F p := by
  rw [score_expand]
  exact (Fintype.sum_prod_type (fun p : Window l => block F p)).symm

lemma score_mono (e : l ≤ m) {F : ℕ → ℝ} (hf : ∀ h, 0 ≤ F h) :
    (l:ℝ)^4*score l F ≤ (m:ℝ)^4*score m F := by
  rw [block_sum,block_sum]
  refine block_mono e ?_ (fun _ => rfl)
  intro p
  unfold block off
  split
  · exact hf _
  exact le_rfl

lemma score_diff (e : l ≤ m) {F : ℕ → ℝ} (hA : 0 ≤ A) (hf : ∀ h, F h ≤ A) :
    (m:ℝ)^4*score m F ≤ (l:ℝ)^4*score l F + ((m:ℝ)^4-(l:ℝ)^4)*A := by
  have hu (p : Window m) : 0 ≤ A-block F p := by
    unfold block off
    split
    · exact sub_nonneg.mpr (hf _)
    exact sub_nonneg.mpr hA
  have h := block_mono e (U:=fun p => A-block F p) hu (fun _ => rfl)
  have hc (t : ℕ) : (∑ _ : Window t, A) = (t:ℝ)^4*A := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Window,Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [sum_sub_distrib,sum_sub_distrib,hc,hc] at h
  rw [block_sum,block_sum]
  linarith only [h]

end
section
/- BlueScale -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]

def minor (l : ℕ) := 4 * sides l S
lemma floor_total (hl : 324 ≤ l) (hm : m ≤ l+1) :
    (m:ℝ)^4 * baseline ≤ minor l := by
  have h : (m:ℝ) ≤ 2*l := by exact_mod_cast (show m ≤ 2*l by omega)
  refine le_trans ?_ (S_mass hl)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg m) h 4
  unfold baseline
  linarith only [mul_le_mul_of_nonneg_right hu C2_pos.le]

theorem rate_edge (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l m : ℕ, l ≤ m → m ≤ l+1 →
    (m:ℝ)^4*score m (rates q) ≤ exp (4/(q:ℝ)) * minor l + 6*(m:ℝ)^3*A := by
  obtain ⟨A,hA,_,hf⟩ := rates_bound q
  obtain ⟨B,hB,hg⟩ := rate_mass hq
  refine ⟨A+B,add_nonneg hA hB,fun l m he hu => ?_⟩
  have h₁ : (l:ℝ) ≤ m := by exact_mod_cast he
  have h₂ : (m:ℝ) ≤ l+1 := by exact_mod_cast hu
  refine (score_diff he hA hf).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (fourth_error _ _ (Nat.cast_nonneg _) h₁ h₂) hA
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 3) hB
  unfold minor
  linarith only [h₃,h₄,hg l,mul_nonneg (by positivity : 0 ≤ (m:ℝ)^3) hA,
    mul_nonneg (by positivity : 0 ≤ (m:ℝ)^3) hB]

end
section
/- BlueRadius -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}

lemma debt_transfer (hx : N < X) (hl : 0 < l) (hle : l ≤ m)
    (hd : debt X ≤ ε*X)
    (h : score m (corr (P X)) ≤ C*score m (rates q) + ε) :
    4*sides l (actual N) ≤ (X:ℝ)*(C*((m:ℝ)^4*score m (rates q)) + 2*(m:ℝ)^4*ε) := by
  have h₀ := score_mono hle (corr_positive (X:=X))
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)^4)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg l)
    (Nat.cast_le (α:=ℝ) |>.mpr hle) 4) hd
    (show 0 ≤ debt X by unfold debt; positivity) (by positivity)
  refine (actual_bound hx hl).trans ?_
  linarith only [h₂,mul_le_mul_of_nonneg_left (h₀.trans h₁) (Nat.cast_nonneg X (α:=ℝ))]

lemma rate_transfer (hl : 324 ≤ l) (hm : m ≤ l+1)
    (hc : 0 ≤ C) (ht : 0 < t) (he : ε = t*baseline/3) (hq : exp (4/(q:ℝ)) ≤ 1+t)
    (hA : 6*C*A ≤ (m:ℝ)*ε)
    (hr : (m:ℝ)^4*score m (rates q) ≤ exp (4/(q:ℝ)) * minor l + 6*(m:ℝ)^3*A) :
    C*((m:ℝ)^4*score m (rates q)) + 2*(m:ℝ)^4*ε ≤ (C*(1+t)+t)*minor l := by
  have hs := floor_total hl hm
  have h₀ := floor_scale
  have hm' : 0 ≤ minor l := le_trans (by positivity) hs
  have h₁ := mul_le_mul_of_nonneg_left
    (hr.trans (add_le_add (mul_le_mul_of_nonneg_right hq hm') le_rfl)) hc
  have h₂ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (m:ℝ)^3)
  rw [he] at h₂ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs ht.le]

def verified (N : ℕ) :=
  sides (span 1 N) (actual N) ≤ (15/8 : ℝ)*N*sides (span 1 N) S

omit [NeZero X] in
lemma radius_transfer (hxt : (X:ℝ) ≤ (1+t)*N)
    (hl : 324 ≤ span 1 N) (ht : 0 < t)
    (hc : 0 ≤ C) (hu : (1+t)*(C*(1+t)+t) ≤ 15/8)
    (h : 4*sides (span 1 N) (actual N) ≤ (X:ℝ)*((C*(1+t)+t)*minor (span 1 N))) :
    verified N := by
  have hs := floor_total (m:=span 1 N) hl (Nat.le_succ _)
  have h₀ := floor_scale
  have hm' : 0 ≤ minor (span 1 N) := le_trans (by positivity) hs
  have h₁ := h.trans (mul_le_mul_of_nonneg_right hxt (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg N (α:=ℝ)) hm')
  unfold minor at h₁ h₂
  unfold verified
  linarith only [h₁,h₂]

end
section
/- BlueSite -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

def Cyclic (C : ℝ) := ∀ 𝒰 : Ultrafilter Half.Site, (𝒰 : Filter Half.Site) ≤ advances →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒰,
    score (span 1 (scale x)) (corr (P (scale x))) ≤
      C * score (span 1 (scale x)) (rates q) + ε

lemma margin_uniform (hc : 0 ≤ C) (hC : Cyclic C) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : (1+t)*(C*(1+t)+t) ≤ 15/8) :
    ∀ᶠ x in advances, ∀ N : ℕ, N < scale x → (scale x:ℝ) ≤ (1+t)*N → verified N := by
  let ε := t*baseline/3
  have h₀ := floor_scale
  have he : 0 < ε := by unfold ε; positivity
  refine by_ultra fun 𝒰 h => ?_
  obtain ⟨q,hq,hs,ha⟩ :=
    ((eventually_ge_atTop 2).and ((exp_small ht).and (hC 𝒰 h ε he))).exists
  obtain ⟨A,_,hA⟩ := rate_edge hq
  have hX := grows.mono_left h
  have hm := (span_grows zero_lt_one).comp hX
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm
  filter_upwards [ha,hX.eventually (debt_small he),hm.eventually_ge_atTop 325,
    hl.eventually_ge_atTop (6*C*A/ε)] with x hx hd hl' hA'
  intro N hn hu'
  have hu'' : scale x ≤ N*2 := by
    have ht₂ : 1+t ≤ 2 := by linarith
    have h₁ := hu'.trans (mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg N))
    rw [mul_comm] at h₁
    exact_mod_cast h₁
  obtain ⟨h₁,h₂⟩ := span_close hn hu''
  change 325 ≤ span 1 (scale x) at hl'
  have h₃ : 324 ≤ span 1 N := by omega
  refine radius_transfer hu' h₃ ht hc hu ((debt_transfer hn (by omega) h₁ hd hx).trans ?_)
  exact mul_le_mul_of_nonneg_left (rate_transfer h₃ h₂ hc ht rfl hs
    ((div_le_iff₀ he).mp hA') (hA _ _ h₁ h₂)) (Nat.cast_nonneg _)

end
section
/- BlueUnfold -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

theorem cyclic_result (hc : 0 ≤ C) (hc' : C < 15/8) (hC : Cyclic C) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤ (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) S := by
  obtain ⟨t,ht,ht',hu⟩ := outer_margin hc'
  have h := margin_uniform hc hC ht ht' hu
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
    ∀ _ : NeZero T, ∀ _ : n.factorial ∣ T, ∀ N : ℕ, N < wheel n.factorial*T →
      ((wheel n.factorial*T:ℕ):ℝ) ≤ (1+t)*N → verified N at h
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨H,hH⟩ := eventually_atTop.1 hn
  have hg := choose_next (wheel_pos (Nat.factorial_pos n)) (Nat.factorial_pos n) ht H
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 4).and hg)
  refine ⟨N₀,(hN N₀ le_rfl).1,fun N h _ => ?_⟩
  obtain ⟨T,hT,hT',hd,h₁,h₂⟩ := (hN N h).2
  have he := hH T hT ⟨hT'.ne'⟩ hd N h₁ h₂
  rwa [verified,span_exact,Nat.div_one] at he

end
section
/- Ymodel BlueFull -/
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}

lemma missing (e : l ≤ m) (hf : ∀ x, 0 ≤ f x) :
    (m:ℝ)^4*score m (corr f) - (l:ℝ)^4*score l (corr f) ≤
    (m:ℝ)^4*Model.size (twice m f) - (l:ℝ)^4*Model.size (twice l f) := by
  have hu (p : Window m) : 0 ≤ totalBlock f p-block (corr f) p := by
    unfold totalBlock block off
    split
    · rw [sub_self]
    rw [sub_zero]
    exact expect_nonneg fun _ _ => mul_nonneg (hf _) (hf _)
  have h := block_mono e (U:=fun p => totalBlock f p - block (corr f) p) hu (fun _ => rfl)
  rw [sum_sub_distrib,sum_sub_distrib] at h
  rw [block_sum,block_sum,total_sum,total_sum]
  linarith only [h]

end
section
/- BlueDrop -/
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}

lemma trim_score (hl : l ≤ m) (hm : m ≤ l+1) (hf : ∀ x, 0 ≤ f x) :
    (m:ℝ)^4*score m (corr f) - (l:ℝ)^4*score l (corr f) ≤
      4*m^3*Model.size (slide m f) := by
  rcases hl.eq_or_lt with rfl|h
  · rw [sub_self]
    exact mul_nonneg (by positivity) (size_nn _)
  have he : m = l+1 := by omega
  let : NeZero m := ⟨by omega⟩
  have hu : (𝔼 x, (slide m f (x-((2^m:ℕ):ZMod X)))^2) = Model.size (slide m f) := by
    simp only [sub_eq_add_neg]
    exact mean_shift _ (fun x => (slide m f x)^2)
  have hb := expect_le_expect (s:=univ) fun x _ => square_drop he hf x
  rw [expect_sub_distrib,←mul_expect,←mul_expect,←mul_expect,expect_add_distrib,hu] at hb
  have hs : Model.size (twice m f) ≤ Model.size (slide m f) := shift_short _ _
  refine (missing hl hf).trans ?_
  unfold Model.size at hb hs ⊢
  linarith only [hb,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m:ℝ)^3)]

end
section
/- BlueLimit -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}
open Cubes.Full.Half (wheelRaw prime_marginal)

lemma trim_transfer (hc : 0 ≤ C) (he : 0 < ε) (hm : 0 < span 1 X)
    (hd : 8*Model.size (slide (span 1 X) (P X)) ≤ (span 1 X:ℝ)*ε)
    (h : score (evenCount X) (corr (P X)) ≤ C*score (evenCount X) (rates q) + ε/2) :
    score (span 1 X) (corr (P X)) ≤ C*score (span 1 X) (rates q) + ε := by
  have hl : evenCount X ≤ span 1 X ∧ span 1 X ≤ evenCount X + 1 := by
    simp only [evenCount,span_exact,Nat.div_one]
    omega
  obtain ⟨_,_,h₀,_⟩ := rates_bound q
  have h₁ := trim_score hl.1 hl.2 (fun x : ZMod X => (P_range x).1)
  have h₂ := mul_le_mul_of_nonneg_left (score_mono hl.1 h₀) hc
  have h₃ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (span 1 X:ℝ)^3)
  have h₄ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (evenCount X:ℝ)^4)
  have h₅ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ) |>.mpr hl.1) 4) he.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (span 1 X:ℝ)^4)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
section
/- BlueEven -/
open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}
open Cubes.Full.Half (wheelRaw)

def Aligned (C : ℝ) := ∀ 𝒰 : Ultrafilter Half.Site, (𝒰 : Filter Half.Site) ≤ advances →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒰,
    score (evenCount (scale x)) (corr (P (scale x))) ≤
      C * score (evenCount (scale x)) (corr (wheelRaw q (scale x))) + ε

theorem Aligned.cyclic (h : Aligned C) (hc : 0 ≤ C) : Cyclic C := by
  obtain ⟨A,_,hA⟩ := slide_bound
  intro 𝒰 hu ε he
  have ht := (span_grows zero_lt_one).comp grows
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [h 𝒰 hu _ (half_pos he)] with q hq
  filter_upwards [hq,((late_wheel q).filter_mono hu),hA.filter_mono hu,
    (ht.eventually_ge_atTop 1).filter_mono hu,
    (hl.eventually_ge_atTop (8*A/ε)).filter_mono hu] with x hx hw h₀ hm hs
  rw [corr_wheel hw] at hx
  have hd := (div_le_iff₀ he).mp hs
  exact trim_transfer hc he hm
    ((mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 8)).trans hd) hx

end
section
/- BlueZip -/
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}
variable {p u : Slot d} {r s : Slot m}

lemma woven_score (m d : ℕ) (F : ℕ → ℝ) :
    score (m*d) F = 𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 r : Slot m, 𝔼 s : Slot m,
      off F (amount (weave m d (r,p))) (amount (weave m d (s,u))) := by
  rw [score,slot_split]
  refine expect_congr rfl fun p _ => ?_
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun r _ => slot_split _

lemma fromThree_iff (i j : ℕ) : fromThree i j ↔ i % 3 = j % 3 := by
  unfold fromThree change
  omega

lemma woven_from (hd : Even d) (p u : Slot d) (r s : Slot m) :
    fromThree (amount (weave m d (r,p))) (amount (weave m d (s,u))) ↔
      fromThree (amount p) (amount u) := by
  rw [fromThree_iff,fromThree_iff,woven_value hd,woven_value hd]

end
section
/- BlueLanes -/
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}
variable {p u : Slot d} {r s : Slot m}

def cost (Y : Slot d → ZMod X → ℝ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then pair (Y p) (Y u) else 0
def runCost (d : ℕ) (f : ZMod X → ℝ) := cost (echoTwo f (d:=d))

lemma cost_eq (Y : Slot d → ZMod X → ℝ) :
    cost Y = 𝔼 v : Window d, if fromThree (amount v.1) (amount v.2)
      then pair (Y v.1) (Y v.2) else 0 := by rw [avg_slots];rfl

theorem woven_cost (hd : Even d) (f : ZMod X → ℝ) :
    score (span d X * d) (corr f) = runCost d f := by
  rw [woven_score,runCost,cost]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  by_cases h : fromThree (amount p) (amount u)
  · simp only [off,woven_from hd,h,↓reduceIte]
    exact echo_pair f p u
  simp [off,woven_from hd,h]

end
section
/- BlueFixed -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

theorem transfer_actual (hL : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hs : d ≤ s) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |runCost d (Half.P x.modulus) - runCost d (fixedPrime L₁ j q x)| ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [eventually_all.mpr fun v => double_pair hL hv hd hs v he] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  filter_upwards [eventually_all.mpr hq] with x hx
  rw [runCost,runCost,cost_eq,cost_eq,←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun v _ => ?_)
  split
  · exact hx v
  rw [sub_self,abs_zero]
  exact he.le

end
section
/- BlueModel -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def ModelStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost 2 (fixedPrime L₁ j q x) ≤ C * runCost 2 (fixedWeight q x) + ε

theorem ModelStep.aligned (h : ModelStep C k) (hk : 16384 < k+1)
    (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) : Aligned C := by
  intro 𝒰 hu ε he
  let o : Run 2 (k+1) neutral 0.5 := ⟨𝒰,hu,one_dvd _,hk,by norm_num,by norm_num⟩
  obtain ⟨𝒱,hv⟩ := o.atLevel_filter
  have hr : RefinesAll o 𝒱 := hv
  have hw : (𝒱 : Filter Sample) ≤ o.models := hv 2
  obtain ⟨M,ℱ,hℱ,ha,hM⟩ := hr.represent h₂
  have hL := hM entire
  rw [ha] at hL
  obtain ⟨j,hj,hj'⟩ := ((h hL hw _ (half_pos he)).and
    (transfer_actual hL hw (by decide : 0 < 2) le_rfl (half_pos he))).exists
  filter_upwards [hj,hj'] with q hq hq'
  refine return_site hw ?_
  filter_upwards [hq,hq'] with x hx hy
  rw [evenCount,woven_cost (by decide : Even 2),woven_cost (by decide : Even 2)]
  change runCost 2 (Half.P x.modulus) ≤ C * runCost 2 (fixedWeight q x) + ε
  linarith only [hx,(abs_le.mp hy).2]

end
section
/- Ycore BlueFringe -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma score_abs [NeZero l] {F : ℕ → ℝ} (hF : ∀ h, |F h| ≤ A) : |score l F| ≤ A := by
  have hA := (abs_nonneg _).trans (hF 0)
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun p _ =>
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun u _ => ?_))
  unfold off
  split
  · exact hF _
  rw [abs_zero]
  exact hA

lemma score_fringe [NeZero l] (hl : l ≤ m) (hd : m ≤ l+d) {F : ℕ → ℝ}
    (hF : ∀ h, |F h| ≤ A) :
    (m:ℝ)^4 * (score m F - score l F) ≤ 8*(m:ℝ)^3*d*A := by
  have he := (abs_nonneg _).trans (hF 0)
  have hx : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hh : (m:ℝ)-l ≤ d := by rw [sub_le_iff_le_add'];exact_mod_cast hd
  have hp : 0 ≤ (m:ℝ)-l := sub_nonneg.mpr hx
  have hn : (m:ℝ)^4-(l:ℝ)^4 ≤ 4*(m:ℝ)^3*d := by
    calc
      _ = ((m:ℝ)-l)*(m+l)*(m^2+l^2) := by ring
      _ ≤ (d:ℝ)*(m+m)*(m^2+m^2) := by gcongr
      _ = _ := by ring
  have ht : 0 ≤ (m:ℝ)^4-(l:ℝ)^4 := sub_nonneg.mpr
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hx _)
  have h₁ := score_diff hl he (fun h => (abs_le.mp (hF h)).2)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (score_abs hF (l:=l))).1 ht
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hn he]

lemma score_neg (l : ℕ) (F : ℕ → ℝ) : score l (-F) = -score l F := by
  simp only [score,←expect_neg_distrib]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  unfold off
  split <;> simp

lemma score_alter [NeZero l] (hl : l ≤ m) (hd : m ≤ l+d) {F : ℕ → ℝ}
    (hF : ∀ h, |F h| ≤ A) (hx : 8*(d:ℝ)*A ≤ (m:ℝ)*ε) :
    |score m F - score l F| ≤ ε := by
  have hm := lt_of_lt_of_le (NeZero.pos l) hl
  have ht (G : ℕ → ℝ) (hG : ∀ h, |G h| ≤ A) : score m G - score l G ≤ ε := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^4)
    exact (score_fringe hl hd hG).trans (by
      linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (m:ℝ)^3)])
  have h' := ht (-F) (fun h => by simpa using hF h)
  rw [score_neg,score_neg] at h'
  exact abs_le.mpr ⟨by linarith only [h'],ht _ hF⟩

end
section
/- BlueStride -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma near_stride (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hz : ∀ᶠ x in 𝒱, ∀ y, |Z x y| ≤ A) (hd : 0 < d) (hb : Even d) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, |score (span 1 x.modulus) (corr (Z x)) - runCost d (Z x)| ≤ ε := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    ((span_grows zero_lt_one).comp o.space_tends)
  filter_upwards [hz,(o.span hd).filter_mono hv,
    (ht.eventually_ge_atTop (8*(d:ℝ)*A^2/ε)).filter_mono hv] with x hx hm hu
  let : NeZero (span d x.modulus * d) := ⟨(mul_pos hm hd).ne'⟩
  obtain ⟨h₁,h₂⟩ := span_compare hd x.modulus
  rw [←woven_cost hb]
  exact score_alter h₁ (show span 1 x.modulus ≤ span d x.modulus*d+d by omega)
    (corr_abs hx) ((div_le_iff₀ he).mp hu)

lemma stride_cost (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hz : ∀ᶠ x in 𝒱, ∀ y, |Z x y| ≤ A) (hd : 0 < d) (hb : Even d) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, |runCost 2 (Z x)-runCost d (Z x)| ≤ ε := by
  filter_upwards [near_stride hv hz (by decide : 0 < 2) (by decide) (half_pos he),
    near_stride hv hz hd hb (half_pos he)] with x h₁ h₂
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

end
section
/- BlueExact -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def ExactStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost q.factorial (fixedPrime L₁ j q x) ≤
        C * runCost q.factorial (fixedWeight q x) + ε

theorem ExactStep.lift (hh : ExactStep C k) (hc : 0 ≤ C) : ModelStep C k := by
  intro ι ℱ _ L₁ 𝒱 o hL hv ε he
  let δ := ε/(2+C)
  have hn : 0 < 2+C := by positivity
  have hδ := div_pos he hn
  filter_upwards [hh hL hv _ hδ,(hL.tends 2).eventually (Half.trained ..)] with j hj h
  filter_upwards [hj,eventually_ge_atTop 2] with q hq hu
  obtain ⟨A,hA⟩ := approx_bound h q
  have hd : Even q.factorial := even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) hu)
  have hw : ∀ᶠ x in 𝒱, ∀ y, |fixedWeight q x y| ≤ residueMass q.factorial :=
    Eventually.of_forall fun x => fixed_bound _ x
  filter_upwards [hq,stride_cost hv (Z:=fixedPrime L₁ j q) hA (Nat.factorial_pos _) hd hδ,
    stride_cost hv (Z:=fixedWeight q) hw (Nat.factorial_pos _) hd hδ] with x hx h₁ h₂
  linarith only [hx,(abs_le.mp h₁).2,mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hc,
    mul_div_cancel₀ ε hn.ne']

theorem ExactStep.done (hh : ExactStep C k) (hc : 0 ≤ C) (hC : C < 15/8)
    (hk : 16384 < k+1) (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  cyclic_result hc hC (Aligned.cyclic (ModelStep.aligned (hh.lift hc) hk h₂) hc)

end
section
/- BlueDrift -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def drift (d : ℕ) (W : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then
    counter p.2 (counter p.1 (echoTwo W u)) x else 0

lemma inv_drift (d : ℕ) (hw : Invariant w W) : Invariant w (drift d W) := by
  intro x y
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  split
  · exact inv_shift _ (inv_shift _ (inv_shift _ (inv_shift _ hw))) x y
  rfl

lemma drift_pos (d : ℕ) (hw : 0 ≤ W) : 0 ≤ drift d W := by
  intro x
  apply expect_nonneg
  intro p _
  apply expect_nonneg
  intro u _
  split
  · exact shift_pos _ (shift_pos _ (shift_pos _ (shift_pos _ hw))) x
  exact le_rfl

variable [NeZero X]

lemma drift_pair (d : ℕ) (f W : ZMod X → ℝ) : pair f (drift d W) =
    𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then
      pair (echoTwo f p) (echoTwo W u) else 0 := by
  simp only [pair,drift,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun u _ => ?_
  by_cases h : fromThree (amount p) (amount u)
  · simp only [h,↓reduceIte]
    change pair f (counter p.2 (counter p.1 (echoTwo W u))) = pair _ _
    rw [counter,pair_adj,pair_symm,counter,pair_adj,pair_symm]
  simp [h]

lemma drift_symm (d : ℕ) (f W : ZMod X → ℝ) :
    pair f (drift d W) = pair W (drift d f) := by
  rw [drift_pair,drift_pair,expect_comm]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [pair_symm,fromThree_iff,fromThree_iff]
  simp only [eq_comm]
  split <;> simp_all only

omit [NeZero X] in
lemma drift_add (d : ℕ) (f W : ZMod X → ℝ) :
    drift d (f+W) = drift d f + drift d W := by
  funext x
  simp only [drift,Pi.add_apply,echoTwo,pulse,counter,map_add,←expect_add_distrib]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  split <;> simp

theorem centered_cost (d : ℕ) (f W : ZMod X → ℝ) :
    runCost d (f+W) = runCost d f + runCost d W + 2 * pair f (drift d W) := by
  have hh : ∀ g : ZMod X → ℝ, runCost d g = pair g (drift d g) :=
    fun g => (drift_pair d g g).symm
  rw [hh,hh,hh,drift_add]
  have h := drift_symm d f W
  simp only [pair,Pi.add_apply,mul_add,add_mul,expect_add_distrib] at h ⊢
  linarith only [h]

end
section
/- BlueBillow -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
variable [NeZero X]

theorem Rolls.drift_bound (hw : 0 ≤ W) (hd : 0 < d) (hm : 0 < span d X)
    (h : Rolls W (fun x => 𝔼 i : Fin d, pulse i W x) C) :
    Rolls W (drift d W) C := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (span d X) := ⟨hm.ne'⟩
  let F := fun (p : Slot d) (i : Fin d) =>
    counter p.2 (counter p.1 (pulse i (fun x => 𝔼 j : Fin d, pulse j W x)))
  have hh : Rolls W (fun x => 𝔼 p, 𝔼 i, F p i x) C :=
    Rolls.average (F:=fun p x => 𝔼 i, F p i x) hw fun p =>
      Rolls.average (F:=F p) hw fun _ =>
        Rolls.slider _ hw (Rolls.slider _ hw (Rolls.slider _ hw h))
  refine Rolls.weaken hw (drift_pos d hw) ?_ hh
  intro x
  refine expect_le_expect fun p _ => ?_
  rw [avg_slots]
  simp only [F,counter,pulse,transport_avg]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  split
  · exact le_rfl
  exact shift_pos _ (shift_pos _ (shift_pos _ (shift_pos _ hw))) x

open Strong.Origin Pier

theorem drift_four :
    ∃ C : ℝ, 0 < C ∧ ∀ q d : ℕ, 0 < d → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel q.factorial ∣ X →
      (𝔼 x, wheelRaw q X x * drift d (wheelRaw q X) x ^ 4) ≤ C := by
  obtain ⟨C,hC,h⟩ := moved_moment zero_lt_one zero_lt_one 4
  refine ⟨16*C,by positivity,fun q d hd => ?_⟩
  filter_upwards [h q q,(span_grows hd).eventually_gt_atTop 0] with X hX hm
  intro _ hw
  simpa only [add_zero] using Rolls.drift_bound (raw_nn q X) hd hm (roll_base hw hd hm (hX hw hw)) 0

end
section
/- BlueRest -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
open Strong.Origin
open Finch.Pecan (coat_size)

theorem rest_small [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      pair (fixedWeight q x * L₁ j x) (drift q.factorial (fixedWeight q x)) ≤ ε := by
  obtain ⟨C,hC,hb⟩ := drift_four
  let R := (6+C)/(ε/2)
  have hR : 0 < R := by unfold R;positivity
  filter_upwards [coat_size h hv,h.uniform_mean hv (Nat.succ_pos k)
    (div_pos (half_pos he) hR)] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  let w := wheel q.factorial
  have : NeZero w := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩
  filter_upwards [hq,hq' w dvd_rfl,(o.tends.eventually_ge_atTop q).filter_mono hv,
    (o.space_tends.eventually (hb q q.factorial (Nat.factorial_pos q))).filter_mono hv]
    with x hx hm hn hd
  have hw : wheel q.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  let g := drift q.factorial (fixedWeight q x)
  have hi : Invariant w g := inv_drift _ (raw_inv hw)
  have hh : 0 ≤ g := drift_pos _ (raw_nn q _)
  have hb' := cell_measured (A:=R) hw hm (g:=fun y => min R (g y))
    (fun y z => by dsimp;rw [hi]) (fun y => le_min hR.le (hh y)) (fun _ => min_le_left ..)
  rw [div_mul_cancel₀ _ hR.ne'] at hb'
  have ht := trim_cross (W:=fixedWeight q x) (raw_nn q _) hR.le (L₁ j x) g
  have hf := hx 1 ⟨cube.mpr (fun _ => by simp),fun _ _ => rfl⟩
  rw [one_mul] at hf
  have hs := ht.trans (add_le_add hf (hd hw))
  have ha : R*(ε/2) = 6+C := div_mul_cancel₀ _ (half_pos he).ne'
  rw [←ha] at hs
  have hs' := le_of_mul_le_mul_left hs hR
  change pair (fixedWeight q x * L₁ j x) g ≤ ε
  linarith only [hs',hb']

end
section
/- BlueCore -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def CoreStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost q.factorial (fixedWeight q x * L₁ j x) ≤
        C * runCost q.factorial (fixedWeight q x) + ε

theorem CoreStep.toExact (h : CoreStep C k) : ExactStep (1+C) k := by
  intro ι ℱ _ L₁ 𝒱 o hL hv ε he
  filter_upwards [h hL hv _ (half_pos he),rest_small hL hv (half_pos (half_pos he))] with j hj h₁
  filter_upwards [hj,h₁] with q hq h₂
  filter_upwards [hq,h₂] with x hx ht
  rw [fixedPrime,fields,Pi.add_apply,Pi.one_apply,mul_add,mul_one,centered_cost]
  linarith only [hx,ht]

theorem CoreStep.done (h : CoreStep C k) (hc : 0 ≤ C) (hC : C < 7/8)
    (hk : 16384 < k+1) (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  ExactStep.done h.toExact (by linarith) (by linarith) hk h₂

end
section
/- Ylink BlueLink -/
open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}

def edge (p u : Slot d) (b c : (ZMod w)ˣ) :=
  if fromThree (amount p) (amount u) ∧ joins p u b c then (w:ℝ) else 0

lemma edge_nn (p u : Slot d) (b c : (ZMod w)ˣ) : 0 ≤ edge p u b c := by
  unfold edge
  split <;> positivity

lemma edge_symm (p u : Slot d) (b c : (ZMod w)ˣ) : edge p u b c = edge u p c b := by
  have he : fromThree (amount p) (amount u) ∧ joins p u b c ↔
      fromThree (amount u) (amount p) ∧ joins u p c b := by
    rw [fromThree_iff,fromThree_iff,joins,joins]
    exact and_congr eq_comm eq_comm
  simp only [edge,he]

variable [NeZero X]

lemma edge_term (hw : w ∣ wheel d) (hx : w ∣ X) (f : ZMod X → ℝ)
    (p u : Slot d) (b c : (ZMod w)ˣ) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (cell b*f) p) (echoTwo (cell c*f) u) else 0) =
    edge p u b c * pair (echoTwo (f*veil (cell b)) p) (echoTwo (f*veil (cell c)) u) := by
  by_cases h : fromThree (amount p) (amount u)
  · rw [ite_eq_left h]
    by_cases he : joins p u b c
    · rw [edge,ite_eq_left ⟨h,he⟩,cell_veil,cell_veil,pair,pair,mul_expect]
      refine expect_congr rfl fun x _ => ?_
      simp only [echoTwo,pulse,map_smul,Pi.smul_apply,smul_eq_mul]
      rw [mul_mul_mul_comm,mul_self_sqrt (Nat.cast_nonneg _)]
    rw [edge,ite_eq_right (fun h' => he h'.2),zero_mul,pair]
    apply expect_eq_zero
    intro x _
    rw [echo_cell hw hx,echo_cell hw hx]
    split_ifs with h₁ h₂
    · exact False.elim (he (h₁.symm.trans h₂))
    all_goals simp
  simp [edge,h]

lemma join_avg [NeZero w] (hw : w ∣ wheel d) (hx : w ∣ X)
    (f : ZMod X → ℝ) (p u : Slot d) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (wheelWeight w X*f) p) (echoTwo (wheelWeight w X*f) u) else 0) =
    𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c *
      pair (echoTwo (f*veil (cell b)) p) (echoTwo (f*veil (cell c)) u) := by
  simp_rw [←edge_term hw hx]
  split
  · rw [echo_avg,echo_avg,←pair_means (fun b : (ZMod w)ˣ => echoTwo (cell b*f) p)
      (fun c : (ZMod w)ˣ => echoTwo (cell c*f) u)]
  simp

end
section
/- BluePacket -/
open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}
variable [NeZero X]
variable [NeZero w]

def board (w : ℕ) [NeZero w] (a : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ,
    edge p u b c * (fourMag a p u * (g b * g c))

theorem spectral_board (hw : w ∣ wheel d) (hx : w ∣ X) (f : ZMod X → ℝ) :
    runCost d (wheelWeight w X*f) ≤ ∑ y, board w (envelope d y) (fun l => packet l f y) := by
  simp only [runCost,cost,join_avg hw hx,board,←expect_sum_comm]
  refine expect_le_expect fun p _ => expect_le_expect fun u _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (pair_packet p u b c f) (edge_nn ..)

end
section
/- BlueBoard -/
open Cubes.Full.Half (ray wheelRaw wheelWeight)
open Skew.Band.Mean (span)
open Finch.Pecan (veil spectrum)
open Spectral
open scoped ComplexConjugate
variable {p u : Slot d} {l' : (ZMod w)ˣ} {x y : ZMod X}
variable [NeZero X] [NeZero w] [NeZero (span d X)]

theorem board_base (hw : w ∣ wheel d) (hx : w ∣ X) :
    runCost d (wheelWeight w X) = board w (1 : Fin d → ℝ) 1 := by
  rw [←mul_one (wheelWeight w X),runCost,cost,board]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [join_avg hw hx]
  refine expect_congr rfl fun b _ => expect_congr rfl fun c _ => ?_
  rw [←edge_term hw hx]
  by_cases h : fromThree (amount p) (amount u) ∧ joins p u b c
  · rw [ite_eq_left h.1,pair_joined hw hx _ _ h.2,edge,ite_eq_left h]
    simp [fourMag,twoMag]
  rw [edge_term hw hx,edge,ite_eq_right h,zero_mul,zero_mul]

omit [NeZero X] [NeZero (span d X)] in
def rowWeight (d : ℕ) (b : (ZMod w)ˣ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 c : (ZMod w)ˣ, edge p u b c

omit [NeZero X] [NeZero (span d X)] in
lemma rows_total (w : ℕ) [NeZero w] (d : ℕ) :
    (𝔼 b : (ZMod w)ˣ, rowWeight d b) = board w (1 : Fin d → ℝ) 1 := by
  simp only [rowWeight,board,fourMag,twoMag,Pi.one_apply,mul_one]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => by rw [expect_comm]

end
section
/- BlueCrest -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral
open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)
open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}
open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}
open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}
variable [NeZero X] [NeZero w] [NeZero (span d X)]

lemma edge_base (hw : w ∣ wheel d) (hx : w ∣ X) (p u : Slot d) (b c : (ZMod w)ˣ) :
    (if fromThree (amount p) (amount u) then
      pair (echoTwo (cell b*(1 : ZMod X → ℝ)) p) (echoTwo (cell c*1) u) else 0) =
    edge p u b c := by
  by_cases h : fromThree (amount p) (amount u) ∧ joins p u b c
  · rw [ite_eq_left h.1,pair_joined hw hx b c h.2,edge,ite_eq_left h]
  rw [edge_term hw hx,edge,ite_eq_right h,zero_mul]

lemma row_pair (hw : w ∣ wheel d) (hx : w ∣ X) (b : (ZMod w)ˣ) :
    rowWeight d b = pair (cell b) (drift d (wheelWeight w X)) := by
  rw [drift_pair]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  simp_rw [←edge_base hw hx]
  split
  · rw [←mul_one (wheelWeight w X),echo_avg,mul_one,pair]
    simp only [pair,mul_expect]
    rw [expect_comm]
  simp

lemma rows_four (hw : w ∣ wheel d) (hx : w ∣ X) (hi : Invariant w (wheelWeight w X)) :
    (𝔼 b : (ZMod w)ˣ, rowWeight d b ^4) =
    𝔼 y, wheelWeight w X y * drift d (wheelWeight w X) y ^ 4 := by
  have hf := inv_drift d hi
  have ht : Invariant w (fun y => drift d (wheelWeight w X) y^4) := by
    intro x y
    dsimp
    rw [hf]
  simp_rw [←cell_mean w,expect_mul]
  rw [expect_comm (f:=fun x b => cell b x * drift d (wheelWeight w X) x ^ 4)]
  refine expect_congr rfl fun b _ => ?_
  rw [row_pair hw hx,cell_read hx _ hf]
  exact (cell_read hx b ht).symm

end
section
/- BlueLedger -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral
open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)
open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}
open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}
open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}
variable [NeZero w]

lemma full_row (d : ℕ) (z : (ZMod w)ˣ → ℝ) :
    (𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c*z b) =
      𝔼 b, rowWeight d b*z b := by
  simp only [rowWeight,expect_mul]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun p _ => by rw [expect_comm]

lemma full_both (d : ℕ) (z : (ZMod w)ˣ → ℝ) :
    (𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 b : (ZMod w)ˣ, 𝔼 c : (ZMod w)ˣ, edge p u b c*(z b+z c)) =
      2*(𝔼 b, rowWeight d b*z b) := by
  simp only [mul_add,expect_add_distrib]
  rw [two_mul,←full_row]
  rw [add_right_inj]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun b _ => expect_congr rfl fun c _ => by rw [edge_symm]

end
section
/- BlueBilateral -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral
open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)
open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}
open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}
open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}
open Mesa (Depth)
open Finch.Pecan (gate)
variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

lemma board_difference [NeZero w] {z : Fin d → ℝ}
    {u v : (ZMod w)ˣ → ℝ} (h : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ b, v b ∈ Set.Icc (0:ℝ) (u b)) (hδ : 0 ≤ δ) :
    δ*(board w z u - board w z v) ≤ 2*(𝔼 b, rowWeight d b*toll δ (u b) (v b)) := by
  rw [←full_both d (fun b => toll δ (u b) (v b))]
  simp only [board,←expect_sub_distrib,mul_expect]
  refine expect_le_expect fun p _ => expect_le_expect fun r _ =>
    expect_le_expect fun b _ => expect_le_expect fun c _ => ?_
  rw [←mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pay_pair (mag_ok h p r) (hv _) (hv _) hδ) (edge_nn ..)

lemma band_difference [NeZero w] (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y b, g' y b ∈ Set.Icc (0:ℝ) (g y b)) (hδ : 0 ≤ δ) :
    δ*((∑ y, board w (a y) (g y)) - (∑ y, board w (a y) (g' y))) ≤
      2*((𝔼 b, rowWeight d b*massAt (g-g') b) + δ^2 * (𝔼 b, rowWeight d b*massAt g b)) := by
  rw [←sum_sub_distrib,mul_sum]
  refine (sum_le_sum (s:=univ) (fun y _ => board_difference (ha y) (hv y) hδ)).trans_eq ?_
  rw [←mul_sum,←expect_sum_comm]
  conv_rhs => rw [mul_expect,←expect_add_distrib]
  refine congrArg (fun x : ℝ => 2*x) (expect_congr rfl fun b _ => ?_)
  rw [←mul_sum]
  simp only [toll,sum_add_distrib,←mul_sum,massAt,Pi.sub_apply]
  ring

end
section
/- BlueSlack -/
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}
open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral
open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)
open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}
open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}
open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}
open Mesa (Depth)
open Finch.Pecan (gate)
variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

lemma Slack.approx [NeZero w] (hs : Slack A C ε δ R ν)
    (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y b, g' y b ∈ Set.Icc (0:ℝ) (g y b))
    (hr : (𝔼 b : (ZMod w)ˣ, rowWeight d b^4) ≤ C)
    (hm : (𝔼 b, massAt g b^2) ≤ A)
    (hd : (𝔼 b, massAt (g-g') b) ≤ 7*ν) :
    (∑ y, board w (a y) (g y)) ≤ (∑ y, board w (a y) (g' y)) + ε := by
  have hz : (𝔼 b, massAt (g-g') b ^2) ≤ A :=
    le_trans (expect_le_expect fun b _ => pow_le_pow_left₀
      (mass_nonneg _ _) (mass_smaller hv b) 2) hm
  have h₀ := row_budget_trunc _ _ (mass_nonneg _) hs.hr.le hz hr hd
  rw [←hs.head] at h₀
  have h₁ := le_of_mul_le_mul_left h₀ hs.hr
  have h₂ := (mul_le_mul_of_nonneg_left (row_budget _ _ hm hr) hs.hδ.le).trans_eq hs.tail
  have h₃ := band_difference ha hv hs.hδ.le
  apply le_of_mul_le_mul_left _ hs.hδ
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hs.hδ.le]

omit [Fintype I] in
lemma Slack.removal [NeZero w] (hs : Slack A C ε δ R ν)
    (ha : ∀ y i, a y i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ y b, 0 ≤ g y b)
    (hr : (𝔼 b : (ZMod w)ˣ, rowWeight d b^4) ≤ C)
    (hm : (𝔼 b, massAt g b^2) ≤ A)
    (he : (𝔼 b, e b) ≤ ν) (hp : ∀ b, Account L a g e b) :
    (∑ y, board w (a y) (g y)) ≤ (∑ y, board w (a y) (reduce a g e y)) + ε := by
  apply Slack.approx hs ha (fun y b => reduce_le (hp b).nn (hg y b)) hr hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 7))
  rw [mul_expect]
  exact expect_le_expect fun b _ => (hp b).loss

end
section
/- BlueArc -/
open Finch.Pecan (gate)
open Skew.Band.Mean
variable {L : I → Label} {c : I → (ZMod w)ˣ → ℝ}
variable {s t g h₀ : (ZMod w)ˣ → ℝ} {v : Fin d → ℝ}

def linkWeight (v : Fin d → ℝ) (b c : (ZMod w)ˣ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, edge p u b c * fourMag v p u

lemma link_nn (hv : ∀ i, 0 ≤ v i) (b c : (ZMod w)ˣ) : 0 ≤ linkWeight v b c :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (edge_nn ..) (mul_nonneg (mul_nonneg (hv _) (hv _)) (mul_nonneg (hv _) (hv _)))

lemma link_flip (v : Fin d → ℝ) (b c : (ZMod w)ˣ) : linkWeight v b c = linkWeight v c b := by
  rw [linkWeight,linkWeight,expect_comm]
  exact expect_congr rfl fun u _ => expect_congr rfl fun p _ =>
    congrArg₂ (· * ·) (edge_symm p u b c) (mul_comm ..)

lemma board_link [NeZero w] (v : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ) :
    board w v g = 𝔼 b, 𝔼 c, linkWeight v b c * (g b*g c) := by
  simp_rw [linkWeight,expect_mul]
  simp only [mul_assoc]
  unfold board
  have perm {T U : Type} [Fintype T] [Fintype U] (f : T → T → U → U → ℝ) :
      (𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, f i j a b) = 𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, f i j a b := by
    have mid (i : T) : (𝔼 j, 𝔼 a, 𝔼 b, f i j a b) = 𝔼 a, 𝔼 b, 𝔼 j, f i j a b := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm ..
    simp_rw [mid]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  exact perm (fun p u b c => edge p u b c * (fourMag v p u * (g b*g c)))

end
section
/- BlueSchur -/
open Finch.Pecan (gate)
open Skew.Band.Mean
variable {L : I → Label} {c : I → (ZMod w)ˣ → ℝ}
variable {s t g h₀ : (ZMod w)ˣ → ℝ} {v : Fin d → ℝ}

def degree [NeZero w] (v : Fin d → ℝ) (s : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :=
  𝔼 c : (ZMod w)ˣ, linkWeight v b c * s c

lemma link_average [NeZero w] (v : Fin d → ℝ) (s t : (ZMod w)ˣ → ℝ) :
    (𝔼 b, 𝔼 c, linkWeight v b c * (s b * t c)) = 𝔼 b, degree v s b * t b := by
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [degree,expect_mul]
  exact expect_congr rfl fun a _ => by rw [link_flip,mul_assoc]

theorem schur [NeZero w] (hv : ∀ i, 0 ≤ v i) (hs : ∀ b, 0 < s b)
    (hd : ∀ b, degree v s b ≤ t b * s b) (g : (ZMod w)ˣ → ℝ) :
    board w v g ≤ 𝔼 b, t b * g b ^ 2 := by
  let k := fun b => g b ^ 2 / s b
  have h (b a) : 2*(linkWeight v b a * (g b*g a)) ≤
      linkWeight v b a * (s a * k b) + linkWeight v b a * (s b * k a) := by
    rw [mul_left_comm,←mul_add]
    exact mul_le_mul_of_nonneg_left (half_bound _ _ (hs _) (hs _)) (link_nn hv _ _)
  have hh := expect_le_expect (s:=univ) fun b _ => expect_le_expect (s:=univ) fun a _ => h b a
  have h₁ : (𝔼 b, 𝔼 a, linkWeight v b a * (s a*k b)) =
      𝔼 b, degree v s b * k b := by
    refine expect_congr rfl fun b _ => ?_
    simp only [degree,expect_mul,mul_assoc]
  simp_rw [←mul_expect,expect_add_distrib] at hh
  rw [h₁,link_average v s k] at hh
  rw [board_link]
  have ht : (𝔼 b, degree v s b * k b) ≤ 𝔼 b, t b * g b ^ 2 := by
    refine expect_le_expect fun b _ => ?_
    have hk : 0 ≤ k b := div_nonneg (sq_nonneg _) (hs b).le
    apply (mul_le_mul_of_nonneg_right (hd b) hk).trans_eq
    unfold k
    rw [mul_assoc,mul_div_cancel₀ _ (hs b).ne']
  linarith only [hh,ht]

end
end
end Linnik2.Blue.Violet

namespace Linnik2.Kiln.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}
open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

section
/- Ykiln KilnField -/
variable [NeZero w]

def cell (f : ZMod w → ℝ) (z : ZMod w) (p q : Slot n) :=
  if IsUnit (point z p q) ∧ Blue.Violet.fromThree (amount p) (amount q)
  then cost w * f (point z p q) else 0

lemma cell_eq (f : ZMod w → ℝ) (b : (ZMod w)ˣ) (p q : Slot n) :
    (𝔼 c : (ZMod w)ˣ, Blue.Violet.edge p q b c * f c) = cell f b p q := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient]
  by_cases hh : IsUnit (point (b:ZMod w) p q) ∧ Blue.Violet.fromThree (amount p) (amount q)
  · obtain ⟨c,hc⟩ := hh.1
    have h (a : (ZMod w)ˣ) : joins p q b a ↔ a = c := by
      rw [joins_point,←hc,Units.val_inj]
    rw [cell,ite_eq_left hh,Finset.sum_eq_single_of_mem c (mem_univ c)]
    · rw [Blue.Violet.edge,ite_eq_left ⟨hh.2,(h _).mpr rfl⟩,cost,hc]
      ring
    intro a _ ha
    simp [Blue.Violet.edge,h,ha]
  rw [cell,ite_eq_right hh]
  suffices (∑ c : (ZMod w)ˣ, Blue.Violet.edge p q b c * f c) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro c _
  rw [Blue.Violet.edge,ite_eq_right,zero_mul]
  intro g
  exact hh ⟨(joins_point p q b c |>.mp g.2) ▸ c.isUnit,g.1⟩

end
section
/- KilnRow -/
variable [NeZero w] {t : ℕ} {v : Fin (t*4) → ℝ}

def line (x : Fin n → ℝ) (f : ZMod w → ℝ) (z : ZMod w) :=
  𝔼 p : Slot n, 𝔼 q : Slot n, cell f z p q * fourMag x p q

theorem degree_line (x : Fin n → ℝ) (f : ZMod w → ℝ) (b : (ZMod w)ˣ) :
    Blue.Violet.degree x (fun c : (ZMod w)ˣ => f c) b = line x f b := by
  simp only [Blue.Violet.degree,Blue.Violet.linkWeight,expect_mul,line,←cell_eq]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun q _ => expect_congr rfl fun c _ => mul_right_comm ..

lemma row_line (n : ℕ) (b : (ZMod w)ˣ) :
    Blue.Violet.rowWeight n b = line (1 : Fin n → ℝ) 1 (b:ZMod w) := by
  simp only [Blue.Violet.rowWeight,line,←cell_eq,fourMag,twoMag,Pi.one_apply,mul_one]

end
end
end Linnik2.Kiln.Violet

namespace Linnik2.Arcade.Violet
open Finset Real Blue Kiln
open scoped BigOperators Classical
noncomputable section
variable {n w Q : ℕ} [NeZero w] [NeZero Q] {h : 3 ∣ w} {z : ZMod 3}
variable {p q : Slot n} {g : ZMod w → ℝ} {x : ZMod w}
variable (s : Shell w Q)

/- Yarcade -/
omit [NeZero w] in
lemma across (p q : Slot n) : Blue.Violet.fromThree (amount p) (amount q) ↔
    (step p q : ZMod 3) = 0 := by
  rw [Blue.Violet.fromThree_iff,step,sub_eq_zero,ZMod.natCast_eq_natCast_iff]
  rfl

theorem reduce (hx : IsUnit x) (p q : Slot n) (k : ZMod Q → ℝ) :
    Kiln.Violet.cell (fun a => k (s.restrict a)) x p q =
      3 * tile 0 (s.restrict x) (white*k) p q := by
  have hp : s.parity x ≠ 0 := ((s.reduce _).mp hx).1
  have hz := nz s.three hx
  rw [Kiln.Violet.cell,tile,pick,across,←show x + step p q = point x p q by
    rw [step,point,add_sub_assoc] ]
  simp only [s.reduce,map_add,Shell.even_step,Shell.restrict_step,color_step,add_zero,
    Pi.mul_apply,white]
  by_cases he : (step p q : ZMod 3) = 0
  · simp only [he,add_zero,and_iff_right hp,and_iff_right hz,and_true,ite_true,
      one_mul,s.ratio]
    split <;> ring
  simp [he]

def fixed (v : Fin n → ℝ) (k : ZMod Q → ℝ) (b : ZMod Q) :=
  𝔼 p, 𝔼 q, tile 0 b (white*k) p q * fourMag v p q

def spot (b : (ZMod w)ˣ) := (b.isUnit.map s.restrict).unit

theorem spot_mean (F : (ZMod Q)ˣ → ℝ) :
    (𝔼 b, F (spot s b)) = 𝔼 b, F b := by
  let f : ZMod Q → ℝ := fun z => if hz : IsUnit z then F hz.unit else 0
  have hv (b : (ZMod w)ˣ) : f (s.restrict b) = F (spot s b) := dite_eq_left (b.isUnit.map s.restrict)
  have hw (b : (ZMod Q)ˣ) : f b.val = F b := by
    rw [show f b.val = F b.isUnit.unit from dite_eq_left b.isUnit]
    exact congrArg F (Units.ext rfl)
  simpa only [Shell.lift,hv,hw,expect_const univ_nonempty] using s.average (fun _ => f)

theorem loc_degree (v : Fin n → ℝ) (k : ZMod Q → ℝ) (b : (ZMod w)ˣ) :
    Blue.Violet.degree v (fun a : (ZMod w)ˣ => k (s.restrict a)) b =
      3 * fixed v k (spot s b).val := by
  rw [Kiln.Violet.degree_line v (fun a => k (s.restrict a)) b,Kiln.Violet.line,fixed]
  simp only [reduce s b.isUnit,mul_assoc,mul_expect]
  rfl

end
end Linnik2.Arcade.Violet

namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section

section
/- Yport BriarColor -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]
variable {a : ZMod 3}

theorem opposite (h : Nat.Coprime 3 Q) (b : ZMod 3) (y : ZMod Q) :
    tint (cut h 1) (baseWeight (3*Q)) (glue h (1+b) y) =
      if b=0 then 3 * baseWeight Q y else 0 := by
  have hh : 1+b = 1 ↔ b=0 := by decide +revert
  rw [isolate h 1 one_ne_zero]
  simp [hh]

theorem alternate (h : Nat.Coprime 3 Q) (x : ZMod Q) (z : ZMod 3)
    (i j k l : Fin n) :
    tint (cut h 1) (baseWeight (3*Q))
      (glue h (1+z) x + spark i + spark j - spark k - spark l) =
      if z+spark i+spark j-spark k-spark l=0 then
        3 * baseWeight Q (x+spark i+spark j-spark k-spark l) else 0 := by
  have back (t : ZMod 3) (w : ZMod Q) (i : Fin n) :
      glue h t w - spark i = glue h (t - spark i) (w - spark i) := by
    rw [sub_eq_iff_eq_add,locate,sub_add_cancel,sub_add_cancel]
  rw [locate,locate,back,back,add_assoc (1:ZMod 3),add_assoc (1:ZMod 3), add_sub_assoc (1:ZMod 3),add_sub_assoc (1:ZMod 3),opposite]

end
section
/- MallowGrid -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q]

def fullGrid (n : ℕ) (h : Nat.Coprime 3 Q) : Grid Q := fun d e => drift n d e (tint (cut h 1) (baseWeight (3*Q)))
def lowGrid (S : Finset ℕ) (h : Nat.Coprime 3 Q) : Grid Q :=
  fun d e => tint (cut h 1) (band (3*Q) d e S)

variable (n : ℕ) (h : Nat.Coprime 3 Q) (D : Grid Q)

end
section
/- MallowBlock -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def port : Point n := fun i j k l =>
  tint (cut h 1) (baseWeight (3*Q))
    (atOne h b + spark i + spark j - spark k - spark l)

lemma port_formula (i j k l : Fin n) : port n h b i j k l =
    if (spark i+spark j-spark k-spark l : ZMod 3) = 0 then
      3 * baseWeight Q (b.val+spark i+spark j-spark k-spark l) else 0 := by
  simpa only [add_zero,zero_add,atOne,port] using alternate h b.val 0 i j k l

theorem port_nn (i j k l : Fin n) : 0 ≤ port n h b i j k l := by
  rw [port_formula]
  split
  · unfold baseWeight
    split <;> positivity
  exact le_rfl

def value (F : Point n) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, F i j k l * port n h b i j k l

lemma value_left (F : Point n) :
    value n h b (fun i j k l => F j i k l) = value n h b F := by
  rw [value,expect_comm,value]
  simp only [port,add_right_comm (atOne h b)]

lemma value_right (F : Point n) :
    value n h b (fun i j k l => F i j l k) = value n h b F := by
  apply expect_congr rfl
  intro i _
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  simp only [port,sub_right_comm (atOne h b + spark i + spark j)]

lemma value_le {F G : Point n} (hl : ∀ i j k l, F i j k l ≤ G i j k l) :
    value n h b F ≤ value n h b G :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    mul_le_mul_of_nonneg_right (hl _ _ _ _) (port_nn ..)

end
section
/- MallowVal -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma value_add (F H : Point n) :
    value n h b (fun i j k l => F i j k l + H i j k l) = value n h b F + value n h b H := by
  simp only [value,add_mul,expect_add_distrib]

lemma value_sub (F H : Point n) :
    value n h b (fun i j k l => F i j k l - H i j k l) = value n h b F - value n h b H := by
  simp only [value,sub_mul,expect_sub_distrib]

lemma value_scale (c : ℝ) (F : Point n) :
    value n h b (fun i j k l => c * F i j k l) = c * value n h b F := by
  simp only [value,mul_assoc,mul_expect]

lemma value_div (F : Point n) (c : ℝ) :
    value n h b (fun i j k l => F i j k l / c) = value n h b F / c := by
  simp only [value,div_mul_eq_mul_div,expect_div]

def mass := value n h b 1

lemma value_const (c : ℝ) : value n h b (fun _ _ _ _ => c) = c * mass n h b := by
  simpa only [mass,Pi.one_apply,mul_one] using value_scale n h b c 1

lemma mass_nn : 0 ≤ mass n h b :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg zero_le_one (port_nn ..)

end
section
/- MallowSingles -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma val_p (f : Fin n → ℝ) :
    value n h b (fun i _ _ _ => f i) =
      𝔼 p : Fin n, f p * fullGrid n h 1 2 (shift n h b p) := by
  change quad (fun i j k l => f i * port n h b i j k l) = _
  simp only [quad,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,shift]

lemma val_m (f : Fin n → ℝ) :
    value n h b (fun _ _ k _ => f k) =
      𝔼 p : Fin n, f p * fullGrid n h 2 1 (negshift n h b p) := by
  change quad (fun i j k l => f k * port n h b i j k l) = _
  rw [quad_minus]
  simp only [quad,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,negshift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

end
section
/- MallowMultis -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma val_pp (f : Fin n → Fin n → ℝ) :
    value n h b (fun i j _ _ => f i j) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 0 2 (addtwo n h b p) := by
  change quad (fun i j k l => f i j * port n h b i j k l) = _
  simp only [quad,←univ_product_univ,expect_product,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,pullback,mul_expect,port,addtwo,shift]

lemma val_mm (f : Fin n → Fin n → ℝ) :
    value n h b (fun _ _ k l => f k l) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 2 0 (subtwo n h b p) := by
  change quad (fun i j k l => f k l * port n h b i j k l) = _
  rw [quad_flip]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,mul_expect,port,subtwo,negshift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

lemma val_pm (f : Fin n → Fin n → ℝ) :
    value n h b (fun i _ k _ => f i k) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 1 1 (mix n h b p) := by
  change quad (fun i j k l => f i k * port n h b i j k l) = _
  rw [quad_mix]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,mix,shift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

lemma val_ppm (f : Fin n → Fin n → Fin n → ℝ) :
    value n h b (fun i j k _ => f i j k) =
      𝔼 p : Triple n, f p.1.1 p.1.2 p.2 * fullGrid n h 0 1 (addsub n h b p) := by
  change quad (fun i j k l => f i j k * port n h b i j k l) = _
  simp only [quad,←univ_product_univ,expect_product,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,pullback,mul_expect,port,addsub,addtwo,shift]

lemma val_pmm (f : Fin n → Fin n → Fin n → ℝ) :
    value n h b (fun i _ k l => f i k l) =
      𝔼 p : Triple n, f p.1.1 p.1.2 p.2 * fullGrid n h 1 0 (subadd n h b p) := by
  change quad (fun i j k l => f i k l * port n h b i j k l) = _
  rw [quad_carry]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,mul_expect,port,subadd,mix,shift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

end
section
/- MallowPolar -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
open Heron (Pack)

theorem first_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).one) = p1 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.one,value_div,value_add]
  rw [value_left n h b (fun i _ _ _ => f i),value_right n h b (fun _ _ k _ => f k),
    val_p,val_m,p1,g1,blend_sum]
  ring

end
section
/- MallowMeans -/
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}
variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
open Heron (Pack)

theorem second_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).two) = p2 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.two,value_div,value_add]
  rw [value_left n h b (fun i _ _ l => f i*f l),
    value_left n h b (fun i _ k _ => f i*f k),
    value_right n h b (fun i _ k _ => f i*f k)]
  rw [val_pp n h b (fun i j => f i*f j),val_pm n h b (fun i j => f i*f j),
    val_mm n h b (fun i j => f i*f j),p2,g2,blend_sum,blend_sum]
  ring

theorem third_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).three) = p3 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.three,value_div,value_add]
  rw [value_left n h b (fun i _ k l => f i*f k*f l),
    value_right n h b (fun i j k _ => f i*f j*f k)]
  rw [val_ppm n h b (fun i j k => f i*f j*f k),val_pmm n h b (fun i j k => f i*f j*f k),
    p3,g3,blend_sum]
  ring

end
section
/- Yembed -/
variable {Q : ℕ} [NeZero Q]

def yield4 (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (f : Fin n → ℝ) :=
  value n h b (fun i j k l => (gather n f i j k l).four)

end
end
end Linnik2.Briar.Violet

namespace Linnik2.Weave.Violet
open Finset Real Filter Blue Kiln Arcade
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}
open Briar.Violet

lemma atPort (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (i j k l : Fin d) :
    port d h b i j k l =
    3 * tile 0 b.val (white * (1 : ZMod Q → ℝ)) (i,j) (k,l) := by
  rw [port_formula,tile,Arcade.pick,offset,offset,Pi.mul_apply,Pi.one_apply,mul_one]
  rw [←add_sub_assoc,←add_sub_assoc,←add_assoc]
  split
  · rw [one_mul]
    rfl
  rw [zero_mul,mul_zero]

lemma row (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (v : Fin d → ℝ) :
    yield4 d h b v = 3 * Arcade.Violet.fixed v 1 b.val := by
  unfold yield4 value Arcade.Violet.fixed
  simp only [Slot,←univ_product_univ,expect_product,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  rw [atPort]
  simp only [Heron.Pack.four,Briar.gather,fourMag,twoMag]
  ring

lemma row_full (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (d : ℕ) :
    mass d h b = yield4 d h b 1 := by
  rw [yield4,Briar.Violet.mass]
  refine congrArg (value d h b) ?_
  funext i j k l
  simp only [Briar.gather,Heron.Pack.four,Pi.one_apply,one_mul]

variable (s : Shell w Q)
theorem row_single (b : (ZMod w)ˣ) (v : Fin d → ℝ) :
    Blue.Violet.degree v 1 b = yield4 d s.coprime (Arcade.Violet.spot s b) v :=
  (Arcade.Violet.loc_degree s v 1 b).trans (row s.coprime (Arcade.Violet.spot s b) v).symm

theorem row_total (d : ℕ) :
    Blue.Violet.board w (1 : Fin d → ℝ) 1 = 𝔼 b, mass d s.coprime b := by
  rw [←Blue.Violet.rows_total,←Arcade.Violet.spot_mean s]
  refine expect_congr rfl fun b _ => ?_
  rw [row_full,←row_single s,Kiln.Violet.row_line,←Kiln.Violet.degree_line]
  rfl

theorem transfer {J : Type} [Fintype J] (v : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (h : ∀ y i, 0 ≤ v y i) :
    (∑ y, Blue.Violet.board w (v y) (g y)) ≤
      𝔼 b : (ZMod w)ˣ, ∑ y, yield4 d s.coprime (Arcade.Violet.spot s b) (v y) * g y b ^ 2 := by
  rw [expect_sum_comm]
  refine sum_le_sum fun y _ => ?_
  exact Blue.Violet.schur (s:=1) (h y) (fun _ => zero_lt_one)
    (fun b => by rw [row_single s,Pi.one_apply,mul_one]) (g y)

end
end Linnik2.Weave.Violet

namespace Linnik2.Parrot.Violet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}
open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

section
/- Yrates ParrotBoard -/
def Cost (L : I → Label) (d w : ℕ) [NeZero w] (T ε t : ℝ) :=
  ∀ {J : Type} [Fintype J] {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ},
    Allowed L a g → (𝔼 b, extra a g b) ≤ t → (∑ y, Blue.Violet.board w (a y) (g y)) ≤ T*Blue.Violet.board w (1 : Fin d → ℝ) 1 + ε

def Step (T : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∃ (I : Type) (_ : Fintype I) (L : I → Label),
    ∀ᶠ q : ℕ in atTop, Cost L q.factorial (rack q) T ε t

variable {f : ZMod X → ℝ}
omit [Fintype I] in
lemma Cost.transfer [NeZero X] [NeZero (span q.factorial X)] {T t : ℝ}
    (hc : Cost L q.factorial (rack q) T ε t)
    (hw : rack q ∣ X)
    (hr : (𝔼 b : (ZMod (rack q))ˣ, Blue.Violet.rowWeight q.factorial b^4) ≤ C)
    (hs : Slack 24202 C ε δ R ν)
    (hm : (𝔼 b : (ZMod (rack q))ˣ, overflow f b^2) ≤ 1)
    {e : (ZMod (rack q))ˣ → ℝ} (he : (𝔼 b, e b) ≤ ν)
    (hp : ∀ b, Account L (envelope q.factorial) (signals (rack q) f) e b)
    (hu : ∀ i : Fin q.factorial, Ticket t (ray i.val) 2.2043 (envelope q.factorial) (signals (rack q) f)) :
    Blue.Violet.runCost q.factorial (wheelRaw q X * f) ≤ T*Blue.Violet.runCost q.factorial (wheelRaw q X) + 2*ε := by
  have ha := Blue.Violet.Slack.removal hs (a:=envelope q.factorial) (g:=signals (rack q) f) (envelope_mem _) (fun _ _ => norm_nonneg _) hr (mass_budget hm) he hp
  have hb := hc (cleared hp) (sample (envelope_mem _) (fun _ _ => norm_nonneg _) hp hu)
  have hh : wheelRaw q X = wheelWeight (rack q) X := raw_eq_weight q X
  rw [hh,Blue.Violet.board_base (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw]
  refine (Blue.Violet.spectral_board (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw f).trans (ha.trans ?_)
  linarith only [hb]

end
section
/- ParrotGate -/
open Strong.Origin

theorem Step.core (h : Step A) (hk : Depth k) (hk' : 16384 < k+1) :
    Blue.Violet.CoreStep A k := by
  intro ι ℱ _ L₁ 𝒱 o hM hv ε he
  obtain ⟨C,hC,hf⟩ := Blue.Violet.drift_four
  obtain ⟨ν,hν,δ,R,hs⟩ := slack (by norm_num : (0:ℝ) < 24202) hC (half_pos he)
  obtain ⟨t,ht₀,I,hI,L,hL⟩ := h _ (half_pos he)
  filter_upwards [collect hM hv hk hk' L hν,stations hM hv hk hk' ht₀,basin hM hv (Nat.lt_succ_of_lt hk.2.1) zero_lt_one]
    with j hj huq hb
  filter_upwards [hj,huq,hb,hL] with q hq hq' hb' hc
  have hd := Nat.factorial_pos q
  filter_upwards [hq,hq',hb',(o.tends.eventually_ge_atTop q).filter_mono hv,
    (o.span hd).filter_mono hv,(o.space_tends.eventually (hf q q.factorial hd)).filter_mono hv]
    with x hx hx' hm hn hu ht
  obtain ⟨e,he',hp⟩ := hx
  have hw : rack q ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  let : NeZero (span q.factorial x.modulus) := ⟨hu.ne'⟩
  have hr : (𝔼 b : (ZMod (rack q))ˣ, Blue.Violet.rowWeight q.factorial b^4) ≤ C := by
    have h₀ : wheelRaw q x.modulus = wheelWeight (rack q) x.modulus := raw_eq_weight q _
    have hi : Invariant (rack q) (wheelRaw q x.modulus) := raw_inv hw
    rw [h₀] at hi
    rw [Blue.Violet.rows_four (show rack q ∣ wheel q.factorial from dvd_rfl) hw hi,←h₀]
    exact ht hw
  have ha := hc.transfer hw hr hs hm he' hp hx'
  rw [mul_div_cancel₀ _ two_ne_zero] at ha
  exact ha

theorem Step.done (h : Step A) (ha : 0 ≤ A) (hA : A < 7/8) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    Blue.Violet.sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*Blue.Violet.sides (Nat.log 2 N / 20) KcDev.SingularWheel.S := by
  obtain ⟨k,hk,hk'⟩ := some_depth
  exact Blue.Violet.CoreStep.done (h.core hk hk') ha hA hk' (Nat.lt_succ_of_lt hk.2.1)

end
end
end Linnik2.Parrot.Violet

namespace Linnik2.Weave.Violet
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

section
/- WeaveMacaw -/
variable {I : Type} {L : I → Label} {R t : ℝ}

def Estimate (h : Nat.Coprime 3 Q) (n : ℕ) (L : I → Label) (A ε R : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A*(𝔼 b, Briar.Violet.mass n h b)+ε ∧
    ∀ b, ∀ {J : Type} [Fintype J] (v : J → Fin n → ℝ) (r : J → ℝ), At v r L →
      (∑ y, Briar.Violet.yield4 n h b (v y) * r y) ≤ F b + R * Surplus v r

theorem Estimate.board (s : Shell w Q) (hr : 0 ≤ R) (hc : Estimate s.coprime n L A ε R) :
    Parrot.Violet.Cost L n w A (ε+R*t) t := by
  obtain ⟨F,hF,hc⟩ := hc
  intro J _ v g hg hz
  refine (transfer s v g (fun y i => (hg.box y i).1)).trans ?_
  have he := expect_le_expect (s:=univ) (fun b _ =>
    hc (Arcade.Violet.spot s b) v _ (at_spot hg b))
  simp only [at_column,expect_add_distrib,Arcade.Violet.spot_mean,←mul_expect] at he
  rw [row_total s]
  linarith only [he,hF,mul_le_mul_of_nonneg_left hz hr]

end
section
/- WeaveRate -/
def Rates (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∃ (I : Type) (_ : Fintype I) (L : I → Label),
  ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Shell (rack q) Q),
    Estimate s.coprime q.factorial L A ε R

theorem Rates.step (hc : Rates A) : Parrot.Violet.Step A := by
  intro ε hε
  obtain ⟨R,hR,I,hI,L,hu⟩ := hc _ (half_pos hε)
  let t := ε/2/(R+1)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : ε/2 + R*t ≤ ε := by
    have h₂ : (R+1)*t = ε/2 := by unfold t; field_simp
    linarith only [ht,h₂]
  refine ⟨t,ht,I,hI,L,?_⟩
  filter_upwards [hu] with q hq
  obtain ⟨Q,_,s,hf⟩ := hq
  intro J _ v g ha hz
  exact (hf.board s hR ha hz).trans (add_le_add le_rfl h₁)

theorem Rates.frozen (h : Rates A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 = 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  classical
  obtain ⟨N₀,hN,h⟩ := h.step.done ha hA
  refine ⟨N₀,hN,fun N hn he => ?_⟩
  have hh := h N hn he
  have hp (l : ℕ) : Blue.Violet.panel l =
      ((shifts l).product (shifts l)).filter
        (fun p => p.1 ≠ p.2 ∧ Blue.change p.1 p.2 % 3 = 0) := by
    ext
    rw [Blue.Violet.panel,Finset.mem_filter,Finset.mem_filter]
    rfl
  rw [Blue.Violet.sides,Blue.Violet.sides,hp] at hh
  exact hh

end
end
end Linnik2.Weave.Violet

namespace Linnik2.Mint.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section

section
/- Ydigit -/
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
section
/- Yclock -/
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
end
end Linnik2.Mint.Violet

namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure

section
/- Ydelta ButternutCost -/
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

def signed (e f k : I → ℂ) (z w t : ℂ) :=
  mix e e z z+mix f f w w+mix k k t t + 2*mix e f z w+2*mix f k w t+2*mix k e t z

def delta (x y z : ℝ) := x^2+y^2+z^2+2*(x*y)+2*(y*z)+2*(z*x)

lemma delta_nn (x y z : ℝ) : 0 ≤ delta x y z := by
  unfold delta
  linarith only [sq_nonneg (x+y+z)]

end
end
section
/- ButternutSigned -/
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

def flow (e f k : I → ℂ) (z w t : ℂ) :=
  352 * delta (size z^2) (size w^2) (size t^2) +
  2176 * (𝔼 i, delta (Linden.single z (e i-z)) (Linden.single w (f i-w)) (Linden.single t (k i-t))) +
  4104 * (𝔼 i, 𝔼 j, delta (double z (e i-z) (e j-z)) (double w (f i-w) (f j-w))
      (double t (k i-t) (k j-t))) +
  272 * (𝔼 i, 𝔼 j, 𝔼 l, delta (third z (e i-z) (e j-z) (e l-z))
      (third w (f i-w) (f j-w) (f l-w)) (third t (k i-t) (k j-t) (k l-t)))

lemma signed_eq : signed e f k z w t = flow e f k z w t := by
  unfold signed mix flow delta
  simp only [pow_two,expect_add_distrib,←mul_expect]
  ring

lemma flow_nn : 0 ≤ flow e f k z w t := by
  unfold flow
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (delta_nn _ _ _))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => delta_nn _ _ _))

end
end
section
/- ButternutBlock -/
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

def factor (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  flow (letter n Q r a) (letter n Q (3*r) (lift r a 1)) (letter n Q (3*r) (lift r a 2))
    (oddOrbitLimit r a) (oddOrbitLimit (3*r) (lift r a 1)) (oddOrbitLimit (3*r) (lift r a 2))

def block (n Q : ℕ) [NeZero Q] (r : ℕ) :=
  (∑ a ∈ openNumerators r, factor n Q r a) / (r.totient:ℝ)^2

lemma block_nn (n Q : ℕ) [NeZero Q] (r : ℕ) : 0 ≤ block n Q r :=
  div_nonneg (sum_nonneg fun _ _ => flow_nn) (sq_nonneg _)

end
end
section
/- Yplanes -/
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I] {e f k : I → ℂ} {z w t : ℂ}

def head : Sheet := diff (join (fixed 1) Word.x)
  (fee 2 (join (sq Word.x) (sq Word.y)))
def wing (p q : Sheet) : Sheet :=
  diff (join (fixed 2) p) (join (sq p) (sq q))
def west : Sheet := wing (diff Word.u Word.x) (diff Word.v Word.y)
def east : Sheet := wing (diff (fee (-1) Word.u) Word.x) (diff (fee (-1) Word.v) Word.y)

structure Legal (z : Place) : Prop where
  disk : 0 ≤ bill z rad
  first : 0 ≤ bill z head
  second : 0 ≤ bill z west
  third : 0 ≤ bill z east

lemma legal [Nonempty I] (h : Three e f k z w t) :
    Legal ⟨z.re,z.im,w.re-t.re,w.im-t.im⟩ := by
  have h₁ := congrArg Complex.re h.total
  have h₂ := congrArg Complex.im h.total
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at h₁ h₂
  have ha := h.left.region.ha
  have hb := h.mid.region.ha
  have hc := h.right.region.ha
  simp only [Linden.a,Linden.size_as] at ha hb hc
  constructor
  · rw [bill_rad]
    exact disk h.left h.mid h.right h.ef h.fk h.ke
  · norm_num [head,Word.x,Word.y,bill_diff,bill_join,bill_fee,bill_sq,bill_fixed,bill_digit,spin]
    linarith only [ha]
  · norm_num [west,wing,Word.x,Word.y,Word.u,Word.v,bill_diff,bill_join,bill_sq,bill_fixed,
      bill_digit,spin]
    rw [show w.re-t.re-z.re = 2*w.re by linarith only [h₁],
      show w.im-t.im-z.im = 2*w.im by linarith only [h₂] ]
    linarith only [hb]
  · norm_num [east,wing,Word.x,Word.y,Word.u,Word.v,bill_diff,bill_join,bill_fee,bill_sq,
      bill_fixed,bill_digit,spin]
    rw [show t.re-w.re-z.re = 2*t.re by linarith only [h₁],
      show t.im-w.im-z.im = 2*t.im by linarith only [h₂] ]
    linarith only [hc]

def weight (p q r : Duo α) := face p p p (apply 2 1) + apply 2 (face p q r (-1))
lemma weight_eq [Nonempty I] (he : Linden.Frame e z) (hf : Linden.Frame f w) (ef : angled e f)
    (h : (𝔼 i, e i*f i) = t) :
    weight (twice z) (twice w) (twice t) = 23040*(mix e e z z+2*mix e f z w) := by
  rw [weight,diagonal_amount he,face_amount he hf ef h,scaled]
  norm_num
  ring

def main (p q r : Duo α) := weight p q r + weight q r p + weight r p q
lemma main_eq [Nonempty I] (h : Three e f k z w t) :
    main (twice z) (twice w) (twice t) = 23040 * signed e f k z w t := by
  rw [main,weight_eq h.left h.mid h.ef h.ef',weight_eq h.mid h.right h.fk h.fk',
    weight_eq h.right h.left h.ke h.ke',signed]
  ring

lemma lift_main (z : Place) (p q r : Duo Word) :
    Word.val z (main p q r) = main (Word.vec z p) (Word.vec z q) (Word.vec z r) := by
  simp only [main,weight,face,Word.plus,Word.scale,Word.neg,Word.vpoly,Word.vcov,Word.unit]

end
end
section
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)

def orientation0 : Word := weight (apply 2 Word.x,apply 2 Word.y) (Word.u-Word.x,Word.v-Word.y) (-Word.x-Word.u,-Word.y-Word.v)

def expansion0 : Word :=
  [((0,1,0,1),-130560),
  ((0,1,0,3),-261120),
  ((0,1,2,1),-261120),
  ((0,2,0,0),1175040),
  ((0,2,0,2),2369280),
  ((0,2,0,4),1578240),
  ((0,2,1,0),-522240),
  ((0,2,1,2),-261120),
  ((0,2,2,0),1839360),
  ((0,2,2,2),3156480),
  ((0,2,3,0),-261120),
  ((0,2,4,0),1578240),
  ((0,3,0,1),-4999680),
  ((0,3,0,3),7511040),
  ((0,3,1,1),7895040),
  ((0,3,2,1),7511040),
  ((0,4,0,0),26023680),
  ((0,4,0,2),-25689600),
  ((0,4,0,4),5783040),
  ((0,4,1,0),-8678400),
  ((0,4,1,2),15022080),
  ((0,4,2,0),-145920),
  ((0,4,2,2),11566080),
  ((0,4,3,0),15022080),
  ((0,4,4,0),5783040),
  ((0,5,0,1),22533120),
  ((0,5,0,3),-23132160),
  ((0,5,1,1),-30044160),
  ((0,5,2,1),-23132160),
  ((0,6,0,0),-53395200),
  ((0,6,0,2),34698240),
  ((0,6,1,0),15022080),
  ((0,6,2,0),11566080),
  ((0,7,0,1),-23132160),
  ((0,8,0,0),52047360),
  ((1,0,0,2),-261120),
  ((1,0,0,4),-130560),
  ((1,0,1,0),-130560),
  ((1,0,1,2),-261120),
  ((1,0,2,0),-261120),
  ((1,0,2,2),-261120),
  ((1,0,3,0),-261120),
  ((1,0,4,0),-130560),
  ((1,1,0,1),522240),
  ((1,1,0,3),4208640),
  ((1,1,1,1),1059840),
  ((1,1,2,1),4208640),
  ((1,2,0,0),2350080),
  ((1,2,0,2),-12103680),
  ((1,2,0,4),7511040),
  ((1,2,1,0),-4999680),
  ((1,2,1,2),11719680),
  ((1,2,2,0),3686400),
  ((1,2,2,2),15022080),
  ((1,2,3,0),11719680),
  ((1,2,4,0),7511040),
  ((1,3,0,1),4730880),
  ((1,3,0,3),-30044160),
  ((1,3,1,1),-51087360),
  ((1,3,2,1),-30044160),
  ((1,4,0,0),39052800),
  ((1,4,0,2),30044160),
  ((1,4,1,0),18324480),
  ((1,4,1,2),-23132160),
  ((1,4,2,0),-30044160),
  ((1,4,3,0),-23132160),
  ((1,5,1,1),46264320),
  ((1,6,0,0),-67599360),
  ((1,6,1,0),-23132160),
  ((2,0,0,0),1175040),
  ((2,0,0,2),1839360),
  ((2,0,0,4),2630400),
  ((2,0,1,2),3947520),
  ((2,0,2,0),2369280),
  ((2,0,2,2),5260800),
  ((2,0,3,0),3947520),
  ((2,0,4,0),2630400),
  ((2,1,0,1),-4999680),
  ((2,1,0,3),3302400),
  ((2,1,1,1),-7895040),
  ((2,1,2,1),3302400),
  ((2,2,0,0),52047360),
  ((2,2,0,2),-27939840),
  ((2,2,0,4),11566080),
  ((2,2,1,0),-12625920),
  ((2,2,2,0),-32148480),
  ((2,2,2,2),23132160),
  ((2,2,4,0),11566080),
  ((2,3,0,1),49274880),
  ((2,3,0,3),-46264320),
  ((2,3,2,1),-46264320),
  ((2,4,0,0),-150716160),
  ((2,4,0,2),80962560),
  ((2,4,1,0),45066240),
  ((2,4,2,0),57830400),
  ((2,5,0,1),-69396480),
  ((2,6,0,0),208189440),
  ((3,0,0,0),2350080),
  ((3,0,0,2),-4208640),
  ((3,0,0,4),7511040),
  ((3,0,1,0),-4999680),
  ((3,0,1,2),7511040),
  ((3,0,2,0),-4208640),
  ((3,0,2,2),15022080),
  ((3,0,3,0),7511040),
  ((3,0,4,0),7511040),
  ((3,1,0,1),4730880),
  ((3,1,0,3),-30044160),
  ((3,1,1,1),-42670080),
  ((3,1,2,1),-30044160),
  ((3,2,0,0),78105600),
  ((3,2,0,2),30044160),
  ((3,2,1,0),40857600),
  ((3,2,1,2),-46264320),
  ((3,2,2,0),-30044160),
  ((3,2,3,0),-46264320),
  ((3,3,1,1),92528640),
  ((3,4,0,0),-202798080),
  ((3,4,1,0),-69396480),
  ((4,0,0,0),26023680),
  ((4,0,0,2),-6458880),
  ((4,0,0,4),5783040),
  ((4,0,1,0),-3947520),
  ((4,0,1,2),-15022080),
  ((4,0,2,0),-27793920),
  ((4,0,2,2),11566080),
  ((4,0,3,0),-15022080),
  ((4,0,4,0),5783040),
  ((4,1,0,1),26741760),
  ((4,1,0,3),-23132160),
  ((4,1,1,1),30044160),
  ((4,1,2,1),-23132160),
  ((4,2,0,0),-141246720),
  ((4,2,0,2),57830400),
  ((4,2,1,0),45066240),
  ((4,2,2,0),80962560),
  ((4,3,0,1),-69396480),
  ((4,4,0,0),312284160),
  ((5,0,0,0),39052800),
  ((5,0,1,0),22533120),
  ((5,0,1,2),-23132160),
  ((5,0,3,0),-23132160),
  ((5,1,1,1),46264320),
  ((5,2,0,0),-202798080),
  ((5,2,1,0),-69396480),
  ((6,0,0,0),-43925760),
  ((6,0,0,2),11566080),
  ((6,0,1,0),15022080),
  ((6,0,2,0),34698240),
  ((6,1,0,1),-23132160),
  ((6,2,0,0),208189440),
  ((7,0,0,0),-67599360),
  ((7,0,1,0),-23132160),
  ((8,0,0,0),52047360)]

lemma expand0 (z : Place) : Word.val z orientation0 = Word.val z expansion0 :=
  confirm z orientation0 expansion0 (by decide +kernel)

end
end
section
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)

def orientation1 : Word := weight (Word.u-Word.x,Word.v-Word.y) (-Word.x-Word.u,-Word.y-Word.v) (apply 2 Word.x,apply 2 Word.y)

def expansion1 : Word :=
  [((0,0,0,2),326400),
  ((0,0,0,4),2103360),
  ((0,0,0,6),-1680480),
  ((0,0,0,8),542160),
  ((0,0,1,2),261120),
  ((0,0,1,4),1084800),
  ((0,0,1,6),-469440),
  ((0,0,2,0),326400),
  ((0,0,2,2),4206720),
  ((0,0,2,4),-4909920),
  ((0,0,2,6),2168640),
  ((0,0,3,0),261120),
  ((0,0,3,2),2169600),
  ((0,0,3,4),-1408320),
  ((0,0,4,0),2103360),
  ((0,0,4,2),-4778400),
  ((0,0,4,4),3252960),
  ((0,0,5,0),1084800),
  ((0,0,5,2),-1408320),
  ((0,0,6,0),-1548960),
  ((0,0,6,2),2168640),
  ((0,0,7,0),-469440),
  ((0,0,8,0),542160),
  ((0,1,0,1),-522240),
  ((0,1,0,3),-5783040),
  ((0,1,0,5),4449600),
  ((0,1,0,7),-1445760),
  ((0,1,1,1),-1044480),
  ((0,1,1,3),-8547840),
  ((0,1,1,5),6572160),
  ((0,1,2,1),-5783040),
  ((0,1,2,3),8373120),
  ((0,1,2,5),-4337280),
  ((0,1,3,1),-8547840),
  ((0,1,3,3),13144320),
  ((0,1,4,1),3923520),
  ((0,1,4,3),-4337280),
  ((0,1,5,1),6572160),
  ((0,1,6,1),-1445760),
  ((0,2,0,0),195840),
  ((0,2,0,2),7881600),
  ((0,2,0,4),-6729120),
  ((0,2,0,6),3614400),
  ((0,2,1,0),261120),
  ((0,2,1,2),6508800),
  ((0,2,1,4),-7041600),
  ((0,2,2,0),3676800),
  ((0,2,2,2),-3316800),
  ((0,2,2,4),9397440),
  ((0,2,3,0),2169600),
  ((0,2,3,2),-8449920),
  ((0,2,4,0),-1322400),
  ((0,2,4,2),7951680),
  ((0,2,5,0),-1408320),
  ((0,2,6,0),2168640),
  ((0,3,0,1),-5783040),
  ((0,3,0,3),14832000),
  ((0,3,0,5),-10120320),
  ((0,3,1,1),-1175040),
  ((0,3,1,3),1877760),
  ((0,3,2,1),8373120),
  ((0,3,2,3),-14457600),
  ((0,3,3,1),13144320),
  ((0,3,4,1),-4337280),
  ((0,4,0,0),1581120),
  ((0,4,0,2),-17097120),
  ((0,4,0,4),14819040),
  ((0,4,1,0),1084800),
  ((0,4,1,2),-7041600),
  ((0,4,2,0),2002080),
  ((0,4,2,2),9397440),
  ((0,4,3,0),-1408320),
  ((0,4,4,0),3252960),
  ((0,5,0,1),4449600),
  ((0,5,0,3),-10120320),
  ((0,5,1,1),6572160),
  ((0,5,2,1),-4337280),
  ((0,6,0,0),1775520),
  ((0,6,0,2),3614400),
  ((0,6,1,0),-469440),
  ((0,6,2,0),2168640),
  ((0,7,0,1),-1445760),
  ((0,8,0,0),542160),
  ((1,0,0,4),1019520),
  ((1,0,0,6),-1408320),
  ((1,0,1,0),-522240),
  ((1,0,1,2),-5783040),
  ((1,0,1,4),4186560),
  ((1,0,1,6),-1445760),
  ((1,0,2,0),-1044480),
  ((1,0,2,2),-6508800),
  ((1,0,2,4),2347200),
  ((1,0,3,0),-5783040),
  ((1,0,3,2),7847040),
  ((1,0,3,4),-4337280),
  ((1,0,4,0),-7528320),
  ((1,0,4,2),8919360),
  ((1,0,5,0),3660480),
  ((1,0,5,2),-4337280),
  ((1,0,6,0),5163840),
  ((1,0,7,0),-1445760),
  ((1,1,0,1),522240),
  ((1,1,0,3),4339200),
  ((1,1,0,5),-2816640),
  ((1,1,1,1),8409600),
  ((1,1,1,3),-13443840),
  ((1,1,1,5),2891520),
  ((1,1,2,1),13017600),
  ((1,1,2,3),-16899840),
  ((1,1,3,1),-3974400),
  ((1,1,3,3),5783040),
  ((1,1,4,1),-14083200),
  ((1,1,5,1),2891520),
  ((1,2,0,2),-5986560),
  ((1,2,0,4),8919360),
  ((1,2,1,0),-5783040),
  ((1,2,1,2),25119360),
  ((1,2,1,4),-21686400),
  ((1,2,2,0),-2822400),
  ((1,2,2,2),-15960960),
  ((1,2,3,0),7847040),
  ((1,2,3,2),-26023680),
  ((1,2,4,0),8919360),
  ((1,2,5,0),-4337280),
  ((1,3,0,1),4339200),
  ((1,3,0,3),-9388800),
  ((1,3,1,1),-41091840),
  ((1,3,1,3),40481280),
  ((1,3,2,1),-16899840),
  ((1,3,3,1),5783040),
  ((1,4,0,0),-2666880),
  ((1,4,0,2),8919360),
  ((1,4,1,0),4186560),
  ((1,4,1,2),-21686400),
  ((1,4,2,0),2347200),
  ((1,4,3,0),-4337280),
  ((1,5,0,1),-2816640),
  ((1,5,1,1),2891520),
  ((1,6,0,0),-1408320),
  ((1,6,1,0),-1445760),
  ((2,0,0,0),195840),
  ((2,0,0,2),3676800),
  ((2,0,0,4),-401760),
  ((2,0,0,6),2168640),
  ((2,0,1,0),783360),
  ((2,0,1,2),6508800),
  ((2,0,1,4),-4224960),
  ((2,0,2,0),7881600),
  ((2,0,2,2),-8840640),
  ((2,0,2,4),7951680),
  ((2,0,3,0),10848000),
  ((2,0,3,2),-14083200),
  ((2,0,4,0),-3704160),
  ((2,0,4,2),9397440),
  ((2,0,5,0),-9858240),
  ((2,0,6,0),3614400),
  ((2,1,0,1),-5783040),
  ((2,1,0,3),8373120),
  ((2,1,0,5),-4337280),
  ((2,1,1,1),-9853440),
  ((2,1,1,3),39432960),
  ((2,1,2,1),23541120),
  ((2,1,2,3),-26023680),
  ((2,1,3,1),5633280),
  ((2,1,4,1),-21686400),
  ((2,2,0,0),3162240),
  ((2,2,0,2),-12333120),
  ((2,2,0,4),9397440),
  ((2,2,1,0),6508800),
  ((2,2,1,2),-25349760),
  ((2,2,2,0),-15752640),
  ((2,2,2,2),70842240),
  ((2,2,3,0),-14083200),
  ((2,2,4,0),9397440),
  ((2,3,0,1),8373120),
  ((2,3,0,3),-14457600),
  ((2,3,1,1),39432960),
  ((2,3,2,1),-26023680),
  ((2,4,0,0),6510240),
  ((2,4,0,2),9397440),
  ((2,4,1,0),-4224960),
  ((2,4,2,0),7951680),
  ((2,5,0,1),-4337280),
  ((2,6,0,0),2168640),
  ((3,0,0,2),-1647360),
  ((3,0,0,4),-4224960),
  ((3,0,1,0),-5783040),
  ((3,0,1,2),7847040),
  ((3,0,1,4),-4337280),
  ((3,0,2,0),-7161600),
  ((3,0,2,2),17838720),
  ((3,0,3,0),12201600),
  ((3,0,3,2),-14457600),
  ((3,0,4,0),10797120),
  ((3,0,5,0),-10120320),
  ((3,1,0,1),4339200),
  ((3,1,0,3),-5633280),
  ((3,1,1,1),-40039680),
  ((3,1,1,3),5783040),
  ((3,1,2,1),-28166400),
  ((3,1,3,1),40481280),
  ((3,2,0,0),-5333760),
  ((3,2,0,2),4694400),
  ((3,2,1,0),7847040),
  ((3,2,1,2),-26023680),
  ((3,2,2,0),17838720),
  ((3,2,3,0),-14457600),
  ((3,3,0,1),-5633280),
  ((3,3,1,1),5783040),
  ((3,4,0,0),-4224960),
  ((3,4,1,0),-4337280),
  ((4,0,0,0),1581120),
  ((4,0,0,2),4237920),
  ((4,0,0,4),3252960),
  ((4,0,1,0),5424000),
  ((4,0,1,2),-7041600),
  ((4,0,2,0),-17228640),
  ((4,0,2,2),9397440),
  ((4,0,3,0),-16430400),
  ((4,0,4,0),14819040),
  ((4,1,0,1),3923520),
  ((4,1,0,3),-4337280),
  ((4,1,1,1),32860800),
  ((4,1,2,1),-21686400),
  ((4,2,0,0),7693920),
  ((4,2,0,2),7951680),
  ((4,2,1,0),-7041600),
  ((4,2,2,0),9397440),
  ((4,3,0,1),-4337280),
  ((4,4,0,0),3252960),
  ((5,0,0,0),-2666880),
  ((5,0,0,2),-4224960),
  ((5,0,1,0),3660480),
  ((5,0,1,2),-4337280),
  ((5,0,2,0),15491520),
  ((5,0,3,0),-10120320),
  ((5,1,0,1),-2816640),
  ((5,1,1,1),2891520),
  ((5,2,0,0),-4224960),
  ((5,2,1,0),-4337280),
  ((6,0,0,0),2959200),
  ((6,0,0,2),2168640),
  ((6,0,1,0),-3286080),
  ((6,0,2,0),3614400),
  ((6,1,0,1),-1445760),
  ((6,2,0,0),2168640),
  ((7,0,0,0),-1408320),
  ((7,0,1,0),-1445760),
  ((8,0,0,0),542160)]

lemma expand1 (z : Place) : Word.val z orientation1 = Word.val z expansion1 :=
  confirm z orientation1 expansion1 (by decide +kernel)

end
end
section
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)

def orientation2 : Word := weight (-Word.x-Word.u,-Word.y-Word.v) (apply 2 Word.x,apply 2 Word.y) (Word.u-Word.x,Word.v-Word.y)

def expansion2 : Word :=
  [((0,0,0,2),261120),
  ((0,0,0,4),1445760),
  ((0,0,0,6),-741600),
  ((0,0,0,8),180720),
  ((0,0,1,2),-261120),
  ((0,0,1,4),-1084800),
  ((0,0,1,6),469440),
  ((0,0,2,0),261120),
  ((0,0,2,2),2891520),
  ((0,0,2,4),-2093280),
  ((0,0,2,6),722880),
  ((0,0,3,0),-261120),
  ((0,0,3,2),-2169600),
  ((0,0,3,4),1408320),
  ((0,0,4,0),1445760),
  ((0,0,4,2),-1961760),
  ((0,0,4,4),1084320),
  ((0,0,5,0),-1084800),
  ((0,0,5,2),1408320),
  ((0,0,6,0),-610080),
  ((0,0,6,2),722880),
  ((0,0,7,0),469440),
  ((0,0,8,0),180720),
  ((0,1,0,1),652800),
  ((0,1,0,3),6044160),
  ((0,1,0,5),-4449600),
  ((0,1,0,7),1445760),
  ((0,1,1,1),-522240),
  ((0,1,1,3),-4339200),
  ((0,1,1,5),2816640),
  ((0,1,2,1),6044160),
  ((0,1,2,3),-8373120),
  ((0,1,2,5),4337280),
  ((0,1,3,1),-4339200),
  ((0,1,3,3),5633280),
  ((0,1,4,1),-3923520),
  ((0,1,4,3),4337280),
  ((0,1,5,1),2816640),
  ((0,1,6,1),1445760),
  ((0,2,0,0),391680),
  ((0,2,0,2),11043840),
  ((0,2,0,4),-9545760),
  ((0,2,0,6),5060160),
  ((0,2,1,0),261120),
  ((0,2,1,2),-6247680),
  ((0,2,1,4),7041600),
  ((0,2,2,0),4730880),
  ((0,2,2,2),-9403200),
  ((0,2,2,4),10843200),
  ((0,2,3,0),-1908480),
  ((0,2,3,2),8449920),
  ((0,2,4,0),-383520),
  ((0,2,4,2),6505920),
  ((0,2,5,0),1408320),
  ((0,2,6,0),722880),
  ((0,3,0,1),10782720),
  ((0,3,0,3),-22343040),
  ((0,3,0,5),10120320),
  ((0,3,1,1),3555840),
  ((0,3,1,3),9388800),
  ((0,3,2,1),-15884160),
  ((0,3,2,3),14457600),
  ((0,3,3,1),5633280),
  ((0,3,4,1),4337280),
  ((0,4,0,0),4337280),
  ((0,4,0,2),-36813600),
  ((0,4,0,4),18433440),
  ((0,4,1,0),7593600),
  ((0,4,1,2),-7980480),
  ((0,4,2,0),-2239200),
  ((0,4,2,2),22409280),
  ((0,4,3,0),-13613760),
  ((0,4,4,0),6867360),
  ((0,5,0,1),-26982720),
  ((0,5,0,3),33252480),
  ((0,5,1,1),-27227520),
  ((0,5,2,1),27469440),
  ((0,6,0,0),-6674400),
  ((0,6,0,2),39758400),
  ((0,6,1,0),-14552640),
  ((0,6,2,0),12288960),
  ((0,7,0,1),24577920),
  ((0,8,0,0),5963760),
  ((1,0,0,2),-522240),
  ((1,0,0,4),-1215360),
  ((1,0,0,6),469440),
  ((1,0,1,0),652800),
  ((1,0,1,2),6044160),
  ((1,0,1,4),-4186560),
  ((1,0,1,6),1445760),
  ((1,0,2,0),-1044480),
  ((1,0,2,2),-6769920),
  ((1,0,2,4),4224960),
  ((1,0,3,0),6044160),
  ((1,0,3,2),-7847040),
  ((1,0,3,4),4337280),
  ((1,0,4,0),-5554560),
  ((1,0,4,2),7041600),
  ((1,0,5,0),-3660480),
  ((1,0,5,2),4337280),
  ((1,0,6,0),3286080),
  ((1,0,7,0),1445760),
  ((1,1,0,1),-1044480),
  ((1,1,0,3),-8547840),
  ((1,1,0,5),2816640),
  ((1,1,1,1),12625920),
  ((1,1,1,3),-16746240),
  ((1,1,1,5),8674560),
  ((1,1,2,1),-17226240),
  ((1,1,2,3),16899840),
  ((1,1,3,1),-15694080),
  ((1,1,3,3),17349120),
  ((1,1,4,1),14083200),
  ((1,1,5,1),8674560),
  ((1,2,0,2),-18612480),
  ((1,2,0,4),14552640),
  ((1,2,1,0),10782720),
  ((1,2,1,2),-36839040),
  ((1,2,1,4),21686400),
  ((1,2,2,0),-2822400),
  ((1,2,2,2),40371840),
  ((1,2,3,0),-19566720),
  ((1,2,3,2),26023680),
  ((1,2,4,0),14552640),
  ((1,2,5,0),4337280),
  ((1,3,0,1),-9070080),
  ((1,3,0,3),39432960),
  ((1,3,1,1),-67833600),
  ((1,3,1,3),28915200),
  ((1,3,2,1),46944000),
  ((1,3,3,1),17349120),
  ((1,4,0,0),3254400),
  ((1,4,0,2),37085760),
  ((1,4,1,0),-22511040),
  ((1,4,1,2),44818560),
  ((1,4,2,0),-25819200),
  ((1,4,3,0),27469440),
  ((1,5,0,1),2816640),
  ((1,5,1,1),54938880),
  ((1,6,0,0),-7041600),
  ((1,6,1,0),24577920),
  ((2,0,0,0),391680),
  ((2,0,0,2),4730880),
  ((2,0,0,4),537120),
  ((2,0,0,6),722880),
  ((2,0,1,0),-783360),
  ((2,0,1,2),-10456320),
  ((2,0,1,4),4224960),
  ((2,0,2,0),11043840),
  ((2,0,2,2),-6509760),
  ((2,0,2,4),6505920),
  ((2,0,3,0),-14795520),
  ((2,0,3,2),14083200),
  ((2,0,4,0),-6520800),
  ((2,0,4,2),10843200),
  ((2,0,5,0),9858240),
  ((2,0,6,0),5060160),
  ((2,1,0,1),10782720),
  ((2,1,0,3),-11675520),
  ((2,1,0,5),4337280),
  ((2,1,1,1),-20912640),
  ((2,1,1,3),16899840),
  ((2,1,2,1),-26843520),
  ((2,1,2,3),26023680),
  ((2,1,3,1),28166400),
  ((2,1,4,1),21686400),
  ((2,2,0,0),8674560),
  ((2,2,0,2),-40499520),
  ((2,2,0,4),22409280),
  ((2,2,1,0),6117120),
  ((2,2,1,2),25349760),
  ((2,2,2,0),-43919040),
  ((2,2,2,2),62167680),
  ((2,2,3,0),14083200),
  ((2,2,4,0),22409280),
  ((2,3,0,1),-57648000),
  ((2,3,0,3),60721920),
  ((2,3,1,1),16899840),
  ((2,3,2,1),72288000),
  ((2,4,0,0),-18839520),
  ((2,4,0,2),91805760),
  ((2,4,1,0),-40841280),
  ((2,4,2,0),64336320),
  ((2,5,0,1),73733760),
  ((2,6,0,0),23855040),
  ((3,0,0,2),-6378240),
  ((3,0,0,4),8919360),
  ((3,0,1,0),10782720),
  ((3,0,1,2),-15358080),
  ((3,0,1,4),4337280),
  ((3,0,2,0),-15056640),
  ((3,0,2,2),29105280),
  ((3,0,3,0),-19712640),
  ((3,0,3,2),14457600),
  ((3,0,4,0),23941440),
  ((3,0,5,0),10120320),
  ((3,1,0,1),-9070080),
  ((3,1,0,3),35677440),
  ((3,1,1,1),-58364160),
  ((3,1,1,3),17349120),
  ((3,1,2,1),58210560),
  ((3,1,3,1),28915200),
  ((3,2,0,0),6508800),
  ((3,2,0,2),38494080),
  ((3,2,1,0),-48704640),
  ((3,2,1,2),72288000),
  ((3,2,2,0),-15960960),
  ((3,2,3,0),60721920),
  ((3,3,0,1),5633280),
  ((3,3,1,1),109877760),
  ((3,4,0,0),-21124800),
  ((3,4,1,0),73733760),
  ((4,0,0,0),4337280),
  ((4,0,0,2),-8420640),
  ((4,0,0,4),6867360),
  ((4,0,1,0),-1476480),
  ((4,0,1,2),22063680),
  ((4,0,2,0),-36945120),
  ((4,0,2,2),22409280),
  ((4,0,3,0),31452480),
  ((4,0,4,0),18433440),
  ((4,1,0,1),-30665280),
  ((4,1,0,3),27469440),
  ((4,1,1,1),44127360),
  ((4,1,2,1),44818560),
  ((4,2,0,0),-17655840),
  ((4,2,0,2),64336320),
  ((4,2,1,0),-38024640),
  ((4,2,2,0),91805760),
  ((4,3,0,1),73733760),
  ((4,4,0,0),35782560),
  ((5,0,0,0),3254400),
  ((5,0,0,2),1408320),
  ((5,0,1,0),-26193600),
  ((5,0,1,2),27469440),
  ((5,0,2,0),9858240),
  ((5,0,3,0),33252480),
  ((5,1,0,1),2816640),
  ((5,1,1,1),54938880),
  ((5,2,0,0),-21124800),
  ((5,2,1,0),73733760),
  ((6,0,0,0),-5490720),
  ((6,0,0,2),12288960),
  ((6,0,1,0),-11736000),
  ((6,0,2,0),39758400),
  ((6,1,0,1),24577920),
  ((6,2,0,0),23855040),
  ((7,0,0,0),-7041600),
  ((7,0,1,0),24577920),
  ((8,0,0,0),5963760)]

lemma expand2 (z : Place) : Word.val z orientation2 = Word.val z expansion2 :=
  confirm z orientation2 expansion2 (by decide +kernel)

end
end
end Linnik2.Butternut.Violet
