import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Rational.ProbesDigits
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Conjectures.Erdos.P388.Part009
import Conjectures.Erdos.P388.Part081
import Conjectures.Erdos.P388.Part083
import Conjectures.Erdos.P388.Part084

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ProjNorm
section FileProjNorm
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.Detect Consecutive.Elim Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι : Type} {A k l N b : ℕ}

theorem directionForm_norm (ν : Direction A k l) :
    ‖directionForm ν‖ ≤ 2 * (A:ℝ) := by
  have hn (a : ℤ) (i : Bool) :
      ‖(C a * X i : MvPolynomial Bool ℤ)‖ ≤ (a.natAbs : ℝ) := by
    refine (norm_mul_le ..).trans ?_
    rw [norm_C, norm_X, mul_one, Int.norm_eq_abs]
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  refine (norm_add_le ..).trans ?_
  rw [two_mul]
  exact add_le_add ((hn _ _).trans (Nat.cast_le.mpr ν.property.1))
    ((hn _ _).trans (Nat.cast_le.mpr ν.property.2.1))

theorem leading_degrees (A k l N : ℕ) :
    (∑ ν : Direction A k l, lengths N ν) ≤ Direction.cap A * N * max k l := by
  refine le_trans (Finset.sum_le_sum
    (fun ν _ => Nat.mul_le_mul_left N (Direction.length_le_max ν))) ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Direction.card_le)

theorem movingLeading_norm (hA : 0 < A) :
    ‖movingLeading A k l N‖ ≤
      (2 * (A:ℝ) + N * (max k l : ℕ)) ^ (Direction.cap A * N * max k l) := by
  have hb : 1 ≤ 2 * (A:ℝ) + N * (max k l : ℕ) :=
    le_add_of_le_of_nonneg (by have := Nat.one_le_cast (α:=ℝ) |>.mpr hA; linarith)
      (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hb (leading_degrees A k l N))
  rw [← Finset.prod_pow_eq_pow_sum]
  unfold movingLeading formProduct
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro ν _
  let cap := 2 * (A:ℝ) + N * (max k l : ℕ)
  rw [show cap ^ lengths N ν = ∏ _ ∈ Finset.range (lengths N ν), cap by simp]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro i hi
  refine (norm_add_le ..).trans (add_le_add (directionForm_norm ν) ?_)
  rw [norm_C, Int.norm_eq_abs, Int.cast_add, Int.cast_one, Int.cast_natCast,
    abs_of_nonneg (by positivity), add_comm]
  exact_mod_cast (Finset.mem_range.mp hi).trans_le
    (Nat.mul_le_mul_left N (Direction.length_le_max ν))

theorem readPoly_norm (len : Entry ι → ℕ) (i : Entry ι) :
    ‖readPoly len i‖ ≤ (len i : ℝ) := by
  exact OAI.NumberTheory.ABC.Rational.Probes.Digits.norm_le radix (digit (len:=len) i)

theorem mZero_norm (len : Entry ι → ℕ) (hA : 0 < A) :
    ‖mZero len b (movingLeading A k l N)‖ ≤
      (len divSlot : ℝ)^b * (2 * (A:ℝ) + N * (max k l : ℕ)) ^
        (Direction.cap A * N * max k l) := by
  refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
  · exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (readPoly_norm _ _) _)
  · exact (norm_rename_le _ _).trans (movingLeading_norm hA)

end Consecutive.HighLabels
end
end
end FileProjNorm

-- Runs.ProjSmall
section FileProjSmall
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.Detect Consecutive.Elim Consecutive.Final Real Filter
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι : Type}

theorem mZero_exp {A k l N b : ℕ} (len : Entry ι → ℕ) (hA : 0 < A)
    (hlen : 0 < len divSlot) (hle : 2*A+N ≤ max k l) :
    let u := (↑(max k l) : ℝ)
    ‖mZero len b (movingLeading A k l N)‖ ≤
      exp (b * log (len divSlot) + 2 * Direction.cap A * N * (u * log u)) := by
  let v := max k l
  have h1 : 1 ≤ v := by unfold v; omega
  have h2 : (2*A+N) * v ≤ v ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hle
  have h3 : 2*A + N*v ≤ v^2 := by
    rw [add_mul] at h2
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h1) _).trans h2
  have hu : (0:ℝ) < v := Nat.cast_pos.mpr h1
  have hv : 2 * (A:ℝ) + N * v ≤ (v:ℝ)^2 := by exact_mod_cast h3
  dsimp only
  refine (mZero_norm len hA).trans ?_
  rw [exp_add, exp_nat_mul, exp_log (Nat.cast_pos.mpr hlen)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hv (Direction.cap A * N * v)).trans ?_
  change ((v:ℝ)^2)^(Direction.cap A * N * v) ≤
    exp (2 * Direction.cap A * N * ((v:ℝ) * log v))
  rw [show 2 * (Direction.cap A : ℝ) * N * ((v:ℝ) * log v) =
      ↑(Direction.cap A * N * v : ℕ) * (2 * log v) by push_cast; ring,
    exp_nat_mul, ← Nat.cast_ofNat (n:=2) (R:=ℝ), exp_nat_mul, exp_log hu]

theorem mZero_small {x k y l : ℕ → ℕ} {M : ℕ → ℝ} (hs : PairShape x k y l M)
    {A : ℕ} (N b : ℕ) (len : Entry ι → ℕ) (hA : 0 < A)
    (hlen : 0 < len divSlot) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖mZero len b (movingLeading A (k n) (l n) N)‖ ≤ exp (ε * M n) := by
  let C : ℝ := 2 * Direction.cap A * N
  have hC : 0 ≤ C := by unfold C; positivity
  let d := (b:ℝ) * log (len divSlot)
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (Nat.one_le_cast.mpr hlen))
  filter_upwards [hs.max_tendsto.eventually (eventually_ge_atTop (2*A+N)),
    hs.small_const d (ε/2) (by positivity), hs.small (ε/2/(C+1)) (by positivity)]
    with n hn hd' hs'
  refine (mZero_exp len hA hlen hn).trans (exp_le_exp.mpr ?_)
  have h1 : 1 ≤ (↑(max (k n) (l n)) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  rw [mul_one, mul_comm] at h2
  rw [div_mul_eq_mul_div] at hs'
  have h3 := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hs'
  have h4 := mul_nonneg (zero_le_one.trans h1) (log_nonneg h1)
  change d + C * _ ≤ _
  linarith only [h2, hd', h3, h4]

end Consecutive.HighLabels
end
end
end FileProjSmall

-- Runs.HighLabelsCenters
section FileHighLabelsCenters
section
noncomputable section
namespace Consecutive.HighLabels

open MvPolynomial WittGrid WittGrid.Five

variable {ι : Type}

variable {Λ : Type} {L J k l b B B' e N θ d : ℕ}
  {len : Entry (Index L J) → ℕ} {x : Λ → Col len → ℤ}
  {X : Bool → ℕ} {u : Λ → Bool → ℤ}

theorem Family.centers
    (F : Family (grid L J k l b B B' (Detect.movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ) (hd : 0 < d)
    (ht : ∀ z, eval (node X u z) (Detect.movingLeading e k l N) ≠ 0) :
    IntegerCenters k l b B B' e N len
      (group (grid L J k l b B B' (Detect.movingLeading e k l N)) x S s) x := by
  refine ⟨fun i => Or.inl ⟨i,rfl⟩, F.group_valid S s, F.hit hd ht,
    ⟨u,fun i => X i,fun j => ⟨F.shift j false,F.shift j true⟩,?_⟩⟩
  intro i j
  rw [F.coords]
  rfl

theorem Family.moving {t : MvPolynomial Bool ℤ} {K : Type} [Field K]
    {p m : ℕ} [Fact p.Prime] [CharP K p]
    (F : Family (grid L J k l b B B' t) len d X u θ x)
    (S : Finset ℕ) (s : ℕ) (hd : 0 < d)
    (ht : ∀ z, eval (node X u z) t ≠ 0)
    (hp : ∀ z, (eval (x z) (mZero len b t)).natAbs < p) :
    Detect.MovingLabels k l b B B' (axis false) (axis true) (fivePoly len)
      (Detect.liftPoly K t) (remPoly K len) (quoPoly K len)
      (witt p m K '' group (grid L J k l b B B' t) x S s) (fun z => witt p m K (x z)) := by
  refine movingLabels (fun z => Or.inl ⟨z,rfl⟩) (F.group_valid S s) (F.hit hd ht)
    hp u (fun i => X i) (fun z => ⟨F.shift z false,F.shift z true⟩) ?_
  intro i j
  rw [F.coords]
  rfl

end Consecutive.HighLabels
end
end
end FileHighLabelsCenters

-- Runs.HighLabelsFrame
section FileHighLabelsFrame
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

abbrev Digits (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  P.len (dNorm x k y l M) (P.τ x k y l M) ω

abbrev Labels (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ)
    (z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ) :=
  Family (P.table k l) (P.Digits x k y l M ω) (gcdNat x k y l) (endpoints x y)
    (offset (P.widths k l)) (HighLabels.base ω M) z

abbrev f (P : Plan U γ) (x k y l : ℕ) (M ω : ℝ) :=
  mZero (P.Digits x k y l M ω) P.b (movingLeading P.e k l P.N)

theorem node_eq (u : Bool → ℤ) :
    (fun i => (endpoints x y i:ℤ)+u i) = Direction.point x y + u := by
  funext i
  cases i <;> rfl

theorem eval_node (P : Plan U γ) (r : Rectangle (P.widths k l)) :
    eval (node (endpoints x y) (offset (P.widths k l)) r) (P.table k l).t =
      P.shifted x k y l (offset (P.widths k l) r) := by
  rw [shifted,← node_eq]
  rfl

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

theorem grid_pos (i : Bool) : 0 < (P.table k l).k i := by
  cases i
  · exact h.kpos
  · exact h.lpos

theorem size_grid (i : Bool) : 3 * (P.table k l).k i + 1 ≤ endpoints x y i := by
  cases i
  · exact h.sizeX
  · exact h.sizeY

theorem log_grid (i : Bool) : ((P.table k l).k i:ℝ)*log (endpoints x y i) ≤ U*M := by
  cases i
  · exact h.upperX
  · exact h.upperY

theorem not_zero (j : Rectangle (P.widths k l)) :
    eval (node (endpoints x y) (offset (P.widths k l)) j) (P.table k l).t ≠ 0 := by
  rw [eval_node]
  exact (h.targets _ (offset_bound _ j)).2.2.1

theorem exists_labels : ∃ z, P.Labels x k y l M ω z := by
  let d := dNorm x k y l M
  let t := P.τ x k y l M
  let R := P.slotHeight d t
  have hd : 0 ≤ d := P.gain.le.trans h.div_low
  have hR := P.slot_nonneg hd h.leading.1
  have hq : ∀ i, P.b*R divSlot + 2*((P.L:ℝ)+P.J)*P.g ≤ R (quoSlot i) :=
    fun _ => P.R₀_quo h.div_high
  have ht : log (gcdNat x k y l) ≤ R divSlot*M := by
    change _ ≤ log (gcdNat x k y l) / M * M
    rw [div_mul_cancel₀ _ h.mass.ne']
  refine exists_grid_family (R:=R) h.digits h.mass hR (P.gcdNat_dvd x k y l) ht
    h.grid_pos h.size_grid (fun j i => (offset_bound _ j i).trans
      (Int.ofNat_le.mpr (P.widths_le k l i))) h.log_grid (fun _ => P.R₀_aux)
        P.saving.le h.xb h.yb hq h.not_zero ?_
  intro r _
  change |(eval (node (endpoints x y) (offset (P.widths k l)) r) (P.table k l).t:ℝ)| ≤ _
  rw [eval_node]
  exact (h.targets _ (offset_bound _ r)).2.2.2.1

variable {z : Rectangle (P.widths k l) → Col (P.Digits x k y l M ω) → ℤ}
  (F : P.Labels x k y l M ω z)

include F

theorem integer_centers (S : Finset ℕ) (s : ℕ) :
    IntegerCenters k l P.b (k/P.D) (l/P.D) P.e P.N (P.Digits x k y l M ω)
      (group (P.table k l) z S s) z :=
  F.centers S s (gcdNat_pos ..) h.not_zero

theorem target_height (r : Rectangle (P.widths k l)) (i : Col (P.Digits x k y l M ω)) :
    |(z r i:ℝ)|+1 ≤ exp (weights (P.Digits x k y l M ω) (axisCost x y M) ω i * (M+E)) := by
  apply F.target_height h.digits.le h.mass.le h.tilt_log _ r i
  intro r i
  simpa only [node,Int.cast_add] using h.axes _ (offset_bound (P.widths k l) r) i

omit h in
theorem multiplier (r : Rectangle (P.widths k l)) :
    eval (z r) (P.f x k y l M ω) =
      (gcdNat x k y l:ℤ)^P.b * P.shifted x k y l (offset (P.widths k l) r) := by
  have hv := F.mZero_eq r
  rw [eval_node] at hv
  exact hv

theorem common_dvd (r : Rectangle (P.widths k l)) :
    |P.shared x k y l| ∣ eval (z r) (P.f x k y l M ω) := by
  rw [multiplier F]
  have hd := (h.targets _ (offset_bound _ r)).1
  rcases le_total 0 (P.shared x k y l) with h1 | h1
  · rw [abs_of_nonneg h1]; exact hd
  · rw [abs_of_nonpos h1,neg_dvd]; exact hd

end Frame

end Consecutive.Elim.Plan
end
end
end FileHighLabelsFrame

-- Runs.HighLabelsFrameBound
section FileHighLabelsFrameBound
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

def labelCap (P : Plan U γ) (ω : ℝ) :=
  max 1 (max U (max (P.b + ((P.L:ℝ)+P.J)*P.g) (max P.G (P.lenCap ω:ℝ))))

lemma labelCap_one (P : Plan U γ) (ω : ℝ) : 1 ≤ P.labelCap ω := le_max_left ..

namespace Frame

variable (h : Frame P x k y l M ω E)
include h

theorem table_weight_bound (i : Index P.L P.J) :
    ((P.table k l).b:ℝ) +
      (P.table k l).e i false * axisCost x y M false +
      (P.table k l).e i true * axisCost x y M true ≤
        P.b + ((P.L:ℝ)+P.J)*P.g := by
  have hi : (i.1.val:ℝ) ≤ P.L := Nat.cast_le.mpr (Nat.le_of_lt_succ i.1.isLt)
  have hj : (i.2.val:ℝ) ≤ P.J := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2.isLt)
  have hx := (mul_le_mul_of_nonneg_left h.budget.xb (Nat.cast_nonneg i.1.val)).trans
    (mul_le_mul_of_nonneg_right hi P.saving.le)
  have hy := (mul_le_mul_of_nonneg_left h.budget.yb (Nat.cast_nonneg i.2.val)).trans
    (mul_le_mul_of_nonneg_right hj P.saving.le)
  simp only [table,grid,exponent,Bool.false_eq_true,↓reduceIte,Nat.cast_mul]
  linarith only [hx,hy]

theorem label_bound :
    Bound (P.table k l) (P.Digits x k y l M ω) (axisCost x y M) (P.labelCap ω) := by
  refine ⟨P.labelCap_one _, h.grid_pos, fun i => (h.axis i).1, ?_,?_,?_,?_⟩
  · intro i
    refine le_trans (b:=U) ?_ (le_max_of_le_right (le_max_left ..))
    cases i
    · exact h.upperX'
    · exact h.upperY'
  · exact fun i => (h.table_weight_bound i).trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  · exact (leading_deg (fun i => (h.axis i).1.le)).mono (h.τ_upper.trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left ..))))
  · exact fun i => (Nat.cast_le.mpr (h.len_bound i)).trans <|
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))

theorem shared_pos : 0 < |P.shared x k y l| :=
  abs_pos.mpr (h.targets (fun _ => 0) (by simp)).2.1

theorem shared_mass :
    (P.Δ x k y l M + P.τ x k y l M - P.g)*M ≤ log |((|P.shared x k y l|:ℤ):ℝ)| := by
  rw [Int.cast_abs, abs_abs, log_abs]
  exact (h.targets (fun _ => 0) (by simp)).2.2.2.2

theorem weights_pos : ∀ i, 0 < weights (P.Digits x k y l M ω) (axisCost x y M) ω i :=
  HighLabels.weights_pos (fun i => (h.axis i).1) h.digits

theorem weights_le : ∀ i, weights (P.Digits x k y l M ω) (axisCost x y M) ω i ≤ 1 :=
  HighLabels.weights_le (fun i => (h.axis i).2) h.width_cost.2.2

theorem axes_cost :
    IntegerProbe.spanCost (weights (P.Digits x k y l M ω) (axisCost x y M) ω)
      HighLabels.axis (boxes (endpoints x y) (P.widths k l)) ≤ 6*U := by
  rw [spanCost_boxes]
  have hx := mul_le_mul_of_nonneg_right
    (show (P.widths k l false:ℝ) ≤ k from Nat.cast_le.mpr (P.widths_le k l false))
    (h.axis false).1.le
  have hy := mul_le_mul_of_nonneg_right
    (show (P.widths k l true:ℝ) ≤ l from Nat.cast_le.mpr (P.widths_le k l true))
    (h.axis true).1.le
  linarith only [hx,hy,h.upperX',h.upperY',(h.axis false).2,(h.axis true).2,P.size]

theorem gcd_log_le : log (gcdNat x k y l) ≤ (U+1)*M := (div_le_iff₀ h.mass).mp h.div_high

theorem lower_axis_log (i : Bool) : U⁻¹*M ≤ (max k l:ℕ)*log (endpoints x y i) := by
  have h1 : U⁻¹ ≤ ((P.table k l).k i:ℝ) * (log (endpoints x y i) / M) := by
    cases i
    · exact h.lowerX
    · exact h.lowerY
  rw [← mul_div_assoc, le_div_iff₀ h.mass] at h1
  have hx : 1 ≤ (endpoints x y i : ℝ) := Nat.one_le_cast.mpr (by have := h.size_grid i; omega)
  refine h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (log_nonneg hx))
  cases i
  · exact le_max_left ..
  · exact le_max_right ..

end Frame

end Consecutive.Elim.Plan
end
end
end FileHighLabelsFrameBound
