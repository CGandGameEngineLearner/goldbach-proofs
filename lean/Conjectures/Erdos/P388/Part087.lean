import Conjectures.Erdos.P388.Part062
import Conjectures.Erdos.P388.Part066
import Conjectures.Erdos.P388.Part068
import Conjectures.Erdos.P388.Part069
import Conjectures.Erdos.P388.Part071
import Conjectures.Erdos.P388.Part081
import Conjectures.Erdos.P388.Part083
import Conjectures.Erdos.P388.Part085
import Conjectures.Erdos.P388.Part086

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

-- Runs.HighLabelsLifts
section FileHighLabelsLifts
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Filter Final

structure Lifts (P : Plan U γ) (x k y l : ℕ) (M ω η : ℝ)
    (s : ℕ) (S : Finset ℕ) : Prop where
  widths : ∀ p ∈ S, ∀ i, 2*P.widths k l i < p
  norm : ‖P.f x k y l M ω‖ ≤ exp (η*M)
  height : ∀ p ∈ S, ∀ z : Col (P.Digits x k y l M ω) → ℤ, ∀ i,
      |((P.table k l).lift (p^s) z i : ℝ)|+1 ≤ exp (P.axisWeights x k y l M ω i * (η*M))

variable {α η : ℝ} {p s : ℕ} {S : Finset ℕ}

theorem Frame.axis_prime_log (h : Frame P x k y l M ω E) (i : Bool)
    (hk : 0 < k) (hα : 0 < α)
    (hp : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M) :
    3*log (↑(p^s:ℕ):ℝ) ≤ axisCost x y M i * (α*M) := by
  have ht : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤
      α * ((max k l:ℕ) * log (endpoints x y i)) := hp.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower_axis_log i) hα.le)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (hk.trans_le (le_max_left k l)) : (0:ℝ)<_)
  refine ht.trans_eq ?_
  unfold axisCost
  rw [← mul_assoc (log _ / M),mul_right_comm _ α,div_mul_cancel₀ _ h.mass.ne']
  ring

theorem Frame.short_lift (h : Frame P x k y l M ω E)
    (hα : 0 < α) (ha : 1 ≤ α*M) (hs : 0 < s) (hp : 2*max k l < p)
    (hlog : (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M)
    (ht : ‖(P.table k l).t‖ ≤ exp (α*M)) :
    SmallLift (P.table k l) (axisCost x y M) (p^s) (α*M) := by
  have hv := Nat.le_self_pow hs.ne' p
  have hk := h.kpos
  have hw (i) : 3*log (↑(p^s:ℕ):ℝ) ≤ axisCost x y M i * (α*M) :=
    h.axis_prime_log i hk hα hlog
  refine ⟨by omega,?_,ha,?_,hw,ht⟩
  · intro i
    cases i
    · change 2*k ≤ p^s; omega
    · change 2*l ≤ p^s; omega
  · have hu := (hw false).trans <| mul_le_of_le_one_left (zero_le_one.trans ha) (h.axis false).2
    linarith

theorem Frame.lifts (h : Frame P x k y l M ω E)
    (hα : 0 < α) (hle : α ≤ η) (hω : (5*P.labelCap ω + 3)*α ≤ ω*η)
    (ha : 1 ≤ α*M) (hs : 0 < s) (hbig : ∀ p ∈ S, 2*max k l < p)
    (hlog : ∀ p ∈ S, (max k l:ℕ) * (3*log (↑(p^s:ℕ):ℝ)) ≤ (α*U⁻¹)*M)
    (ht : ‖(P.table k l).t‖ ≤ exp (α*M))
    (hf : ‖P.f x k y l M ω‖ ≤ exp (η*M)) :
    P.Lifts x k y l M ω η s S := by
  refine ⟨?_,hf,?_⟩
  · intro p hp i
    have hl := hbig p hp
    have hw := P.widths_le k l i
    cases i
    · change P.widths k l false ≤ k at hw; omega
    · change P.widths k l true ≤ l at hw; omega
  · intro p hp
    exact (h.short_lift hα ha hs (hbig p hp) (hlog p hp) ht).height h.label_bound
      (mul_le_mul_of_nonneg_right hle h.mass.le)
      (by rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right hω h.mass.le)

theorem Lifts.tiny (h : P.Lifts x k y l M ω η s S)
    (hf : Frame P x k y l M ω E) (hη : 0 ≤ η) (hp : p ∈ S)
    (z : Col (P.Digits x k y l M ω) → ℤ) (i : Col (P.Digits x k y l M ω)) :
    |((P.table k l).lift (p^s) z i : ℝ)| ≤ exp (η*M) :=
  le_trans (le_add_of_nonneg_right zero_le_one)
    ((h.height p hp z i).trans <| exp_le_exp.mpr <|
      mul_le_of_le_one_left (mul_nonneg hη hf.mass.le) (hf.weights_le i))

end Consecutive.Elim.Plan
end
end
end FileHighLabelsLifts

-- Runs.HighLabelsAsymptotic
section FileHighLabelsAsymptotic
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

open Real Filter Final

variable {x k y l : ℕ → ℕ} {M : ℕ → ℝ} {η B : ℝ}

theorem lifts_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    (hω : 0 < ω) (hη : 0 < η) (hB : 0 < B) {s : ℕ} (hs' : 0 < s) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∀ S : Finset ℕ, (∀ p ∈ S, M n < p ∧ (p:ℝ) ≤ B*M n) →
        P.Lifts (x n) (k n) (y n) (l n) (M n) ω η s S := by
  let C := 5*P.labelCap ω+3
  have hC : 0 < C := by
    unfold C
    linarith only [P.labelCap_one ω]
  let α := min η (ω*η/C)
  have hα : 0 < α := lt_min hη (div_pos (mul_pos hω hη) hC)
  have hαω : (5*P.labelCap ω+3)*α ≤ ω*η := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ..)
  have hαU := mul_pos hα (inv_pos.mpr P.U_pos)
  filter_upwards [hs.prime_log_small s hB hαU, hs.small_const 2 1 zero_lt_one,
    (hs.mass_large.const_mul_atTop hα).eventually (eventually_ge_atTop 1),
    P.leading_eventually hs hα, P.multiplier_eventually hs ω hη] with n hl hk hM ht hf
  intro E h S hS
  rw [one_mul,mul_comm] at hk
  refine h.lifts hα (min_le_left ..) hαω hM hs' ?_ ?_ ht (hf E h)
  · intro p hp
    exact_mod_cast hk.trans (hS p hp).1
  · intro p hp
    exact hl p (Nat.cast_pos.mp (h.mass.trans (hS p hp).1)) (hS p hp).2

theorem axis_eventually (P : Plan U γ) (hs : PairShape x k y l M)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∀ E, Frame P (x n) (k n) (y n) (l n) (M n) ω E →
      ∀ i, axisCost (x n) (y n) (M n) i ≤ K⁻¹ := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hs.fst).eventually
      (eventually_ge_atTop (K*U)),
    (tendsto_natCast_atTop_atTop.comp hs.snd).eventually
      (eventually_ge_atTop (K*U))] with n hk hl
  intro E h i
  have hu : ((P.table (k n) (l n)).k i:ℝ) * axisCost (x n) (y n) (M n) i ≤ U :=
    by cases i; exact h.upperX'; exact h.upperY'
  have hc : K*U ≤ ((P.table (k n) (l n)).k i:ℝ) := by cases i; exact hk; exact hl
  have hr := (mul_le_mul_of_nonneg_right hc (h.axis i).1.le).trans hu
  rw [mul_right_comm] at hr
  rw [← one_div, le_div_iff₀ hK, mul_comm]
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact hr) P.U_pos

end Consecutive.Elim.Plan
end
end
end FileHighLabelsAsymptotic

-- Runs.HighLabelsEmbed
section FileHighLabelsEmbed
section
noncomputable section
namespace Consecutive.Elim.Plan

open HighLabels Detect Real Ratio MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {U γ M ω E : ℝ} {x k y l : ℕ} {P : Plan U γ}

abbrev maxDigits (P : Plan U γ) (ω : ℝ) : Entry (Index P.L P.J) → ℕ :=
  fun _ => P.lenCap ω

theorem Frame.card_le (h : Frame P x k y l M ω E) :
    Fintype.card (Col (P.Digits x k y l M ω)) ≤ Fintype.card (Col (P.maxDigits ω)) := by
  rw [card_col,card_col]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => h.len_bound i) _

def Frame.embed (h : Frame P x k y l M ω E) :
    Col (P.Digits x k y l M ω) ↪ Col (P.maxDigits ω) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le h.card_le)

theorem Frame.target_small {H K : ℝ} (h : Frame P x k y l M ω E)
    {z} (F : P.Labels x k y l M ω z)
    (hH : M ≤ H) (hK : 0 < K)
    (hc : ∀ i, axisCost x y M i ≤ K⁻¹) (hw : ω ≤ K⁻¹) :
    ∀ l i, |(z l i : ℝ)| ≤ exp (2*H/K) := by
  have h1 : (M+E) ≤ 2*H := by linarith only [h.tilt_le,hH]
  have hb (w : ℝ) (hwu : w ≤ K⁻¹) : w*(M+E) ≤ 2*H/K := by
    rw [div_eq_mul_inv, mul_comm (2*H)]
    exact mul_le_mul hwu h1 (add_nonneg h.mass.le h.tilt) (inv_nonneg.mpr hK.le)
  apply F.target_small h.digits.le h.mass.le h.tilt_log _ (fun i => hb _ (hc i)) (hb _ hw)
  intro r i
  simpa only [node,Int.cast_add] using h.axes _ (offset_bound (P.widths k l) r) i

end Consecutive.Elim.Plan
end
end
end FileHighLabelsEmbed

-- Runs.DecodeMoving
section FileDecodeMoving
section
noncomputable section

namespace Consecutive.HighLabels

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Consecutive.WittGrid Consecutive.Detect Consecutive.Final
open Consecutive.Decode Consecutive.IntegerProbe
open Consecutive.IntegerProxy Consecutive.Price.Readout
open NumberField Filter

variable {Q : ProbeParameters} [Fintype Q.Target] [DecidableEq Q.Target]
  {m b T j A k l N C₀ W₀ B B' L J e k₀ θ d : ℕ}
  {len : Entry (Index L J) → ℕ}
  {c : Bool → ℝ} {v : Entry (Index L J) → ℝ}
  {δ U γ Δ g δ₀ ω rs qs R G ρ b₀ : ℝ}
  {X h : Bool → ℕ} {u : Q.Target → Bool → ℤ} {x : Q.Target → Col len → ℤ}

theorem Supply.certified (K : Type) [Field K]
    (sp : Supply δ m A b C₀ W₀ e k₀)
    (ha : Admissible δ U γ Δ g δ₀ ω rs qs R G A b W₀ e k₀ k l N B B' len c v)
    (F : Family (grid L J k l b B B' (movingLeading e k l N)) len d X u θ x)
    (S : Finset ℕ) (s : ℕ)
    (idx : Q.I → Option ↥S) (hstar : idx Q.star = none) (hs' : Q.s = m+1)
    (hc : movingCap A e C₀ W₀ δ U G R + 3 ≤ Q.σ.Cstar) (hr : Q.σ.rho ≤ ρ/2)
    (hd : 0 < d) (ht : ∀ t, eval (node X u t) (movingLeading e k l N) ≠ 0)
    (hw : ∀ i, 0 < weights len c ω i) (hw' : ∀ i, weights len c ω i ≤ 1)
    (hu : Function.Injective u) (hb : ∀ t i, |u t i| ≤ (h i : ℤ))
    (hs : spanCost (weights len c ω) axis (boxes X h) ≤ b₀)
    (pl : Plan (Γ Δ e k l N c) g (movingCap A e C₀ W₀ δ U G R) b₀ ρ)
    (hT : 1 ≤ ρ*T) (hsize : Fintype.card (Col len) ≤ T) (hj : j = ⌊ρ*T⌋₊) :
    let H := movingCap A e C₀ W₀ δ U G R
    let I := sets hw (Γ Δ e k l N c) g H T
    let q := mZero len b (movingLeading e k l N)
    let z := points (grid L J k l b B B' (movingLeading e k l N)) x S s
    let y (i : Q.I × Q.Target) := z (idx i.1,i.2)
    Certified T (Rank.Moving.ordinary (P := Q) K j T I q y) (intPoints K y) := by
  intro H I q z y
  let rows (i : Q.I × Q.Target) (a : Bool) := Decode.probe j I (factor q T j) (y i) a
  apply certified_of_integer (P := Q) (z := y) (S := rows) K hs' hc hr
  filter_upwards [sp.eventually_decode ha F S s hd ht hw hw' hu hb hs pl hT hsize hj] with p h
  intro inst
  exact SimCert.pull (@h inst) (fun i : Q.I × Q.Target => (idx i.1,i.2))
    (Prod.mk Q.star) (by intro i; exact Prod.ext hstar rfl)

end Consecutive.HighLabels
end
end
end FileDecodeMoving

-- Runs.LabelHighPanel
section FileLabelHighPanel
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.HighLabels

variable {ι Λ K : Type} {len : Entry ι → ℕ} {a : Data ι}
  {d θ s : ℕ} {X : Bool → ℕ} {u : Λ → Bool → ℤ}
  {x : Λ → HighLabels.Col len → ℤ} {h : Bool → ℕ} {S : Finset ℕ}

abbrev Others (len : Entry ι → ℕ) := Option ((e : Entry ι) × Fin (len e))

def highPair (len : Entry ι → ℕ) : Pair (HighLabels.Col len) (Others len) where
  i := axis false
  j := axis true
  e := ⟨Sum.inr,Sum.inr_injective⟩
  ne := by simp [axis]
  hi := by simp [axis,Set.mem_range]
  hj := by simp [axis,Set.mem_range]
  cover := by
    rintro ((_ | _) | r)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨r,rfl⟩)

def axisMap (d s : ℕ) (i : Option (↥S)) (t : ℤ) :=
  match i with
  | none => t
  | some ℓ => multiple (ℓ.val^s) d t

lemma point_axis (F : Family a len d X u θ x) (i : Option (↥S)) (t : Λ) (b : Bool) :
    points a x S s (i,t) (axis b) = axisMap d s i (x t (axis b)) := by
  cases i with
  | none => rfl
  | some ℓ =>
    change multiple (ℓ.val^s) (readAll (x t) divSlot) (x t (axis b)) = _
    rw [F.divisor]
    rfl

lemma axis_injective (F : Family a len d X u θ x)
    (hu : Function.Injective u) (hb : ∀ t b, |u t b| ≤ (h b : ℤ))
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d ∧ ∀ b, 2 * h b < ℓ)
    (hs : 0 < s) (i : Option (↥S)) :
    Function.Injective (fun t b => points a x S s (i,t) (axis b)) := by
  have axes := F.axes hu hb
  intro r t hr
  apply axes.unique
  funext b
  cases i with
  | none => exact congrFun hr b
  | some ℓ =>
    obtain ⟨hp,hd,hw⟩ := hP ℓ.val ℓ.property
    apply (boxes_small (X := X) hw).inj b (axes.range r b) (axes.range t b)
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    have hx : a.lift (ℓ.val^s) (x r) (axis b) =
        a.lift (ℓ.val^s) (x t) (axis b) := congrFun hr b
    exact (F.lift_congr_one hp hd hs r _).trans
      (hx.symm ▸ (F.lift_congr_one hp hd hs t _).symm)

theorem highPanel (K : Type) [Field K] [CharZero K] (F : Family a len d X u θ x)
    (hu : Function.Injective u) (hb : ∀ t b, |u t b| ≤ (h b : ℤ))
    (hP : ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ d ∧ ∀ b, 2 * h b < ℓ)
    (hs : 0 < s) (i : Option (↥S)) :
    (highPair len).Panel (fun t b => (points a x S s (i,t) b : K))
      (2*h false+1) (2*h true+1) := by
  let f : ℤ → K := fun z => (axisMap d s i z : K)
  have mem (b : Bool) (t : Λ) :
      (points a x S s (i,t) (axis b) : K) ∈ (boxes X h b).image f := by
    rw [point_axis F]
    exact Finset.mem_image_of_mem f ((F.axes hu hb).range t b)
  refine ⟨⟨(boxes X h false).image f, (boxes X h true).image f, mem false, mem true,
    Finset.card_image_le.trans_eq (boxes_card _),Finset.card_image_le.trans_eq (boxes_card _)⟩,?_⟩
  intro r t hr
  apply axis_injective F hu hb hP hs i
  funext b
  cases b
  · exact Int.cast_injective (α := K) (congrArg Prod.fst hr)
  · exact Int.cast_injective (α := K) (congrArg Prod.snd hr)

end Consecutive.Label
end
end
end FileLabelHighPanel

-- Runs.LabelFrame
section FileLabelFrame
section
noncomputable section

namespace Consecutive.Label

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical
open Real (log)

open Consecutive.HighLabels Consecutive.Elim Consecutive.Elim.Plan
open Consecutive.IntegerProxy.PrimeTransport

variable {U γ M ω E H : ℝ} {x k y l : ℕ} {P : Plan U γ} {S : Finset ℕ}
  {z : Rectangle (P.widths k l) → HighLabels.Col (P.Digits x k y l M ω) → ℤ}
  {R : Tuning (HighLabels.Col (P.Digits x k y l M ω))}

theorem frame_panel (K : Type) [Field K] [CharZero K] (F : P.Labels x k y l M ω z)
    (b : R.Band H S) (hd : ∀ ℓ ∈ S, ¬ ℓ ∣ gcdNat x k y l)
    (hw : ∀ ℓ ∈ S, ∀ i, 2 * P.widths k l i < ℓ) :
    ∀ i, (highPair (P.Digits x k y l M ω)).Panel
      (Price.Grid.points (P := b.params (Rectangle (P.widths k l))) K
        (points (P.table k l) z S R.s) i)
      (2 * P.widths k l false + 1) (2 * P.widths k l true + 1) :=
  highPanel K F (offset_injective _) (offset_bound _)
    (fun ℓ hℓ => ⟨b.prime _ hℓ,hd ℓ hℓ,hw ℓ hℓ⟩) (by have := R.s_lo; omega)

def floorWeight (P : Plan U γ) (ω : ℝ) := min ω (U⁻¹ / P.H)

theorem cost_one {H : ℕ} (hH : 0 < H) {w : ℝ} (hw : 0 ≤ w)
    (h : U⁻¹ ≤ k * w) :
    U⁻¹ / H ≤ ↑(2*(k/H)+1 : ℕ)*w := by
  rw [div_le_iff₀ (by positivity),mul_right_comm,←Nat.cast_mul]
  have hl : k < (k/H+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hl.le.trans (Nat.mul_le_mul_right _ (by omega)))) hw)

theorem frame_weight (h : Frame P x k y l M ω E) :
    let p := highPair (P.Digits x k y l M ω)
    let w := weights (P.Digits x k y l M ω) (axisCost x y M) ω
    let m := 2 * P.widths k l false + 1
    let n := 2 * P.widths k l true + 1
    0 < floorWeight P ω ∧ floorWeight P ω ≤ m * w p.i ∧
    floorWeight P ω ≤ n * w p.j ∧ (∀ z, floorWeight P ω ≤ w (p.e z)) ∧
    m * w p.i + n * w p.j ≤ 6 * U := by
  intro p w m n
  refine ⟨lt_min h.digits (div_pos (inv_pos.mpr P.U_pos) (Nat.cast_pos.mpr P.grid_pos)),
    (min_le_right ..).trans (cost_one P.grid_pos (h.axis false).1.le h.lowerX),
    (min_le_right ..).trans (cost_one P.grid_pos (h.axis true).1.le h.lowerY),
    fun _ => min_le_left .., ?_⟩
  have hs := h.axes_cost
  rw [IntegerProbe.spanCost, boxes_card, boxes_card] at hs
  exact hs

theorem frame_card (P : Plan U γ) (k l : ℕ) :
    (2 * P.widths k l false + 1)*(2 * P.widths k l true + 1) =
    Fintype.card (Rectangle (P.widths k l)) := by
  simp [Rectangle]

end Consecutive.Label
end
end
end FileLabelFrame
