import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxNormal
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxSmall

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: use mixed tests for both large and small characteristics.
-/

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

structure BiRegion (P : Finset ℂ) (C H N δ x : ℝ) : Prop extends Regular P C H where
  one : 1 ≤ C
  cap : H ≤ P.card
  space : big δ x ≤ H
  many : big δ x ≤ N
  law : ∃ A B : Finset ℂ, P = A ∪ B ∧ Disjoint A B ∧ A.card = B.card ∧
    CrossLaw P (crossEdges A B) H N (2 * exp (0.001*x) * exp (0.001*x)^2)
    (Local.scale P C / exp (0.7*x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_stage_choice (hd : 0 < δ) (hj : 100 ≤ j) :
    ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∃ Ω, BiStage P Ω C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
        (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)) := by
  have hs : ∀ᶠ x in atTop, exp (j*x)^2 * 1024 * exp (0.7*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ x in atTop, 4 * exp (0.001*x) * exp (j*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hr : ∀ᶠ x in atTop, exp (0.7*x)^110 ≤ exp (j*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (0.001*x) ≤ exp (0.7*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hs,ht,hr,hl,
    grows (show (0:ℝ) < 0.7 by norm_num) 1024, grows (show (0:ℝ) < 0.001 by norm_num) 4096,
    big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
    (Rate.pow (Rate.power 0.7) 100).subpower hd]
    with x hs ht hr hl hy hq hk hj' hu P C H N h
  have h₁ := big_one (δ/2) x
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans hk
  obtain ⟨A,B,he,hd',hb,hlaw⟩ := h.law
  refine ⟨crossEdges A B,h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
    (h₂.trans h.space).trans h.cap,hu.trans h.space,⟨A,B,he,hd',hb,rfl⟩,hlaw⟩
  apply le_trans _ (hk.trans h.many)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hj' (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_stage_choice_normal (hd : 0 < δ) (hj : 100 ≤ j) :
    ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∃ Ω, BiStage P Ω C H (4*exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
        (big (δ/2) x) (exp (0.001*x)/2) (exp ((2*j+10)*x)) := by
  have hs : ∀ᶠ x in atTop, exp (j*x)^2 * 1024 * exp (0.7*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ x in atTop, 4 * (4*exp (0.001*x)) * exp (j*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hr : ∀ᶠ x in atTop, exp (0.7*x)^110 ≤ exp (j*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, 4*exp (0.001*x) ≤ exp (0.7*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hs,ht,hr,hl,
    grows (show (0:ℝ) < 0.7 by norm_num) 1024, grows (show (0:ℝ) < 0.001 by norm_num) 4096,
    big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
    (Rate.pow (Rate.power 0.7) 100).subpower hd]
    with x hs ht hr hl hy hq hk hj' hu P C H N h
  have h₁ := big_one (δ/2) x
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans hk
  obtain ⟨A,B,he,hd',hb,hlaw⟩ := h.law
  refine ⟨crossEdges A B,h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
    (h₂.trans h.space).trans h.cap,hu.trans h.space,⟨A,B,he,hd',hb,rfl⟩,?_⟩
  · apply le_trans _ (hk.trans h.many)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hj' (by linarith)
  · rw [show 2*(4*exp (0.001*x))*(exp (0.001*x)/2)^2 =
        2*exp (0.001*x)*exp (0.001*x)^2 by ring]
    exact hlaw

end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_all_normal (hd : 0 < δ) (hj : 100 ≤ j) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∀ {F}, Realization P F → ∀ (I : Finset (Place F.K)), (I.card : ℝ) ≤ N →
      (∀ i ∈ I, exp (A*x) ≤ (prime i : ℝ)) →
      ∃ U axes, ((P \ U).card:ℝ) ≤ 192 * P.card / exp (0.001*x) ∧
        Normalized P U I id axes (exp (j*x)) := by
  let z := 2*j+10
  let b := 5000*z
  have hz : 0 < z := by unfold z; linarith
  refine ⟨50*b, by unfold b z; linarith, ?_⟩
  filter_upwards [bi_stage_choice_normal hd hj,space_choice hd hz (le_refl b) 1 1,
    grows (show (0:ℝ) < 0.001 by norm_num) 4096] with x hs hr hR P C H N h F r I hi hp
  obtain ⟨k,m,hr⟩ := hr
  obtain ⟨Ω,ha⟩ := hs h
  obtain ⟨U,axes,hl,hu⟩ := bi_normalize_places (ps := id) ha hr.toReserves (by linarith) r hi
    (fun i hi => by rw [pow_scale]; norm_num; exact hp i hi)
  exact ⟨U,axes,(le_div_iff₀ (exp_pos _)).mpr (by linarith only [hl]),hu⟩

end Erdos89.Growth

end
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.bi_area :
    ∀ᶠ x in atTop, 1000 * Small.overhead n * exp (η*x) ≤ exp ((2*η)*x) ∧
      exp ((2*η)*x) ^ 4 ≤ exp (0.001*x) ∧
      3 * (4 * (1024 * exp ((2*η)*x)^2)) ^ (l+1) ≤ exp (0.001*x) := by
  have he := h.saving
  have hb := h.budget
  have hp : 1 ≤ l := h.start
  have hl : (1:ℝ) ≤ l := by exact_mod_cast hp
  repeat' apply Eventually.and
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    nlinarith
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.bi_space (hd : 0 < δ) :
    ∀ᶠ x in atTop, (exp (A*x) + 1)*(100*x^3) ≤ big (δ/4) x ∧
      exp (100*x^3*(A*x)) ≤ big (δ/4) x ∧
      (big (δ/4) x)^(n+1) * (big (δ/4) x)^(2*n) ≤ big δ x ∧
      ((exp (0.7*x)^64)^17)^4 ≤ big δ x ∧
      (exp (t*x)^1024)^80 ≤ big δ x ∧ (exp (t*x)^1024)^40 ≤ big δ x ∧
      exp (A*x)^n * exp (t*x)^8 ≤ big δ x ∧
      32 * exp ((2*η)*x) < big δ x := by
  repeat' apply Eventually.and
  · apply Rate.subpower
    · (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
    · positivity
  · simp only [big,exp_le_exp]
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · simp_rw [← pow_add]
    exact big_pow (by linarith) _
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · filter_upwards [((Rate.const 33).mul (Rate.power (2*η))).subpower hd] with x hx
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)) hx
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.bi_schedule (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), Set.InjOn prime (I : Set (Place F.K)) →
      (∀ i ∈ I, exp (γ*x) ≤ (prime i:ℝ)) → (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∃ Ω k m, Small.BiSchedule P Ω I (F := F) id C H (exp (0.001*x)) (exp (0.7*x))
        (exp (100*x)) N (big (δ/2) x) (exp (0.001*x)) (exp (210*x))
        (big (δ/4) x) (exp (1260000*x)) (exp ((2*η)*x)) (exp (η*x)) (exp (t*x)) k m n l := by
  have st := bi_stage_choice hd (le_refl 100)
  rw [show (2:ℝ)*100+10 = 210 by norm_num] at st
  have ht : 0 < t := by linarith [h.base]
  have hA : 0 ≤ A := by linarith [h.high]
  filter_upwards [st,space_choice hd (show (0:ℝ) < 210 by norm_num)
      (show (5000:ℝ)*210 ≤ 1260000 by norm_num) A n,
    h.limits,h.bi_area,h.bi_space hd,grows (show (0:ℝ) < 0.7 by norm_num) (Small.overhead n),
    grows h.saving 16,grows ht 1024,big_ge (show 0 < δ/4 by positivity) (n+1),
    eventually_ge_atTop (0:ℝ)] with x hs hr hl ha hd' hy hv ht' hb hx P C H N hP F hf I ip hlo hhi
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hl
  obtain ⟨h₅,h₆,h₇⟩ := ha
  obtain ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := hd'
  obtain ⟨k,m,hr⟩ := hr
  have he : 1 ≤ exp (A*x) := one_le_exp_iff.mpr (mul_nonneg hA hx)
  have hz := hP.space.trans hP.cap
  obtain ⟨Ω,hs'⟩ := hs hP
  have hi : (I.card:ℝ) ≤ big (δ/4) x := by
    apply le_trans (Small.small_size (Levels.multiplicity I) (by positivity) hhi (exp_pos _).le)
    exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) h₈
  refine ⟨Ω,k,m,⟨⟨hs',ip,fun i h => ?_,fun _ ho hc => hr.joint (ps := id) he hhi ho hc⟩,
    ⟨hi,hb,h₁₀.trans hP.many,h₅,hv,h₆⟩,
    ⟨hs'.base,hy,h.length,h.start,h₁₁.trans hP.space,?_⟩,
    ⟨⟨hP.toRegular,hP.one,ht',h₁₂.trans hz,h₁₃.trans hP.space⟩,?_,?_,h₃,h₄⟩,
    h₁₅.trans_le hz,h₇⟩⟩
  · exact (norm_estimate (ps := id) hf hA hx hhi i h).trans h₉
  · intro D ho hc
    exact h₁.trans (Levels.prod_lower id (exp_pos _).le hlo ho hc)
  · intro D ho hc
    exact (Levels.prod_upper id he hhi ho hc).trans h₂
  · intro D ho hc
    exact (mul_le_mul_of_nonneg_right (Levels.prod_upper id he hhi ho hc)
      (by positivity)).trans (h₁₄.trans hP.space)
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.bi_orders (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ {E w r}, Small.PairUpper P E w r → 0 ≤ w → exp ((n*A+η)*x) ≤ r →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I E
        (exp ((-η/2)*x) * w * P.card^2) (exp ((2*γ)*x)) := by
  filter_upwards [h.bi_schedule hd,h.limits,h.rates,eventually_ge_atTop (0:ℝ)]
    with x hs hl hb hx P C H N hP F hF hf E w r p hw hr I hi i X
  have hA : 0 ≤ A := by linarith [h.high]
  have he := h.saving
  have hv : exp (η*x) ≤ r := le_trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx)) hr
  have ht : exp (A*x)^n ≤ r := by
    rw [pow_scale]
    exact le_trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) hx)) hr
  have h₁ := hl.2.2.2.2
  rw [← log_exp (A*x)] at h₁
  have ho := Levels.layered (X := X) (G := I) (exp_pos (γ*x)).le
    (fun O hO ip lo => by
      have up : ∀ i ∈ O, (prime i:ℝ) ≤ exp (A*x) := fun i h => hi _ (hO h)
      obtain ⟨Ω,k,m,c⟩ := hs hP hf O ip lo up
      exact Levels.bi_from_schedule c hF p hv ht (one_le_exp_iff.mpr (mul_nonneg hA hx))
        up (exp_pos _) h₁ X)
  apply Levels.fixed_mono ho
  · calc
      _ = (Module.finrank ℚ F.K:ℝ) * (7 / exp (η*x)) * w * P.card^2 := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans hb.1
  · apply le_trans _ hb.2
    gcongr

omit h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_all_small (hd : 0 < δ) (hA : 1 ≤ A) (hg : 0 < γ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x in atTop, ∀ {P C H N}, BiRegion P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I P.offDiag
        (exp ((-e)*x) * P.card^2) (exp ((2*γ)*x)) := by
  obtain ⟨η,t,l,n,h⟩ := exponents hA hg
  refine ⟨η/2,half_pos h.saving,?_⟩
  filter_upwards [h.bi_orders hd] with x hs P C H N hP F hF hf I hi i X
  simpa only [neg_div,mul_one] using
    hs hP hF hf (Small.plain P (exp_pos _)) zero_le_one le_rfl I hi X
end Erdos89.Growth

end
