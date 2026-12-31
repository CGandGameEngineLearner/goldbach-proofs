import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossPassingDensity

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.BandInduction.
The scene carries the two colors through restriction, counting and field generation.
The lower bound for retained cross pairs uses a smaller fringe error.
-/

/- BandInduction -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem logs_below (I : Finset (Place F.K)) (h : ∀ p ∈ I, log (prime p) ≤ Z) :
    ∑ p ∈ I, log (prime p) ≤ (F.degree:ℝ) * (log 4 * exp Z) := by
  let S := (⌊exp Z⌋₊).primesLE
  have ht : ∀ p ∈ I, prime p ∈ S := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor ((log_le_iff_le_exp (Counting.rat_pos _)).mp (h _ hp)),natPrime _⟩
  have hb := mul_le_mul_of_nonneg_left
    (Chebyshev.theta_le_log4_mul_x (exp_pos Z).le) (Nat.cast_nonneg (α := ℝ) F.degree)
  rw [Chebyshev.theta_eq_sum_primesLE,Finset.mul_sum] at hb
  refine le_trans ?_ hb
  rw [← sum_fiberwise_of_maps_to' ht (fun p : ℕ => log (p:ℝ))]
  refine sum_le_sum fun n hn => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Levels.multiplicity I n)
    (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hn).2.one_lt.le))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_band (I : Finset (Place F.K)) (hy : 0 ≤ Y)
    (h : ∀ p ∈ I, Y ≤ log (prime p) ∧ Z-1 ≤ log (prime p) ∧ log (prime p) ≤ Z) :
    ∑ p ∈ I, Y * chance p ≤ (F.degree:ℝ) * log 4 * exp 1 := by
  have ht := logs_below I (fun _ hp => (h _ hp).2.2)
  apply le_of_mul_le_mul_right _ (exp_pos (Z-1))
  rw [Finset.sum_mul,mul_assoc ((F.degree:ℝ)*log 4),← exp_add,add_sub_cancel,
    mul_assoc]
  refine le_trans (sum_le_sum ?_) ht
  intro p hp
  have hx := (exp_le_exp.mpr (h p hp).2.1).trans_eq (exp_log (Counting.rat_pos _))
  rw [mul_assoc,chance]
  refine le_trans (mul_le_of_le_one_right hy ?_) (h _ hp).1
  exact inv_mul_le_one_of_le₀ (hx.trans (Counting.rat_size p)) (primeSize_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem narrow_interval (I : Finset (Place F.K)) (hy : 0 ≤ Y) (ht : 0 ≤ T)
    (h : ∀ p ∈ I, Y ≤ log (prime p) ∧ Z-T ≤ log (prime p) ∧ log (prime p) ≤ Z) :
    Y * volume I ≤ (T+1) * ((F.degree:ℝ)*log 4*exp 1) := by
  let idx := fun p : Place F.K => ⌊Z - log (prime p)⌋₊
  have hh : I.image idx ⊆ range (⌊T⌋₊+1) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(h p hp).2.1])))
  have ha : ((I.image idx).card:ℝ) ≤ T+1 := by
    refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le ht) le_rfl
  rw [volume,Finset.mul_sum]
  refine sum_group ha (by positivity) ?_
  intro j _ J hj he
  refine one_band J (Z := Z-j) hy ?_
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := h _ (hj hp)
  rw [← he _ hp]
  unfold idx
  exact ⟨h₁,by linarith [Nat.lt_floor_add_one (Z - log (prime p))],
    by linarith [Nat.floor_le (sub_nonneg.mpr h₃)]⟩

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def frontier (b a X : ℝ) := exp (b*X) - exp (a*X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def highEnd (sh : CrossScene P F b X) (p : Place F.K) :=
  Late sh p ∧ edge b X < log (prime p) ∧ (prime p:ℝ) ≤ cutoff 0.07 X P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fringe (sh : CrossScene P F b X) :=
  (belowLog F.K (exp (b*X))).filter (highEnd sh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_fringe :
    p₀ ∈ fringe s₀ ↔ highEnd s₀ p₀ := by
  rw [fringe,mem_filter,belowLog_iff,and_iff_right_iff_imp]
  exact fun h => (log_le_log (Counting.rat_pos _) (h.2.2.trans (cutoff_le ..))).trans s₀.log_up

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fringe_range (sh : CrossScene P F b X) : RangeSet sh (fringe sh) :=
  ⟨fun _ hp => (mem_fringe.mp hp).1,fun _ hp => belowLog_iff.mp (mem_filter.mp hp).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_volume (ha : 0 ≤ a) (hl : a < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (J : Finset (Place F.K)), J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
        volume J ≤ exp ((a-b+0.00005)*X) := by
  have ht : ∀ᶠ X : ℝ in atTop, 2 * exp (a*X) ≤ exp (b*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals exact hl
  have hh : ∀ᶠ X : ℝ in atTop,
      4*log 4*exp 1 * exp (0.00001*X) ≤ exp (0.00005*X) := by with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ht,hh] with X ht hh P F sh J hj h
  have hx := sh.xp
  have hy : exp (b*X)/2 ≤ frontier b a X := by unfold frontier; linarith
  have hk := narrow_interval J (by positivity : 0 ≤ exp (b*X)/2) (exp_pos (a*X)).le
    (Z := exp (b*X)) (fun _ hp => ⟨hy.trans (h _ hp),h _ hp,(fringe_range sh).upper _ (hj hp)⟩)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < exp (b*X)/2)
  have hl : exp (b*X)/2 * exp ((a-b+0.00005)*X) = exp (a*X)*exp (0.00005*X)/2 := by
    rw [div_mul_eq_mul_div,← exp_add,← exp_add];ring_nf
  rw [hl]
  refine hk.trans ?_
  have hu : exp (a*X)+1 ≤ 2*exp (a*X) := by linarith [one_le_exp_iff.mpr (mul_nonneg ha hx)]
  have hd := mul_le_mul hu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right sh.deg (by positivity : 0 ≤ log 4)) (exp_pos 1).le)
    (by positivity) (by positivity)
  exact hd.trans (by linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (a*X)).le])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tally (F : StableField) (J : Finset (Place F.K)) (D : Finset Segment) :=
  ∑ s ∈ D, ((markedAt F J s).card:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tally_mono (h : D ⊆ E) : tally F I D ≤ tally F I E :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tally_split (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment)
    (p : Place F.K → Prop) :
    tally F I D = tally F (I.filter p) D + tally F (I.filter (fun l => ¬p l)) D := by
  unfold tally markedAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_comm,filter_comm (fun l => ¬p l),← Nat.cast_add,card_filter_add_card_filter_not]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RangeSet.union (h : RangeSet s₀ I) (g : RangeSet s₀ J) : RangeSet s₀ (I ∪ J) := by
  refine ⟨?_,?_⟩
  · intro p hp; exact (mem_union.mp hp).elim (h.late _) (g.late _)
  intro p hp; exact (mem_union.mp hp).elim (h.upper _) (g.upper _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mixed_samples (hd : 1 ≤ d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Windowed sh I → J ⊆ fringe sh →
      (∀ p ∈ I, log (prime p) ≤ exp (d*X)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (d+0.0003) X) →
      Samples sh I (I ∪ J) (J.image fun p => {p}) := by
  have ht : ∀ᶠ X : ℝ in atTop, exp (0.0002*X)*exp (d*X) + log 2 +
      exp ((0.5+0.008)*X) ≤ exp ((d+0.0003)*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals repeat' first | constructor | linarith
  filter_upwards [depth_bounds,ht] with X hx he P F b sh I J hi hj hu hv
  have hm : ∀ A ∈ J.image (fun p => ({p}:Finset (Place F.K))), ∃ p ∈ J, {p} = A := fun _ h => mem_image.mp h
  refine ⟨hi.range.union ((fringe_range sh).mono hj),subset_union_left,?_,?_,?_,?_⟩
  · intro A h
    obtain ⟨p,hp,rfl⟩ := hm _ h
    exact singleton_subset_iff.mpr (mem_union_right _ hp)
  · intro A h
    obtain ⟨p,_,rfl⟩ := hm _ h
    exact (card_singleton _).le
  · intro A h
    obtain ⟨p,hp,rfl⟩ := hm _ h
    exact disjoint_singleton_left.mpr fun hh =>
      (mem_fringe.mp (hj hp)).2.1.not_ge (hi.upper _ hh)
  intro A h B hb hn
  obtain ⟨p,hp,rfl⟩ := hm _ h
  have hs := (price_le sh (hi.mono hb).late (fun _ ht => hu _ (hb ht))).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans hx.2) (exp_pos _).le)
  have hl := hv _ hp
  unfold frontier at hl
  rw [price_prime (mem_fringe.mp (hj hp)).1.degree,← le_log_iff_exp_le (sh.cutoff_pos _),
    sh.cutoff_log]
  linarith only [hl,he,hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mixed_error (b : ℝ) :
    ∀ᶠ X in atTop, dust 0.35 X + exp (0.00002*X)*dust 0.00007 X ≤ exp (-(b/2)*X) := by
  have he : ∀ᶠ X in atTop, exp (0.00002*X)*dust 0.00007 X ≤ dust 0.00006 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [he,eventually_ge_atTop 0,
    relative_dust (a := 0.00006) (C := 1/2) (by norm_num) (b/2) (by norm_num)]
    with X h hx hh
  linarith only [h,hh,dust_anti hx (show 0.00006 ≤ (0.35:ℝ) by norm_num)]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mixed_tally (b : ℝ) (hd : 1 ≤ d) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Windowed sh I → J ⊆ fringe sh →
      (∀ p ∈ I, log (prime p) ≤ exp (d*X)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (d+0.0003) X) →
      tally F J (accepted F I P) ≤
        (volume J * passingRate I + exp (-(b/2)*X)) * (P.card:ℝ)^2 := by
  filter_upwards [mixed_error b,tiny_volume b,mixed_samples hd,sample_estimate b]
    with X he hv hs hm P F sh I J hi hj hu hw
  have ha := hm P F sh _ _ _ (hs P F b sh I J hi hj hu hw)
    P Subset.rfl P Subset.rfl 0 (by simp)
  rw [weighted_pass,main_single,sub_zero,one_mul] at ha
  have hc := hv P F sh J ((fringe_range sh).mono hj)
  have hl := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (dust_pos 0.00007 X).le)
    |>.trans he
  unfold tally accepted passingRate
  linarith only [(le_abs_self _).trans ha,mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card:ℝ))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem end_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b (0.4*b) X ≤ log (prime p)) →
      tally F J (accepted F I P) ≤ 2 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [near_volume (a := 0.4*b) (by linarith) (by linarith : 0.4*b < b),
    ready_screen (a := 0.07) le_rfl (by norm_num),eventually_ge_atTop 100,
    dust_linear (a := 0.07-0.01) (by norm_num) (b/2)]
    with X ht hs hx hd P F sh I J hm hi hj he
  have hh := (half_pass hm hi hx).1
  have hv : volume J ≤ passingRate I := (ht P F sh J hj he).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)).trans hh)
  have hf : ∀ p ∈ J, highEnd sh p := fun _ h => mem_fringe.mp (hj h)
  have hg := observed_single (hs P F b sh)
    (fun _ h => (hf _ h).1.ready (by norm_num)) (fun _ h => (hf _ h).2.2)
  have hl : ∑ p ∈ J, (prime p:ℝ)⁻¹ = volume J :=
    sum_congr rfl (fun p hp => (hf p hp).1.chance_eq.symm)
  rw [hl] at hg
  have ho : accepted F I P ⊆ P ×ˢ P := filter_subset ..
  refine (sum_marks ho F J).trans (hg.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hv,hd,hh]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transfer_pass (h : Mild s₀) (hi : Half F (tests s₀) I)
    (hd : 1 ≤ d) (hu : d ≤ b) :
    passingRate (I.filter (fun p => log (prime p) ≤ exp (d*X))) ≤
      passingRate I * exp (((b-d)*X+13)/2) := by
  let K := I.filter (fun p => exp (d*X) < log (prime p))
  have ht := (tests_fit s₀).range
  have hc : K ∪ K.image F.mirror.act ⊆ tests s₀ := by
    rw [hi.full]
    exact union_subset_union (filter_subset ..) (image_mono _ (filter_subset ..))
  have hw := ht.mono hc
  have he : ∀ p ∈ K ∪ K.image F.mirror.act, exp (d*X) ≤ log (prime p) ∧
      log (prime p) ≤ exp (b*X) := by
    intro p hp
    refine ⟨?_,hw.upper _ hp⟩
    rcases mem_union.mp hp with hk|hk
    · exact (mem_filter.mp hk).2.le
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    rw [mirror_prime]; exact (mem_filter.mp hq).2.le
  have hl := h.interval hw.late hd hu he
  have hK : Half F (K ∪ K.image F.mirror.act) K :=
    ⟨hi.separate.mono (filter_subset ..) (image_mono _ (filter_subset ..)),rfl⟩
  rw [hK.balance] at hl
  have hg : volume (I.filter (fun p => log (prime p) ≤ exp (d*X))) + volume K = volume I := by
    simpa only [volume,K,not_le] using sum_filter_add_sum_filter_not I
      (fun p => log (prime p) ≤ exp (d*X)) chance
  rw [passingRate,passingRate,← exp_add,exp_le_exp]
  linarith only [hl,hg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shrink_price (ha : a ≤ b-0.001) (hx : 50000 ≤ X)
    (hm : volume J ≤ exp ((a-b+0.00005)*X))
    (hh : passingRate S₀ ≤ passingRate I * exp (((b-(a-0.0006))*X+13)/2)) :
    volume J * passingRate S₀ ≤ passingRate I := by
  refine (mul_le_mul hm hh (pass_pos _).le (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_of_le_one_right (pass_pos _).le
  exact exp_le_one_iff.mpr (by linarith only [hx,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ X)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem band_tally (ha : a ≤ b-0.001) (hd : 1 ≤ a-0.0006) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
      (∀ p ∈ J, log (prime p) ≤ frontier b (a-0.0003) X) →
      tally F J (accepted F I P) ≤ 2 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [near_volume (a := a) (b := b) (by linarith) (by linarith),mixed_tally b hd,
    eventually_ge_atTop 50000] with X he hm hx P F sh I J h hi hj ht hu
  let K := I.filter fun p => log (prime p) ≤ exp ((a-0.0006)*X)
  have hk : K ⊆ I := filter_subset ..
  have hw := (tests_fit sh).mono (hk.trans hi.sub)
  have hl := hm P F sh K J hw hj (fun _ hp => (mem_filter.mp hp).2)
    (by rw [show a-0.0006+0.0003 = a-0.0003 by ring]; exact hu)
  have hs : accepted F I P ⊆ accepted F K P := by
    intro s hs
    obtain ⟨hs,hv⟩ := survives_iff.mp hs
    exact survives_iff.mpr ⟨hs,passes_mono hv hk⟩
  have hh := transfer_pass h hi hd (by linarith)
  have hy : volume J * passingRate K ≤ passingRate I :=
    shrink_price ha hx (he P F sh J hj ht) hh
  refine (tally_mono hs).trans (hl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  linarith only [hy,(half_pass h hi (by linarith)).1]

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def NearEstimate (a b C : ℝ) :=
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, frontier b a X ≤ log (prime p)) →
      tally F J (accepted F I P) ≤ C * passingRate I * (P.card:ℝ)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frontier_anti (hx : 0 ≤ X) (hd : d ≤ a) : frontier b a X ≤ frontier b d X :=
  sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hx)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem near_terms (hb : 1000 < b) (ha : a ≤ b-0.001) (hn : a ≤ n*0.0003) :
    ∃ C, NearEstimate a b C := by
  induction n generalizing a with
  | zero =>
    refine ⟨2,?_⟩
    unfold NearEstimate
    filter_upwards [end_tally hb] with X h P F sh I J hm ht hj he
    rw [Nat.cast_zero] at hn
    exact h P F sh I J hm ht hj (fun _ hp =>
      (frontier_anti sh.xp (by linarith : a ≤ 0.4*b)).trans (he _ hp))
  | succ n ih =>
    by_cases hs : a ≤ 0.4*b
    · refine ⟨2,?_⟩
      unfold NearEstimate
      filter_upwards [end_tally hb] with X h P F sh I J hm ht hj he
      exact h P F sh I J hm ht hj (fun _ hp => (frontier_anti sh.xp hs).trans (he _ hp))
    rw [Nat.cast_succ] at hn
    obtain ⟨C,hc⟩ := ih (a := a-0.0003) (by linarith) (by linarith)
    refine ⟨2+C,?_⟩
    unfold NearEstimate at *
    filter_upwards [hc,band_tally ha (by linarith)] with X h h' P F sh I J hm ht hj he
    let r := fun p : Place F.K => log (prime p) ≤ frontier b (a-0.0003) X
    have hu := h P F sh I (J.filter (fun p => ¬ r p)) hm ht ((filter_subset ..).trans hj)
      (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
    have hv := h' P F sh I (J.filter r) hm ht ((filter_subset ..).trans hj)
      (fun _ hp => he _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    rw [tally_split F J _ r,add_mul,add_mul]
    exact add_le_add hv hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem close_tally (hb : 1000 < b) : ∃ C, NearEstimate (b-0.001) b C := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((b-0.001)/0.0003)
  exact near_terms hb le_rfl ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.0003)).mp hn)

end BiInitial

end Signal
end Erdos89.Rotation

end
end


/- InitialBox -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem far_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I J : Finset (Place F.K)), Mild sh → Half F (tests sh) I → J ⊆ fringe sh →
      (∀ p ∈ J, log (prime p) ≤ frontier b (b-0.001) X) →
      tally F J (accepted F I P) ≤ (0.002*X+14) * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [mixed_tally b (d := b-0.002) (by linarith),eventually_ge_atTop 100]
    with X h hx P F sh I J hm ht hj hh
  have hi := (tests_fit sh).mono ht.sub
  have hk := (fringe_range sh).mono hj
  have hv := hm.interval (I := J) hk.late (a := b-0.002) (d := b) (by linarith)
    (by linarith) (fun _ hp => ⟨(mem_fringe.mp (hj hp)).2.1.le,hk.upper _ hp⟩)
  rw [show b-(b-0.002) = 0.002 by ring] at hv
  have hf : frontier b (b-0.001) X ≤ frontier b (b-0.002+0.0003) X :=
    frontier_anti sh.xp (by linarith)
  refine (h P F sh I J hi hj hi.upper (fun _ hp => (hh _ hp).trans hf)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [(half_pass hm ht hx).1,mul_le_mul_of_nonneg_right hv (pass_pos I).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fringe_tally (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      tally F (fringe sh) (accepted F I P) ≤ 0.0024*X * passingRate I * (P.card:ℝ)^2 := by
  obtain ⟨C,hc⟩ := close_tally hb
  unfold NearEstimate at hc
  filter_upwards [hc,far_tally hb,eventually_ge_atTop ((14+C)/0.0004)]
    with X hh ht hx P F sh I hm hi
  let r := fun p : Place F.K => log (prime p) ≤ frontier b (b-0.001) X
  have hu := hh P F sh I ((fringe sh).filter (fun p => ¬ r p)) hm hi (filter_subset ..)
    (fun _ hp => le_of_not_ge (mem_filter.mp hp).2)
  have hv := ht P F sh I ((fringe sh).filter r) hm hi (filter_subset ..)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [tally_split F (fringe sh) _ r]
  refine (add_le_add hv hu).trans ?_
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ (by norm_num : (0:ℝ) < 0.0004)).mp hx]) (pass_pos _).le) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sparse_tail (sh : CrossScene P F b X) (s : Segment) :=
  ((markedAt F (fringe sh) s).card:ℝ) ≤ 0.02*X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fringe_discard (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ D ⊆ accepted F I P, (∀ s ∈ D, ¬ sparse_tail sh s) →
        (D.card:ℝ) ≤ 0.12 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [fringe_tally hb] with X ht P F sh I hm hi D hd he
  have hh := (tally_mono hd).trans (ht P F sh I hm hi)
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 0.02)
    (zero_lt_one.trans_le sh.pos))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (b := tally F (fringe sh) D) ?_ (hh.trans_eq (by ring))
  exact sum_le_sum (fun _ h => le_of_not_ge (he _ h))

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

structure Retained (sh : CrossScene P F b X) (I : Finset (Place F.K)) (E : Finset Segment) : Prop where
  side : Half F (tests sh) I
  good : Anchored sh E
  pass : ∀ s ∈ E, passes F I s
  few : ∀ s ∈ E, sparse_tail sh s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem retain (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X), Mild sh →
      ∃ (I : Finset (Place F.K)) (E : Finset Segment), Retained sh I E ∧
        Choices P (accepted F I P) E b X (passingRate I) := by
  filter_upwards [chosen_side hb,passing_choices hb,fringe_discard hb]
    with X hc hp hf P F sh h
  obtain ⟨I,D,hi,hd,hm⟩ := hc P F sh h
  let A := accepted F I P
  let E := (A ∩ D).filter (sparse_tail sh)
  have hs : E ⊆ A := (filter_subset ..).trans inter_subset_left
  have ht : E ⊆ D := (filter_subset ..).trans inter_subset_right
  have hcross : E ⊆ A ∩ sh.rect := subset_inter hs (ht.trans hd.cross)
  refine ⟨I,E,⟨hi,hd.mono ht,fun _ h => (survives_iff.mp (hs h)).2,
    fun _ h => (mem_filter.mp h).2⟩,hp P F sh I h hi E hcross ?_⟩
  have hl : (0.01:ℝ)*passingRate I*(P.card:ℝ)^2 + 0.12*passingRate I*(P.card:ℝ)^2 ≤
      0.13*passingRate I*(P.card:ℝ)^2 := by
    linarith
  refine le_trans ?_ hl
  refine either_count (fun s => s ∉ D) (fun s => ¬ sparse_tail sh s)
    ?_ (fun B hb => hf P F sh I h hi B (hb.trans (sdiff_subset.trans inter_subset_left))) ?_
  · intro B hb he
    have hB : B ⊆ (A ∩ sh.rect) \ D := fun _ ht =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hb ht)).1,he _ ht⟩
    exact (Nat.cast_le.mpr (card_le_card hB)).trans hm
  intro s h
  obtain ⟨hu,hv⟩ := mem_sdiff.mp h
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hu).1,h.1⟩,h.2⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Retained.checked (h : Retained s₀ I E) (hc : c ∈ comparisons E lengthOf) :
    Checked s₀ c := by
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp hc
  exact ⟨h.good.all hc,(h.good.safe _ hl).clean,(h.good.safe _ hr).clean⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Checked.pair_order (h : Checked s₀ c) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order s₀.nonreal (rot_in s₀ h.pair) (Motion.unit h.pair) p
  rw [rot_order s₀ h.pair,rot_order s₀ h.pair] at hr
  omega

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tint (sh : CrossScene P F b X) (s : Segment) :=
  (lengthOf s,markedAt F (fringe sh) s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tint_sub :
    comparisons E (tint s₀) ⊆ comparisons E lengthOf := by
  intro c hc
  obtain ⟨hl,hr,he⟩ := mem_comparisons.mp hc
  exact mem_comparisons.mpr ⟨hl,hr,congrArg Prod.fst he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Checked.down (h : Checked s₀ c)
    (hn : step F (rotation c) p₀ < 0) :
    p₀ ∈ supp F (vec c.1) ∧ F.mirror.act p₀ ∈ supp F (vec c.2) ∧ F.mirror.act p₀ ≠ p₀ := by
  have hh := reverse_order s₀.nonreal (rot_in s₀ h.pair) (Motion.unit h.pair) p₀
  have he : F.mirror.act p₀ ≠ p₀ := by
    intro hp
    rw [hp] at hh
    omega
  rw [rot_order s₀ h.pair] at hn
  rw [rot_order s₀ h.pair,rot_order s₀ h.pair] at hh
  have hx := step_ge h.src.integral h.src.nz (F.mirror.act p₀)
  have hy := step_ge h.dst.integral h.dst.nz p₀
  exact ⟨(mem_supp h.src.integral h.src.nz).mpr (by omega),
    (mem_supp h.dst.integral h.dst.nz).mpr (by omega),he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Retained.nonneg (h : Retained s₀ I E) (hc : c ∈ comparisons E (tint s₀))
    (hp : ¬ Records s₀ (exp X) p₀) : 0 ≤ step F (rotation c) p₀ := by
  have hl := tint_sub hc
  have hh := h.checked hl
  obtain ⟨h₁,h₂,hc'⟩ := mem_comparisons.mp hc
  by_contra! hn
  obtain ⟨hs,ht,he⟩ := hh.down hn
  have ho : Outer s₀ p₀ := fun hr => hp (record_mono s₀
    (exp_le_exp.mpr (mul_le_of_le_one_left s₀.xp (by norm_num))) hr)
  have ha := (agrees_iff s₀ (h.good.off h₁)).mpr hs
  have hb := (agrees_iff s₀ (h.good.off h₂)).mpr ht
  have hh' : Late s₀ p₀ := ⟨hp,(ho.good hh.src hs).degree⟩
  by_cases hq : log (prime p₀) ≤ edge b X
  · have hu := mem_tests.mpr ⟨hq,hh',he⟩
    have hv := h.side.other hu (fun hi => h.pass _ h₁ _ hi ha)
    exact h.pass _ h₂ _ hv hb
  have hu : (prime p₀:ℝ) ≤ cutoff 0.07 X P.card := by
    by_contra! hx
    rw [rot_order s₀ hh.pair,h.good.common _ hl _ ho hx] at hn
    omega
  have hr : p₀ ∈ markedAt F (fringe s₀) c.1 :=
    mem_filter.mpr ⟨mem_fringe.mpr ⟨hh',lt_of_not_ge hq,hu⟩,ha⟩
  have hk : markedAt F (fringe s₀) c.1 = markedAt F (fringe s₀) c.2 := congrArg Prod.snd hc'
  rw [hk] at hr
  have hf := (agrees_iff s₀ (h.good.off h₂)).mp (mem_filter.mp hr).2
  exact he.symm (ho.unique hh.dst hf ht (mirror_prime F p₀).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Retained.fixed (h : Retained s₀ I E) (hc : c ∈ comparisons E (tint s₀))
    (hp : ¬ Records s₀ (exp X) p₀) : step F (rotation c) p₀ = 0 := by
  have h₁ := h.nonneg hc hp
  have h₂ := h.nonneg (p₀ := F.mirror.act p₀) hc (fun he => hp ((record_flip _).mp he))
  have hr := (h.checked (tint_sub hc)).pair
  rw [reverse_order s₀.nonreal (rot_in s₀ hr) (Motion.unit hr)] at h₂
  omega

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fringe_mirror (h : p₀ ∈ fringe s₀) : F.mirror.act p₀ ∈ fringe s₀ := by
  obtain ⟨hh,hl,hu⟩ := mem_fringe.mp h
  exact mem_fringe.mpr ⟨hh.mirror,by rw [mirror_prime];exact hl,by rw [mirror_prime];exact hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def possible (sh : CrossScene P F b X) (s : Segment) :=
  markedAt F (fringe sh) s ∪ (markedAt F (fringe sh) s).image F.mirror.act

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem possible_card (h : sparse_tail s₀ s) :
    ((possible s₀ s).powerset.card:ℝ) ≤ exp (0.04 * X) := by
  have hs : ((possible s₀ s).card:ℝ) ≤ 0.04 * X := by
    have ht := card_union_le (markedAt F (fringe s₀) s) ((markedAt F (fringe s₀) s).image F.mirror.act)
    refine (Nat.cast_le.mpr (ht.trans (Nat.add_le_add_left card_image_le _))).trans ?_
    rw [Nat.cast_add]
    unfold sparse_tail at h
    linarith only [h]
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) _) ?_
  rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Checked.possible (h : Checked s₀ c) :
    markedAt F (fringe s₀) c.1 ⊆ BiInitial.possible s₀ c.2 := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hr,_⟩ := mem_comparisons.mp h.pair
  have hx := (agrees_iff s₀ hl).mp hb
  have ht := (mem_supp h.src.integral h.src.nz).mp hx
  have hh := h.pair_order p
  have hs := step_ge h.src.integral h.src.nz (F.mirror.act p)
  by_cases hu : 1 ≤ step F (vec c.2) p
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,(agrees_iff s₀ hr).mpr
      ((mem_supp h.dst.integral h.dst.nz).mpr hu)⟩)
  have hv := (mem_supp (p₀ := F.mirror.act p) h.dst.integral h.dst.nz).mpr (by omega)
  exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr
    ⟨fringe_mirror ha,(agrees_iff s₀ hr).mpr hv⟩,F.mirror.inv p⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Retained.colors (h : Retained s₀ I E) :
    ((E.image (tint s₀)).card:ℝ) ≤ Cross661.count s₀.few.A s₀.few.B * exp (0.04*X) := by
  have ht := s₀.rect_count h.good.cross
  refine image_by (tint s₀) ht (exp_pos _).le ?_
  intro D hd he
  rcases D.eq_empty_or_nonempty with hh|⟨s,hs⟩
  · rw [hh,image_empty,card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have hm : D.image (tint s₀) ⊆
      (possible s₀ s).powerset.image (fun T => (lengthOf s,T)) := by
    intro v hv
    obtain ⟨t,hT,rfl⟩ := mem_image.mp hv
    have hc : (t,s) ∈ comparisons E lengthOf := mem_comparisons.mpr ⟨hd hT,hd hs,he _ hT _ hs⟩
    exact mem_image.mpr ⟨_,mem_powerset.mpr (h.checked hc).possible,
      Prod.ext (he _ hs _ hT) rfl⟩
  exact le_trans (Nat.cast_le.mpr ((card_le_card hm).trans card_image_le))
    (possible_card (h.few _ (hd hs)))

end BiInitial

end Signal
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

open Growth Signal Descent Erdos89.FinitePlace
namespace BiInitial
open Erdos89.Rotation.Signal.Initial (amp mesh cutoff budget expLen tariff len_le amp_one mesh_pos early_cost trim_cost mesh_limit tiny)
variable {P' Q' : Finset ℂ} {ω ε : ℝ}

variable {𝒯 : Finset (Finset (Place F.K))} {s₀ : CrossScene P F b X}

open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_discriminant (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      delta F.K ≤ exp (0.8*X) → Bounds.CrossYields sh.few.A sh.few.B F X (1/40) := by
  filter_upwards [color_box b,retain hb,mild_field,fixed_list] with X hc hr hm hl P F sh hd
  obtain ⟨I,E,h,h'⟩ := hr P F sh (hm P F b sh hd)
  let col := tint sh
  have ht : ∀ c ∈ comparisons E col, Checked sh c :=
    fun _ hh => h.checked (tint_sub hh)
  have ha := hl _ _ _ sh _ ht (fun _ hh _ hp => h.fixed hh hp)
  refine hc P F sh _ _ _ h' _ inferInstance col (comparisons E col)
    ⟨h.good.cross,h.colors,ht,ha,?_⟩
  rw [sdiff_self]
  change ((∅ : Finset Comparison).card:ℝ) ≤ _
  rw [card_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (pass_pos _).le (exp_pos _).le) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_box (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      Bounds.CrossYields sh.few.A sh.few.B F X (1/40) := by
  filter_upwards [small_discriminant hb,large_discriminant b] with X hs hl P F sh
  exact (le_total (delta F.K) (exp (0.8*X))).elim (hs P F sh) (hl P F sh)

end BiInitial

end Signal
end Erdos89.Rotation

end
end
