import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossSampleEstimate

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.PassingDensity.
The scene carries the two colors through restriction, counting and field generation.
Pairing is measured on the full set while the chosen edges stay in the rectangle.
-/

/- PassingDensity -/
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
def edge (b X : ℝ) := exp ((b-0.002)*X)

structure Windowed (sh : CrossScene P F b X) (I : Finset (Place F.K)) : Prop where
  late : ∀ p ∈ I, Late sh p
  upper : ∀ p ∈ I, log (prime p) ≤ edge b X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Windowed.mono (h : Windowed s₀ I) (hs : J ⊆ I) : Windowed s₀ J :=
  ⟨fun _ hp => h.late _ (hs hp),fun _ hp => h.upper _ (hs hp)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Windowed.range (h : Windowed s₀ I) : RangeSet s₀ I :=
  ⟨h.late,fun _ hp => (h.upper _ hp).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) s₀.xp))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem price_le (sh : CrossScene P F b X) (hd : ∀ p ∈ I, Late sh p)
    (hz : ∀ p ∈ I, log (prime p) ≤ Z) : price I ≤ I.card * Z := by
  rw [price,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun p hp => by rw [primeSize,(hd p hp).degree]; exact hz _ hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.log_down (sh : CrossScene P F b X) :
    exp (b*X) = log 2 + log P.card := by
  rw [← sh.log_size,L,log_mul (by norm_num) sh.np.ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.cutoff_pos (sh : CrossScene P F b X) (a : ℝ) : 0 < cutoff a X P.card :=
  mul_pos sh.np (dust_pos ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CrossScene.cutoff_log (sh : CrossScene P F b X) (a : ℝ) :
    log (cutoff a X P.card) = exp (b*X) - log 2 - exp ((a+0.008)*X) := by
  rw [cutoff,log_mul sh.np.ne' (dust_pos ..).ne',dust,log_exp,sh.log_down]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_price (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Windowed sh I → Samples sh I I (noExtra F.K) := by
  have ht : ∀ᶠ X : ℝ in atTop, exp (0.0002*X)*edge b X + log 2 +
      exp ((0.5+0.008)*X) ≤ exp (b*X) := by
    unfold edge; with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> first | constructor <;> linarith | linarith
  filter_upwards [ht,depth_bounds] with X hh hd P F sh I hi
  have ha : ∀ A ∈ noExtra F.K, A = ∅ := fun _ h => mem_singleton.mp h
  refine ⟨hi.range,Subset.rfl,fun _ h => by rw [ha _ h]; exact empty_subset _,
    fun _ h => by rw [ha _ h]; simp,fun _ h => by rw [ha _ h]; simp,?_⟩
  intro A hA B hB h
  have he := hi.mono hB
  have hy := (price_le sh he.late he.upper).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans hd.2) (exp_pos _).le)
  rw [ha _ hA,show price (∅:Finset (Place F.K)) = 0 from sum_empty,
    zero_add,← le_log_iff_exp_le (sh.cutoff_pos _),sh.cutoff_log]
  linarith only [hy,hh]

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

structure Mild (sh : CrossScene P F b X) : Prop where
  disc : delta F.K ≤ exp (0.8*X)
  low : PrimeMass.threshold F (exp (0.8*X)) ≤ exp X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mild_field :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X),
      delta F.K ≤ exp (0.8*X) → Mild sh := by
  have ht : ∀ᶠ X in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      PrimeMass.threshold F (exp (0.8*X)) ≤ exp (1*X) := by
    apply uniform_field (by norm_num)
    intro F hf
    unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ht] with X h P F b sh hd
  exact ⟨hd,by simpa only [one_mul] using h F sh.deg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Mild.interval (hd : Mild s₀) (h : ∀ p ∈ I, Late s₀ p)
    (ha : 1 ≤ a) (he : a ≤ d)
    (hv : ∀ p ∈ I, exp (a*X) ≤ log (prime p) ∧ log (prime p) ≤ exp (d*X)) :
    volume I ≤ (d-a)*X + 13 := by
  have hx := s₀.xp
  have hl : exp X ≤ exp (a*X) :=
    exp_le_exp.mpr (le_mul_of_one_le_left hx ha)
  have ht : exp (a*X) ≤ exp (d*X) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hx)
  have hp : ∀ p ∈ I, exp (a*X) ≤ log (primeSize p) ∧ log (primeSize p) ≤ exp (d*X) := by
    intro p h'
    rw [primeSize,(h p h').degree]; exact hv _ h'
  have hm := PrimeMass.mertens (F := F) hd.disc
    ((one_le_exp_iff.mpr hx).trans hl) (hd.low.trans hl) ht hp
  rw [← exp_sub,log_exp,← sub_mul] at hm
  simpa only [volume,chance,one_div] using hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Mild.total (hd : Mild s₀) (h : RangeSet s₀ I) :
    volume I ≤ (b-1)*X + 13 := by
  refine hd.interval h.late le_rfl (by linarith [s₀.large]) (fun p hp => ?_)
  rw [one_mul]; exact ⟨(h.late _ hp).lower.le,h.upper _ hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def passingRate (I : Finset (Place L₀)) := exp (-volume I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_pos (I : Finset (Place L₀)) : 0 < passingRate I := exp_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_le (I : Finset (Place L₀)) : passingRate I ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (volume_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_mono (h : I ⊆ J) : passingRate J ≤ passingRate I :=
  exp_le_exp.mpr (neg_le_neg (volume_mono h))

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
theorem Late.mirror (h : Late s₀ p₀) : Late s₀ (F.mirror.act p₀) := by
  refine ⟨fun he => h.away ((record_flip _).mp he),?_⟩
  have hh := F.mirror.size p₀
  rw [primeSize,primeSize,Nat.cast_inj] at hh
  rw [hh,mirror_prime,h.degree]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tests (sh : CrossScene P F b X) :=
  (belowLog F.K (edge b X)).filter fun p => Late sh p ∧ F.mirror.act p ≠ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_tests :
    p₀ ∈ tests s₀ ↔ log (prime p₀) ≤ edge b X ∧ Late s₀ p₀ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [tests,mem_filter,belowLog_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tests_fit (sh : CrossScene P F b X) : Windowed sh (tests sh) :=
  ⟨fun _ h => (mem_tests.mp h).2.1,fun _ h => (mem_tests.mp h).1⟩

structure Paired (F : StableField) (I : Finset (Place F.K)) : Prop where
  stable : ∀ p ∈ I, F.mirror.act p ∈ I
  moved : ∀ p ∈ I, F.mirror.act p ≠ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tests_paired (sh : CrossScene P F b X) : Paired F (tests sh) := by
  refine ⟨?_,fun _ h => (mem_tests.mp h).2.2⟩
  intro p hp
  obtain ⟨hl,hh,he⟩ := mem_tests.mp hp
  rw [mem_tests,mirror_prime,F.mirror.inv]
  exact ⟨hl,hh.mirror,Ne.symm he⟩

structure Half (F : StableField) (J I : Finset (Place F.K)) : Prop where
  separate : Disjoint I (I.image F.mirror.act)
  full : J = I ∪ I.image F.mirror.act

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Half.sub (h : Half F J I) : I ⊆ J := h.full ▸ subset_union_left

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Half.other (h : Half F J I) (hp : p₀ ∈ J) (hn : p₀ ∉ I) : F.mirror.act p₀ ∈ I := by
  rw [h.full] at hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hn)
  rwa [F.mirror.inv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem volume_mirror (F : StableField) (I : Finset (Place F.K)) :
    volume (I.image F.mirror.act) = volume I := by
  rw [volume,sum_image F.mirror.inv.injective.injOn]
  exact sum_congr rfl fun _ _ => by rw [chance,F.mirror.size];rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Half.balance (h : Half F J I) : volume J = 2*volume I := by
  rw [h.full,volume,sum_union h.separate]
  change volume I + volume (I.image F.mirror.act) = _
  rw [volume_mirror,two_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_pass (h : Mild s₀) (ht : Half F (tests s₀) I) (hx : 100 ≤ X) :
    exp (-(b/2)*X) ≤ passingRate I ∧
    exp (0.4*X) ≤ passingRate I * √(L P.card) := by
  have hl := h.total (tests_fit s₀).range
  rw [ht.balance] at hl
  rw [s₀.sqrt_size,passingRate,← exp_add,exp_le_exp,exp_le_exp]
  constructor <;> linarith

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
def passes (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ I, ¬ agrees F s p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def survivors (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (passes F I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem passes_iff : passes F I s ↔ markedAt F I s = ∅ := by
  rw [passes,markedAt,filter_eq_empty_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem passes_mono (h : passes F I s) (hs : J ⊆ I) : passes F J s :=
  fun _ hh => h _ (hs hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem survives_iff : s ∈ survivors F I D ↔ s ∈ D ∧ passes F I s := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_indicator (F : StableField) (I : Finset (Place F.K)) (s : Segment) :
    (0:ℝ)^(markedAt F I s).card = if passes F I s then 1 else 0 := by
  by_cases h : passes F I s
  · rw [if_pos h,passes_iff.mp h,card_empty,pow_zero]
  rw [if_neg h,zero_pow (fun he => h (passes_iff.mpr (card_eq_zero.mp he)))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_count (F : StableField) (I : Finset (Place F.K)) (U V : Finset ℂ) :
    totalWeight F I (noExtra F.K) U V 0 = ((survivors F I (U ×ˢ V)).card:ℝ) := by
  simp only [totalWeight,weight_empty,one_mul,pass_indicator,sum_boole,survivors]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_pass (F : StableField) (I J : Finset (Place F.K)) (U V : Finset ℂ) :
    totalWeight F I (J.image fun p => {p}) U V 0 =
      ∑ s ∈ survivors F I (U ×ˢ V), ((markedAt F J s).card:ℝ) := by
  simp only [totalWeight,weight_single,pass_indicator,mul_ite,mul_one,mul_zero,survivors,sum_filter]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_estimate (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Windowed sh I → ∀ U ⊆ P, ∀ V ⊆ P,
      |((survivors F I (U ×ˢ V)).card:ℝ) - (U.card:ℝ)*V.card*passingRate I| ≤
        dust 0.35 X * (P.card:ℝ)^2 + (U.card:ℝ)*V.card*dust 0.00007 X := by
  filter_upwards [sample_estimate b,window_price hb] with X h hh P F sh I hi U hu V hv
  have ht := h _ _ sh _ _ _ (hh _ _ sh I hi) U hu V hv 0 (by simp)
  rw [pass_count,main_empty,mul_one,sub_zero,one_mul] at ht
  exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_rect (F : StableField) (I : Finset (Place F.K)) (hu : U ⊆ P) (hv : V ⊆ P) :
    Passing.hits (survivors F I (P ×ˢ P)) (U ×ˢ V) =
      ((survivors F I (U ×ˢ V)).card:ℝ) := by
  have ht := product_subset_product hu hv
  unfold Passing.hits
  congr 2
  ext x
  simp only [mem_inter,survives_iff]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ht h.1,h.2⟩,h.1⟩⟩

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
theorem relative_dust (ha : 0 < a) (b : ℝ) (hc : 0 < C) :
    ∀ᶠ X in atTop, dust a X ≤ C * exp (-b*X) := by
  have hr : ∀ᶠ X : ℝ in atTop, (-log C) + b*X ≤ exp (a*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals exact ha
  filter_upwards [hr] with X h
  rw [← exp_log hc,← exp_add,dust,exp_le_exp]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_budget (b : ℝ) :
    ∀ᶠ X in atTop, ∀ ω : ℝ, exp (-(b/2)*X) ≤ ω →
      dust 0.35 X ≤ (ω*(Bounds.error X * Bounds.error X))^2 ∧
      dust 0.35 X ≤ ω/20 ∧ dust 0.00007 X ≤ ω/20 ∧ 1 ≤ ω*big 0.11 X := by
  have hh : ∀ᶠ X : ℝ in atTop, b*X + 4*exp (0.27*X) ≤ exp (0.35*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hh,relative_dust (a := 0.00007) (C := 1/20) (by norm_num)
    (b/2) (by norm_num),eventually_ge_atTop 0] with X hx hs hX ω h
  have ht : dust 0.00007 X ≤ ω/20 := by linarith only [h,hs]
  refine ⟨?_,(dust_anti hX (by norm_num)).trans ht,ht,?_⟩
  · have he : 0 ≤ Bounds.error X := (exp_pos _).le
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h (mul_self_nonneg (Bounds.error X))) 2)
    unfold Bounds.error dust
    rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith
  have ha : dust 0.11 X ≤ ω := (dust_anti hX (by norm_num)).trans
    (ht.trans (by linarith [exp_pos (-(b/2)*X)]))
  rw [dust_inv] at ha
  exact (inv_le_iff_one_le_mul₀ (big_pos' ..)).mp ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upper_rect {A N B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hω : 0 ≤ ω) (hε : 0 ≤ ε) (hr : R ≤ A*B)
    (hc : R ≤ A*B*ω + ((ω*ε)^2*N^2 + A*B*(ω/20))) :
    R ≤ ω * (2*A*B + ε*N*(A+B)) := by
  by_cases hh : ω*ε*N ≤ A
  · have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg hω hε) hN)
    linarith only [hc,ht,mul_nonneg (mul_nonneg hA hB) hω,
      mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hB]
  linarith only [hr,mul_le_mul_of_nonneg_right (le_of_not_ge hh) hB,
    mul_nonneg (mul_nonneg hA hB) hω,mul_nonneg (mul_nonneg (mul_nonneg hω hε) hN) hA]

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
def accepted (F : StableField) (I : Finset (Place F.K)) (P : Finset ℂ) :=
  survivors F I (P ×ˢ P)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_regular (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
       Bounds.coarse P (accepted F I P) (passingRate I) 2 X ∧
       Bounds.fine P (accepted F I P) (passingRate I) X ∧
       0.1875 * passingRate I * (P.card:ℝ)^2 ≤ (accepted F I P ∩ sh.rect).card := by
  filter_upwards [pass_budget b,pass_estimate hb,eventually_ge_atTop 100]
    with X hh hs hx P F sh I hm ht
  have hp := (half_pass hm ht hx).1
  obtain ⟨he,hd,hl,hg⟩ := hh _ hp
  have h := hs P F sh I ((tests_fit sh).mono ht.sub)
  refine ⟨?_,trivial_pass P _ hg (exp_pos _).le (pass_pos _).le,?_⟩
  · intro U hu V hv
    rw [accepted,pass_rect _ _ hu hv]
    have hj : ((survivors F I (U ×ˢ V)).card:ℝ) ≤ (U.card:ℝ)*V.card := by
      rw [← Nat.cast_mul,← card_product]
      exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
    refine upper_rect (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (pass_pos _).le
      (mul_self_nonneg _) hj ?_
    have hc := (le_abs_self _).trans (h U hu V hv)
    linarith only [hc,mul_le_mul_of_nonneg_right he (sq_nonneg (P.card:ℝ)),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (U.card:ℝ)*V.card)]
  have hr := (abs_sub_le_iff.mp (h sh.few.A sh.few.subA sh.few.B sh.few.subB)).2
  rw [sh.area] at hr
  have heq : ((accepted F I P ∩ sh.rect).card : ℝ) =
      ((survivors F I (sh.few.A ×ˢ sh.few.B)).card : ℝ) :=
    pass_rect F I sh.few.subA sh.few.subB
  rw [heq]
  linarith only [hr, mul_le_mul_of_nonneg_right hd (sq_nonneg (P.card : ℝ)),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (P.card : ℝ))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem passing_choices (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Mild sh → Half F (tests sh) I →
      ∀ E ⊆ accepted F I P ∩ sh.rect, (((accepted F I P ∩ sh.rect) \ E).card:ℝ) ≤
        0.13 * passingRate I * (P.card:ℝ)^2 → Choices P (accepted F I P) E b X (passingRate I) := by
  filter_upwards [pass_regular hb,eventually_ge_atTop 100] with X hh hx P F sh I hm ht E he hl
  obtain ⟨ha,hb',hc⟩ := hh P F sh I hm ht
  have hp := half_pass hm ht hx
  refine ⟨le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) sh.xp)) hp.1,
    hp.2,filter_subset ..,he.trans inter_subset_left,ha,hb',?_⟩
  have hr := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card he)
  rw [Nat.cast_add] at hr
  linarith only [hr, hc, hl, mul_nonneg (pass_pos I).le (sq_nonneg (P.card : ℝ))]

end BiInitial

end Signal
end Erdos89.Rotation

end
end


/- ChosenSide -/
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
def alike (sh : CrossScene P F b X) (c : Comparison) :=
  ∀ p, Outer sh p → cutoff 0.07 X P.card < prime p →
    step F (vec c.1) p = step F (vec c.2) p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Heavy.alike (h : Heavy s₀ c) (sc : Screening s₀) : alike s₀ c := by
  intro p hp hx
  have he := h.beyond sc hp hx
  rw [rot_order s₀ h.pair] at he
  exact (sub_eq_zero.mp he).symm

structure Anchored (sh : CrossScene P F b X) (D : Finset Segment) : Prop where
  cross : D ⊆ sh.rect
  safe : ∀ t ∈ D, Safe sh t
  common : ∀ c ∈ comparisons D lengthOf, alike sh c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Anchored.mono (h : Anchored s₀ D) (hs : E ⊆ D) : Anchored s₀ E :=
  ⟨hs.trans h.cross, fun _ ht => h.safe _ (hs ht), fun _ hc => h.common _ (comparisons_mono hs _ hc)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Anchored.off (h : Anchored s₀ D) : D ⊆ P.offDiag := fun _ ht => (h.safe _ ht).off

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Anchored.all (h : Anchored s₀ D) : comparisons D lengthOf ⊆ Motion.all P :=
  comparisons_mono h.off _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reference_number (sh : CrossScene P F b X)
    (hm : (D.card:ℝ)^2 ≤ Cross661.count sh.few.A sh.few.B * (exp (0.10*X) * (P.card:ℝ)^3)) :
    (D.card:ℝ) ≤ exp ((-0.245*b)*X) * (P.card:ℝ)^2 := by
  have hh : (Cross661.count sh.few.A sh.few.B : ℝ) ≤ P.card / √(L P.card) :=
    (le_div_iff₀ (by rw [sh.sqrt_size]; positivity)).mpr sh.count_bound
  rw [sh.sqrt_size,div_eq_mul_inv,← exp_neg] at hh
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp
  refine le_trans hm ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_)
  rw [show (P.card:ℝ)*exp (-(b/2*X))*(exp (0.10*X)*(P.card:ℝ)^3) =
    exp (-(b/2*X))*exp (0.10*X)* (P.card:ℝ)^4 by ring,← exp_add,
    mul_pow,sq (exp _),← exp_add,← pow_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right sh.large.le sh.xp,sh.xp])) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem references_for_safe :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (b : ℝ) (sh : CrossScene P F b X)
      (D : Finset Segment), D ⊆ sh.rect → (∀ t ∈ D, Safe sh t) →
      ∃ E ⊆ D, Anchored sh E ∧ ((D \ E).card:ℝ) ≤ exp ((-0.245*b)*X) * (P.card:ℝ)^2 := by
  obtain ⟨C,hc,hC⟩ := sparse_count
  filter_upwards [short_band hC (zero_le_one.trans hc),screening] with X ht sc P F b sh D hrect hd
  have hs : D ⊆ P.offDiag := hrect.trans sh.rect_off
  obtain ⟨r,B,hb,h₁,h₂⟩ := Classes.references D lengthOf (alike sh)
    (Cross661.lengths sh.few.A sh.few.B)
    (fun t h => mem_image_of_mem lengthOf (hrect h))
  have hf : Classes.failures D lengthOf (alike sh) ⊆ Motion.all P :=
    (filter_subset ..).trans (comparisons_mono hs _)
  have h₃ := ht P _ hf (fun c hc => by
    apply le_of_not_ge
    intro hm
    have hs := (mem_comparisons.mp (mem_filter.mp hc).1).1
    have hh : Heavy sh c := ⟨hf hc,hd _ hs,hm⟩
    exact (mem_filter.mp hc).2 (hh.alike (sc P F b sh)))
  have hx := reference_number sh (h₁.trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)))
  refine ⟨D \ B,sdiff_subset,⟨sdiff_subset.trans hrect,fun _ h => hd _ (mem_sdiff.mp h).1,?_⟩,?_⟩
  · intro c h p hp hz
    obtain ⟨hl,hr,he⟩ := mem_comparisons.mp h
    obtain ⟨hL,hL'⟩ := mem_sdiff.mp hl
    obtain ⟨hR,hR'⟩ := mem_sdiff.mp hr
    have ht := (h₂ _ hL hL').2 p hp hz
    have hu := (h₂ _ hR hR').2 p hp hz
    change step F (vec (r (lengthOf c.1))) p = _ at ht
    rw [he] at ht
    exact ht.symm.trans hu
  have he : D \ (D \ B) = B := Finset.sdiff_sdiff_eq_self hb
  rw [he]; exact hx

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
theorem CrossScene.sparse_diagonal (sh : CrossScene P F b X) :
    (P.card:ℝ) ≤ 2 * dust b X * (P.card:ℝ)^2 := by
  rw [dust_inv,← sh.total]
  have hp := sh.np
  exact le_of_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_budget (hb : 1000 < b) :
    ∀ᶠ X in atTop, 2*dust b X + dust 0.007 X + exp ((-0.245*b)*X) ≤ exp ((-0.24*b)*X) := by
  have hh : ∀ᶠ X : ℝ in atTop, 4 * exp ((-0.245*b)*X) ≤ exp ((-0.24*b)*X) := by
    with_reducible ((first | apply Rate.le | apply Rate.lt | apply Rate.subpower); (with_reducible repeat' first | assumption | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    linarith
  filter_upwards [hh,dust_linear (a := 0.007) (by norm_num) (0.245*b),eventually_ge_atTop 0]
    with X ht hs hx
  rw [neg_mul 0.245] at ht ⊢
  linarith only [ht,hs,dust_anti hx (show 0.007 ≤ b by linarith)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_anchored (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      ∃ D, Anchored sh D ∧ ((sh.rect \ D).card:ℝ) ≤ exp ((-0.24*b)*X) * (P.card:ℝ)^2 := by
  filter_upwards [marked_budget hb,references_for_safe,safe_discard b] with X he h h' P F sh
  let A := sh.rect.filter (Safe sh)
  have hs : A ⊆ sh.rect := filter_subset ..
  have hd := h' P F sh (sh.rect \ A) (sdiff_subset.trans sh.rect_off)
    (fun _ h ht => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩))
  obtain ⟨D,hu,hD,hw⟩ := h P F b sh A hs (fun _ h => (mem_filter.mp h).2)
  refine ⟨D,hD,le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩
  have hx := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hD.cross)
  have hy := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hu)
  have hz := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hx hy hz
  linarith only [hx, hy, hz, hd, hw, sh.sparse_diagonal, Nat.cast_nonneg (α := ℝ) P.card]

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
theorem Paired.take_out (h : Paired F I) (hp : p₀ ∈ I) :
    ∃ J : Finset (Place F.K), Paired F J ∧ p₀ ∉ J ∧ F.mirror.act p₀ ∉ J ∧
       I = insert p₀ (insert (F.mirror.act p₀) J) ∧ J.card < I.card := by
  let J := I \ {p₀,F.mirror.act p₀}
  have hx : ∀ p ∈ J, p ∈ I ∧ p ≠ p₀ ∧ p ≠ F.mirror.act p₀ := by
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    exact ⟨ht,fun he => hn (mem_insert.mpr (.inl he)),
      fun he => hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
  have hk : p₀ ∉ J := fun h => (hx _ h).2.1 rfl
  have hl : F.mirror.act p₀ ∉ J := fun h => (hx _ h).2.2 rfl
  refine ⟨J,⟨?_,fun _ ht => h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
  · intro p ht
    obtain ⟨ht,h₁,h₂⟩ := hx _ ht
    refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
    rcases mem_insert.mp he with he|he
    · exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
    exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
  · have hs : {p₀,F.mirror.act p₀} ⊆ I :=
      insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
    exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
  exact card_lt_card ⟨sdiff_subset,fun he => hk (he hp)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Half.extend (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I) := by
  constructor
  · have hs : I.image F.mirror.act ⊆ J := h.full ▸ subset_union_right
    rw [image_insert,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hp => (mem_insert.mp hp).elim hne.symm (fun hh => hn (hs hh)),
      fun hp => hq (h.sub hp),h.separate⟩
  rw [image_insert,h.full]
  ext p
  simp only [mem_insert,mem_union]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Half.extend' (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I) := by
  have hh := h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
  rwa [F.mirror.inv,insert_comm] at hh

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
def missing (F : StableField) (p : Place F.K) (D : Finset Segment) :=
  D.filter fun s => ¬ agrees F s p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_first (F : StableField) (I : Finset (Place F.K)) (p : Place F.K)
    (D : Finset Segment) :
    survivors F (insert p I) D = survivors F I (missing F p D) := by
  apply Finset.ext
  intro s
  simp only [survives_iff,passes,forall_mem_insert,missing,mem_filter]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def halfWeight (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  (1/2:ℝ)^(markedAt F I s).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_insert (h : p₀ ∉ I) :
    halfWeight F (insert p₀ I) s =
      if agrees F s p₀ then halfWeight F I s / 2 else halfWeight F I s := by
  unfold halfWeight markedAt
  rw [filter_insert]
  have hn : p₀ ∉ I.filter (agrees F s) := fun hp => h (mem_filter.mp hp).1
  split
  · rw [card_insert_of_notMem hn,pow_succ]; ring
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avoid_mid (hp : p₀ ∉ I) (hq : q₀ ∉ I) (hne : q₀ ≠ p₀) (D : Finset Segment) :
    (∑ s ∈ missing F p₀ D, halfWeight F I s) + (∑ s ∈ missing F q₀ D, halfWeight F I s) ≤
      2 * ∑ s ∈ D, halfWeight F (insert p₀ (insert q₀ I)) s := by
  have hn : p₀ ∉ insert q₀ I := by simp [hp,hne.symm]
  rw [missing,missing,sum_filter,sum_filter,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [half_insert hn,half_insert hq]
  have ht : 0 ≤ halfWeight F I s := by unfold halfWeight; positivity
  split_ifs <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_avoidance (h : Paired F I) (D : Finset Segment) :
    ∃ J, Half F I J ∧ ((survivors F J D).card:ℝ) ≤ ∑ s ∈ D, halfWeight F I s := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨∅,⟨by simp,by simp⟩,by simp [survivors,halfWeight,markedAt]; exact card_filter_le ..⟩
    obtain ⟨K,hk,hn,hq,he,hl⟩ := h.take_out hp
    have ht : K ⊂ I := ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
      ⟨p,hp,hn⟩
    have hm := avoid_mid hn hq (h.moved _ hp) D
    rw [← he] at hm
    obtain ⟨J,hj,hj'⟩ := ih K ht hk (missing F p D)
    obtain ⟨J',ha,ha'⟩ := ih K ht hk (missing F (F.mirror.act p) D)
    rcases le_total ((survivors F J (missing F p D)).card:ℝ)
        (survivors F J' (missing F (F.mirror.act p) D)).card with hy|hy
    · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
      rw [choose_first]; linarith only [hm,hj',ha',hy]
    refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
    rw [choose_first]; linarith only [hm,hj',ha',hy]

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
theorem fraction_split (j : ℕ) (x : ℝ) :
    (1/2:ℝ)^j ≤ exp (-x)^2 + exp x * (0.36:ℝ)^j := by
  have hp : 0 ≤ (1/2:ℝ)^j := by positivity
  rcases le_total ((1/2:ℝ)^j) (exp (-x)^2) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  rw [← div_le_iff₀' (exp_pos x),div_eq_inv_mul,← exp_neg]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) ?_
  rw [← pow_succ',pow_right_comm,pow_right_comm 0.36]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_charge (F : StableField) (I : Finset (Place F.K)) (hd : D ⊆ P ×ˢ P) (x : ℝ) :
    ∑ s ∈ D, halfWeight F I s ≤ D.card * exp (-x)^2 +
      exp x * totalWeight F I (noExtra F.K) P P 0.36 := by
  simp only [totalWeight,weight_empty,one_mul]
  have hm := sum_le_sum (s := D) (fun s _ => fraction_split (markedAt F I s).card x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum] at hm
  refine hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
  exact sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moment_limit (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X)
      (I : Finset (Place F.K)), Windowed sh I →
      totalWeight F I (noExtra F.K) P P 0.36 ≤
        (exp (-(0.64*volume I)) + 2*exp (-(b*X))) * (P.card:ℝ)^2 := by
  filter_upwards [sample_estimate b,window_price hb,dust_linear (a := 0.00007) (by norm_num) b]
    with X he hw hx P F sh I hi
  have ht := he _ _ sh _ _ _ (hw _ _ sh _ hi) P Subset.rfl P Subset.rfl 0.36 (by
    constructor <;> norm_num)
  rw [main_empty,mul_one,show (1:ℝ)-0.36 = 0.64 by norm_num] at ht
  rw [neg_mul] at hx
  have hh := (dust_anti sh.xp (by norm_num : (0.00007:ℝ) ≤ 0.35)).trans hx
  linarith only [(le_abs_self _).trans ht,
    mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ)),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (P.card:ℝ))]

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
theorem mark_price (t m : ℝ) (ht : 0 ≤ t) (hm : m ≤ t) :
    exp (-0.24*t) * exp (-((0.14*m - 0.005*t)))^2 +
      exp ((0.14*m - 0.005*t)) * (exp (-(0.64*m)) + 2*exp (-t)) ≤
        4*exp (-0.005*t) * exp (-(m/2)) := by
  let a := exp ((-0.005*t) + -(m/2))
  have ha : exp (-0.24*t) * exp (-((0.14*m - 0.005*t)))^2 ≤ a := by
    rw [sq,← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hb : exp ((0.14*m - 0.005*t)) * exp (-(0.64*m)) ≤ a := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hc : exp ((0.14*m - 0.005*t)) * exp (-t) ≤ a := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  rw [mul_assoc 4,← exp_add]
  change _ ≤ 4*a
  linarith only [ha,hb,hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mark_charge (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      Mild sh → ∀ D ⊆ P ×ˢ P, (D.card:ℝ) ≤ exp ((-0.24*b)*X) * (P.card:ℝ)^2 →
      ∑ s ∈ D, halfWeight F (tests sh) s ≤
        0.01 * exp (-(volume (tests sh)/2)) * (P.card:ℝ)^2 := by
  filter_upwards [moment_limit hb,small_constant (a := 0.005*b) (C := 0.0025)
    (by linarith) (by norm_num),eventually_ge_atTop 13] with X ht he hx P F sh hm D hd hh
  have hy := hm.total (tests_fit sh).range
  have h₁ := mark_price (b*X) (volume (tests sh))
    (mul_nonneg (by linarith) sh.xp) (by linarith)
  have h₂ : 4*exp (-0.005*(b*X)) ≤ 0.01 := by
    rw [← mul_assoc (-0.005), neg_mul 0.005 b]
    linarith
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (P.card:ℝ))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (sq_nonneg _))
  refine (half_charge F (tests sh) hd ((0.14*volume (tests sh) - 0.005*(b*X)))).trans ?_
  rw [mul_assoc (-0.24)] at hh
  have hk := ht P F sh _ (tests_fit sh)
  linarith only [h₃,mul_le_mul_of_nonneg_right hh (sq_nonneg (exp (-((0.14*volume (tests sh) - 0.005*(b*X)))))),
    mul_le_mul_of_nonneg_left hk (exp_pos ((0.14*volume (tests sh) - 0.005*(b*X)))).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem chosen_side (hb : 1000 < b) :
    ∀ᶠ X in atTop, ∀ (P : Finset ℂ) (F : StableField) (sh : CrossScene P F b X),
      Mild sh → ∃ (I : Finset (Place F.K)) (D : Finset Segment),
        Half F (tests sh) I ∧ Anchored sh D ∧
        (((accepted F I P ∩ sh.rect) \ D).card:ℝ) ≤ 0.01 * passingRate I * (P.card:ℝ)^2 := by
  filter_upwards [mark_charge hb,choose_anchored hb] with X ht he P F sh hm
  obtain ⟨D,hd,hh⟩ := he P F sh
  have hx := ht P F sh hm (sh.rect \ D) (sdiff_subset.trans sh.rect_sub) hh
  obtain ⟨I,hi,hj⟩ := choose_avoidance (tests_paired sh) (sh.rect \ D)
  have hp : (accepted F I P ∩ sh.rect) \ D = survivors F I (sh.rect \ D) := by
    ext s
    constructor
    · intro h
      obtain ⟨ha, hn⟩ := mem_sdiff.mp h
      obtain ⟨hu, hv⟩ := mem_inter.mp ha
      exact survives_iff.mpr ⟨mem_sdiff.mpr ⟨hv, hn⟩, (survives_iff.mp hu).2⟩
    intro h
    obtain ⟨ha, hh⟩ := survives_iff.mp h
    obtain ⟨hu, hv⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨survives_iff.mpr ⟨sh.rect_sub hu, hh⟩, hu⟩, hv⟩
  refine ⟨I,D,hi,hd,?_⟩
  rw [hp]
  rw [hi.balance,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hx
  exact hj.trans hx

end BiInitial

end Signal
end Erdos89.Rotation

end
end
