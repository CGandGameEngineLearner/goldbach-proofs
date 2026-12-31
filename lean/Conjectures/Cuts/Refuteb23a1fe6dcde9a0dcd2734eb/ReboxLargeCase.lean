import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxCommonModel

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: obtain mixed boxes from the same large-discriminant estimates.
-/

/- LargeCase -/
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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def baseSet (Z : ℝ) := (Terminal.below F.K (highMark X)).filter (a₁.Records Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def baseIdeal (Z : ℝ) (u : ℂ) := prescribed (a₁.baseSet Z) (plus F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def code (Z : ℝ) (u : ℂ) := (a₁.baseIdeal Z u,flags F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def variableSet (Z : ℝ) (u : ℂ) :=
  a₁.ordinary.filter fun p => Z < log (primeSize p) ∧ 1 ≤ Descent.step F u p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_base : p₀ ∈ a₁.baseSet Z ↔ log (primeSize p₀) ≤ highMark X ∧ a₁.Records Z p₀ := by
  rw [baseSet,mem_filter,Terminal.below_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_variable : p₀ ∈ a₁.variableSet Z u ↔ p₀ ∈ a₁.ordinary ∧
    Z < log (primeSize p₀) ∧ 1 ≤ Descent.step F u p₀ := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_eq (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀)
    (he : a₁.tag Z c = a₁.tag Z c') :
    a₁.code Z (rotation c) = a₁.code Z (rotation c') := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  refine Prod.ext ?_ hr
  change a₁.baseIdeal Z (rotation c) = a₁.baseIdeal Z (rotation c')
  apply Subtype.ext
  refine ord_ext (nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property)
    (nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property) (fun p => ?_)
  rw [baseIdeal,baseIdeal,prescribed_order,prescribed_order]
  split
  next hp =>
    have h := a₁.in_base.mp hp
    rw [plus,plus,a₁.duo_eq hc hc' hl h.1 h.2]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_card (hs : S ⊆ a₁.pairs S₀)
    (hh : (((a₁.safe S₀).image (a₁.record Z)).card:ℝ) ≤ C) :
    (((S.image rotation).image (a₁.code Z)).card:ℝ) ≤ C^2 * (2*(exp (10*old X)+2+3)+1)^F.degree := by
  rw [image_image]
  exact Orders.determined_card (fun _ hc _ hc' he => a₁.code_eq (hs hc) (hs hc') he)
    (a₁.tag_count hs hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordered (hc : c ∈ a₁.pairs S₀) (hp : p₀ ∈ a₁.ordinary) :
    Descent.step F (rotation c) p₀ ≤ Descent.step F (vec c.2) p₀ := by
  have h := a₁.good (a₁.pair_left hc)
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc)]
  exact sub_le_self _ (a₁.natural (vec_product h.mem) h.ne (a₁.ordinary_iff.mp hp).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem single (hc : c ∈ a₁.pairs S₀) (hp : p₀ ∈ a₁.ordinary)
    (hz : exp (0.1*X) < log (primeSize p₀)) :
    Descent.step F (rotation c) p₀ ≤ 1 := by
  refine (a₁.ordered hc hp).trans ?_
  exact Int.lt_add_one_iff.mp (lt_of_not_ge fun h =>
    (a₁.light (a₁.pair_right hc)).squarefree ⟨p₀,hp,hz,h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rotation_profile (ha : Abundant P F (old X)) (ht : Half F (Main P F (old X)) S₀)
    (hc : c ∈ a₁.pairs S₀) (hz : exp (0.1*X) ≤ Z) :
    Profile (a₁.baseIdeal Z (rotation c)).val (rotation c) (a₁.variableSet Z (rotation c)) := by
  have hu := a₁.angle hc
  refine ⟨hu.field,hu.unit,nonZeroDivisors.ne_zero (a₁.baseIdeal _ _).property,fun p => ?_⟩
  rw [baseIdeal,prescribed_order,bit]
  by_cases h : log (primeSize p) ≤ highMark X
  · by_cases he : a₁.Records Z p
    · have hn : p ∉ a₁.variableSet Z (rotation c) := by
        intro hp
        have hr := a₁.in_variable.mp hp
        exact he.elim (a₁.ordinary_iff.mp hr.1).1 (not_le.mpr hr.2.1)
      rw [if_pos (a₁.in_base.mpr ⟨h,he⟩),if_neg hn,add_zero]
    have h₁ := a₁.ordinary_iff.mpr ⟨fun hh => he (.inl hh),h⟩
    have h₂ : Z < log (primeSize p) := lt_of_not_ge fun hh => he (.inr hh)
    have hh := a₁.single hc h₁ (hz.trans_lt h₂)
    rw [if_neg (show p ∉ a₁.baseSet Z from fun hp => he (a₁.in_base.mp hp).2),zero_add,plus]
    simp only [a₁.in_variable,h₁,h₂,true_and]
    split <;> omega
  have he := a₁.high_fixed ha ht hc (lt_of_not_ge h)
  rw [if_neg (show p ∉ a₁.baseSet Z from fun hp => h (a₁.in_base.mp hp).1),
    if_neg (show p ∉ a₁.variableSet Z (rotation c) from fun hp =>
      h (a₁.ordinary_iff.mp (a₁.in_variable.mp hp).1).2),plus,he]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem variable_count (Z : ℝ) (hc : c ∈ a₁.pairs S₀) :
    (a₁.variableSet Z (rotation c)).card ≤ F.degree * expLen X := by
  refine le_trans (card_le_card ?_) (a₁.light (a₁.pair_right hc)).few
  intro p hp
  obtain ⟨h,_,hl⟩ := a₁.in_variable.mp hp
  exact mem_filter.mpr ⟨h,hl.trans (a₁.ordered hc h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem variable_price (Z : ℝ) (hc : c ∈ a₁.pairs S₀) :
    price (a₁.variableSet Z (rotation c)) ≤ exp (0.005*X)*highMark X := by
  refine (norm_price (fun _ h => (a₁.ordinary_iff.mp (a₁.in_variable.mp h).1).2)).trans
    (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (a₁.variable_count _ hc)) ?_) (exp_pos _).le)
  rw [Nat.cast_mul]
  refine (mul_le_mul a₁.dim (len_le X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [a₁.pos]

end WindowData

end Rebox

end Terminal

end Wide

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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flag_cost :
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, (d:ℝ) ≤ exp (0.00001*X) →
      (2*(exp (10*old X)+2+3)+1)^d ≤ big 0.001 X ∧
      (2*exp 1 + 1)^d ≤ big 0.001 X := by
  apply uniform_nat (by norm_num)
  intro f hf
  have h : ∀ᶠ X : ℝ in atTop, (2*(exp (100000*X)+2+3)+1)^(f X) ≤ big 0.001 X := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [h,eventually_ge_atTop 1] with X hx ht
  rw [old,show (10:ℝ)*(10000*X)=100000*X by ring]
  refine ⟨hx,le_trans ?_ hx⟩
  apply pow_le_pow_left₀ (by positivity)
  linarith only [exp_le_exp.mpr (by linarith : (1:ℝ) ≤ 100000*X)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_limits (ha : 0.025 ≤ a) (hc : 0.051 < d) (hd : a+0.012 < d) (he : d < b) :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)} {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (((S.image rotation).image (a₁.code (exp (a*X)))).card:ℝ) ≤ big b X := by
  have h : ∀ᶠ X : ℝ in atTop, big d X^2*big 0.001 X ≤ big b X := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [registerLimit ha hc hd,flag_cost,h] with X hl hf ht P F a₁ S₀ S hs
  exact (a₁.code_card hs (hl a₁ (Subset.refl _))).trans
    ((mul_le_mul_of_nonneg_left (hf _ a₁.dim).1 (sq_nonneg _)).trans ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_agree (ha : Abundant P F (old X)) (ht : Half F (Main P F (old X)) S₀)
    (hc : c ∈ a₁.pairs S₀) (hc' : c' ∈ a₁.pairs S₀) (hz : exp (0.1*X) ≤ Z)
    (he : a₁.code Z (rotation c) = a₁.code Z (rotation c'))
    (hi : (packet (a₁.variableSet Z (rotation c)) 1).val =
      (packet (a₁.variableSet Z (rotation c')) 1).val) :
    rates F (rotation c) = rates F (rotation c') := by
  have h : a₁.baseIdeal Z (rotation c) = a₁.baseIdeal Z (rotation c') :=
    congrArg Prod.fst he
  have hh := a₁.rotation_profile ha ht hc hz
  rw [h] at hh
  exact profile_same a₁.ctx.nonreal hh (a₁.rotation_profile ha ht hc' hz) hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_profile (ha : 0.1 ≤ a) (hb : a ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      ∀ {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (∀ c ∈ S, price (a₁.variableSet (exp (a*X)) (rotation c)) ≤ exp X) →
      SmallList X S := by
  have he : ∀ᶠ X : ℝ in atTop, big 1.03 X * (big 1.01 X * big 0.001 X) ≤ big 1.1 X := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [code_limits (a:=a) (d:=1.02) (b:=1.03) (by linarith)
      (by norm_num) (by linarith) (by norm_num),
    old_top.eventually bi_abundant,count_packets,flag_cost,he] with X hl hab hp hf he P F a₁ S₀ ht S hs hh
  have hz : exp (0.1*X) ≤ exp (a*X) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha a₁.pos)
  have hk := hl a₁ hs
  rw [image_image] at hk
  refine le_trans (image_by rotation hk (mul_nonneg (big_pos' ..).le (big_pos' ..).le) ?_) he
  intro V hv hv'
  refine image_by rotation (hp F a₁.dim V (fun c => a₁.variableSet (exp (a*X)) (rotation c))
    (fun _ h => hh _ (hv h))) (big_pos' ..).le ?_
  intro U hu hu'
  refine le_trans (order_flag_size (F:=F) ?_ ?_ ?_) (hf _ a₁.dim).2
  · intro u h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    have hm := a₁.angle (hs (hv (hu hc)))
    exact ⟨hm.field,hm.ne⟩
  · intro u h v h'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact code_agree (hab a₁.ctx) ht (hs (hv (hu hc))) (hs (hv (hu hq))) hz
      (hv' _ (hu hc) _ (hu hq)) (hu' _ hc _ hq)
  intro u h v h'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
  exact congrArg Prod.snd (hv' _ (hu hc) _ (hu hq))

end Rebox

end Terminal

end Wide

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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev midMark (X : ℝ) := exp (0.1*X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_profiles :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      exp (0.8*X) ≤ delta F.K →
      ∀ {S : Finset Comparison}, S ⊆ a₁.pairs S₀ →
      (∀ c ∈ S, exp X ≤ price (a₁.variableSet (midMark X) (rotation c))) →
      (∑ u ∈ S.image rotation, exp (-price (a₁.variableSet (midMark X) u))) ≤ dust 0.4 X := by
  have he : ∀ᶠ X : ℝ in atTop, exp (0.005*X)*highMark X ≤ big 0.01 X := by
    unfold highMark; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  have hj : ∀ᶠ X : ℝ in atTop, big 0.14 X * dust 0.5 X ≤ dust 0.4 X := by ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [Descent.weighted,old_top.eventually bi_abundant,code_limits (a:=0.1) (d:=0.12)
    (b:=0.14) (by norm_num) (by norm_num) (by norm_num) (by norm_num),he,hj,
    big_bound (by norm_num : (0:ℝ)<0.01) 30000]
    with X hw ha hc he hj hm P F a₁ S₀ ht hd S hs hh
  have h₁ : (F.degree:ℝ) ≤ exp (0.001*X) :=
    a₁.dim.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) a₁.pos))
  have h₂ : delta F.K ≤ big 0.01 X := a₁.ctx.room.disc.trans (by
    rw [old,show (3:ℝ)*(10000*X) = 30000*X by ring]; exact hm)
  have h₃ : ((F.degree*expLen X:ℕ):ℝ) ≤ exp (0.005*X) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul a₁.dim (len_le X) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]; linarith [a₁.pos]
  refine le_trans (sum_group (hc a₁ hs) (dust_pos ..).le ?_) hj
  intro y _ V hv hy
  refine hw F h₁ a₁.ctx.nonreal hd h₂ _ h₃ V y.1.val (a₁.variableSet (midMark X)) ?_ ?_ ?_ ?_
  · intro u hu v hv'
    exact congrArg Prod.snd ((hy u hu).trans (hy v hv').symm)
  · intro u hu
    have h : a₁.baseIdeal (midMark X) u = y.1 := congrArg Prod.fst (hy u hu)
    rw [← h]
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact a₁.rotation_profile (ha a₁.ctx) ht (hs hc) le_rfl
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
    exact a₁.variable_count _ (hs hc)
  intro u hu
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hv hu)
  exact ⟨hh _ hc,(a₁.variable_price _ (hs hc)).trans he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem WindowData.priced (a₁ : WindowData P F X) (hc : c ∈ a₁.pairs S₀) :
    countReturns P (rotation c) ≤
      volumeLoss X * P.card * exp (-price (a₁.variableSet Z (rotation c))) := by
  have ha := a₁.angle hc
  have hp : price (a₁.variableSet Z (rotation c)) ≤ exp (1400000*X) := by
    refine (a₁.variable_price _ hc).trans ?_
    rw [highMark,← exp_add,exp_le_exp]; linarith [a₁.pos]
  let V := returns P (rotation c)
  have hr : V.card = (V.image (rotation c * ·)).card :=
    (card_image_of_injective _ (mul_right_injective₀ ha.ne)).symm
  rw [countReturns,hr]
  refine a₁.difference_limit (fun p h => (a₁.ordinary_iff.mp (a₁.in_variable.mp h).1).1) hp
    (image_subset_iff.mpr fun x h => (mem_filter.mp h).2.2) ?_
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx',hn,_⟩ := mem_filter.mp hx
  refine ⟨mul_ne_zero ha.ne hn,fun p h => ?_⟩
  obtain ⟨hs,_,ho⟩ := a₁.in_variable.mp h
  rw [step_mul ha.field (a₁.diff_field hx') ha.ne hn]
  exact ho.trans (le_add_of_nonneg_right (a₁.natural hx' hn (a₁.ordinary_iff.mp hs).1))

end Rebox

end Terminal

end Wide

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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_short :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      exp (0.8*X) ≤ delta F.K → Short P F X (a₁.safe S₀) := by
  have h : ∀ᶠ X : ℝ in atTop, volumeLoss X * dust 0.4 X ≤ dust 0.15 X := by
    unfold volumeLoss Initial.budget; ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [weighted_profiles,short_profile (a:=0.1) le_rfl (by norm_num),h]
    with X hw hs h P F a₁ S₀ ht hd
  let S := a₁.pairs S₀
  let A := S.filter fun c => price (a₁.variableSet (midMark X) (rotation c)) ≤ exp X
  have ha : A ⊆ a₁.pairs S₀ := filter_subset ..
  refine ⟨A,ha,hs a₁ ht ha (fun _ h => (mem_filter.mp h).2),?_⟩
  have he := hw a₁ ht hd (sdiff_subset : S \ A ⊆ a₁.pairs S₀)
    (fun c hc => le_of_not_ge fun hp =>
      (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hp⟩))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  exact a₁.priced (mem_sdiff.mp hc).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_case :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X),
      exp (0.8*X) ≤ delta F.K →
      Bounds.CrossYields a₁.ctx.red a₁.ctx.blue F X (1 - exp (-0.03*X)) := by
  filter_upwards [large_short,high_data,model_transfer] with X hs hh hm P F a₁ hd
  obtain ⟨T,ht⟩ := Terminal.select F (L P.card) (exp (100*old X))
  exact hm a₁ ht (hh a₁ ht (hs a₁ ht hd))

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- Supplement -/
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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def supplement := a₁.ordinary.filter fun p => exp X < log (primeSize p) ∧ F.mirror.act p ≠ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_supplement : p₀ ∈ a₁.supplement ↔
    p₀ ∈ a₁.ordinary ∧ exp X < log (primeSize p₀) ∧ F.mirror.act p₀ ≠ p₀ := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem paired : Paired F a₁.supplement := by
  refine ⟨?_,fun _ hp => (a₁.in_supplement.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := a₁.in_supplement.mp hp
  rw [a₁.in_supplement,a₁.ordinary_iff,F.mirror.size,F.mirror.inv p,a₁.mirror_iff]
  exact ⟨a₁.ordinary_iff.mp h₁,h₂,h₃.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choice : ∃ T, Half F a₁.supplement T :=
  (choose_avoidance a₁.paired ∅).imp fun _ h => h.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem supplement_disjoint (hs : Half F (Main P F (old X)) S₀) (ht : Half F a₁.supplement T₀) :
    Disjoint T₀ S₀ := by
  apply disjoint_left.mpr
  intro p hp h
  have hi : highMark X < log (primeSize p) := by
    rw [← high_eq]
    exact (swap_iff.mp (hs.sub h)).1
  exact hi.not_ge (a₁.ordinary_iff.mp (a₁.in_supplement.mp (ht.sub hp)).1).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem passed_zero (ht : Half F a₁.supplement T₀) (h : s ∈ pass F T₀ P)
    (hn : vec s ≠ 0) (hp : p₀ ∈ T₀) : Descent.step F (vec s) p₀ = 0 := by
  have hu := a₁.natural (vec_product (mem_pass.mp h).1) hn
    (a₁.ordinary_iff.mp (a₁.in_supplement.mp (ht.sub hp)).1).1
  have hl : ¬1 ≤ Descent.step F (vec s) p₀ :=
    fun hh => (mem_pass.mp h).2 p₀ hp (.inr hh)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extra_fixed (ht : Half F a₁.supplement T₀) (hc : c ∈ a₁.pairs S₀)
    (h₁ : c.1 ∈ pass F T₀ P) (h₂ : c.2 ∈ pass F T₀ P) :
    a₁.variableSet (exp X) (rotation c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp,hl,hu⟩ := a₁.in_variable.mp h
  have he := by_length a₁.ctx.room a₁.ctx.nonreal (a₁.pairs_all hc) p
  rw [by_rotation a₁.ctx.room (a₁.pairs_all hc)] at hu
  have hh {q : Place F.K} (hq : q ∈ T₀) :
      Descent.step F (vec c.1) q = Descent.step F (vec c.2) q := by
    rw [a₁.passed_zero ht h₁ (a₁.good (a₁.pair_left hc)).ne hq,
      a₁.passed_zero ht h₂ (a₁.good (a₁.pair_right hc)).ne hq]
  by_cases hs : F.mirror.act p = p
  · rw [hs] at he
    omega
  by_cases hq : p ∈ T₀
  · have := hh hq
    omega
  have := hh (ht.other (a₁.in_supplement.mpr ⟨hp,hl,hs⟩) hq)
  omega

end WindowData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev joint (F : StableField) (S₀ T₀ : Finset (Place F.K)) (P : Finset ℂ) :=
  pass F S₀ P ∩ pass F T₀ P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extra_short :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Half F a₁.supplement T₀ → Short P F X (joint F S₀ T₀ P ∩ a₁.safe S₀) := by
  filter_upwards [short_profile (a:=1) (by norm_num) le_rfl] with X h P F a₁ S₀ T₀ hs ht
  refine ⟨_,Subset.rfl,h a₁ hs (comparisons_mono inter_subset_right _) ?_,?_⟩
  · intro c hc
    obtain ⟨h₁,h₂,he⟩ := mem_comparisons.mp hc
    have hc' := (comparisons_mono inter_subset_right (shade P F)) hc
    rw [one_mul,a₁.extra_fixed ht hc' (mem_inter.mp (mem_inter.mp h₁).1).2
      (mem_inter.mp (mem_inter.mp h₂).1).2,price,sum_empty]
    exact (exp_pos _).le
  rw [sdiff_self]
  unfold Negligible
  rw [show (⊥ : Finset Comparison) = ∅ from rfl,image_empty,sum_empty]
  exact mul_nonneg (dust_pos ..).le (Nat.cast_nonneg _)

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation
end
end


/- SupplementRate -/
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

namespace Signal
open Erdos89.Spatial
variable {α : Type}

open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {a₀ : Survey P F X} {V₀ : Finset (𝓞 F.K)}

variable {a₁ : WindowData P F X} {B₁ : Finset ℂ} {D₁ E₁ : Finset Segment} {w₁ r₁ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moderate_threshold :
    ∀ᶠ X : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ exp (0.00001*X) →
      delta F.K ≤ exp (0.8*X) → PrimeMass.threshold F (delta F.K) ≤ exp X := by
  have he : ∀ᶠ X : ℝ in atTop, exp (0.00001*X) * (exp (0.00001*X)+2+
      exp (0.00001*X)*(3*exp (0.8*X)+10)) ≤ exp (1*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [he] with X he F hd hh
  rw [one_mul] at he
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 3)) le_rfl) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) ?_
  exact le_trans (by gcongr) he

structure Medium (a₁ : WindowData P F X) (T₀ : Finset (Place F.K)) : Prop where
  test : ∀ p ∈ T₀, p ∉ a₁.exceptSet ∧ exp X < log (primeSize p) ∧ log (primeSize p) ≤ highMark X
  volume : Initial.volume T₀ ≤ (999999*X+13)/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem medium_event :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {T₀ : Finset (Place F.K)}, Half F a₁.supplement T₀ →
      delta F.K ≤ exp (0.8*X) → Medium a₁ T₀ := by
  filter_upwards [moderate_threshold] with X hd P F a₁ T₀ ht hh
  have hr (p) (hp : p ∈ a₁.supplement) :
      p ∉ a₁.exceptSet ∧ exp X < log (primeSize p) ∧ log (primeSize p) ≤ highMark X := by
    obtain ⟨h₁,h₂,_⟩ := a₁.in_supplement.mp hp
    have h := a₁.ordinary_iff.mp h₁
    exact ⟨h.1,h₂,h.2⟩
  refine ⟨fun p hp => hr _ (ht.sub hp),?_⟩
  have h₁ := one_le_exp_iff.mpr a₁.pos
  have h₂ := exp_le_exp.mpr (show X ≤ 1000000*X by linarith [a₁.pos])
  have h₃ := vol_interval (hd _ a₁.dim hh) h₁ h₂ (S₀:=a₁.supplement)
    (fun _ h => ⟨(hr _ h).2.1.le,(hr _ h).2.2⟩)
  rw [ht.balance,← exp_sub,log_exp] at h₃
  linarith only [h₃]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Medium.rate (h : Medium a₁ T₀) :
    1 ≤ factor X * passingRate T₀ := by
  rw [factor,passingRate,← exp_add,one_le_exp_iff]
  linarith only [a₁.large,h.volume]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_data :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {S₀ T₀ : Finset (Place F.K)}, Half F (Main P F (old X)) S₀ →
      Half F a₁.supplement T₀ → Medium a₁ T₀ →
      approximate P (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) X →
        SieveData a₁ S₀ (joint F S₀ T₀ P) (passingRate S₀*passingRate T₀) := by
  filter_upwards [old_top.eventually bi_abundant,extra_short,eventually_ge_atTop 200]
    with X ha hu hx P F a₁ S₀ T₀ hs ht hm he
  have h := (ha a₁.ctx).scale
  have hl : exp (100*old X) ≤ L P.card :=
    h.log_cap.trans (div_le_self a₁.ctx.Lpos.le (by norm_num))
  have h₁ := half_density (a₁.ctx.room.interval h.high (swap_range _ _ _)) hl hs
  rw [log_exp,old] at h₁
  refine ⟨inter_subset_left,mul_pos (omega_pos _) (omega_pos _),?_,?_,he,hu a₁ hs ht⟩
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (omega_pos _).le hm.rate
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (omega_pos _).le)
  rw [passingRate,← exp_add,exp_le_exp]
  linarith only [hm.volume,hx]

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation
end
end


/- WindowSpectrum -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni

variable {P U V : Finset ℂ} {X : ℝ} {F : StableField}
    {χ ψ : Frequency F} {𝒳 : Finset (Frequency F)}

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Eligible (χ : Frequency F) : Prop :=
  ∃ I : NZ F.K, allowed a₁.toSurvey I ∧ logN I.val ≤ exp (1100000*X) ∧
    χ ∈ Wide.spectrum I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def toneAt (χ : Frequency F) (x : ℂ) := wave χ (dil a₁.mult x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_phase (h : a₁.Eligible χ) : Phase (multiples F a₁.mult) (a₁.toneAt χ) := by
  obtain ⟨I,_,_,hi⟩ := h
  have hφ := spectrum_phase hi
  refine ⟨fun _ => hφ.unit _,?_⟩
  intro x hx y hy
  unfold toneAt dil
  rw [mul_add]
  exact hφ.add _ hx _ hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tones_apart (h : a₁.Eligible χ) (h' : a₁.Eligible ψ) (he : χ ≠ ψ) :
    ∃ z ∈ a₁.shell, 1 ≤ ‖a₁.toneAt χ z - a₁.toneAt ψ z‖ := by
  have hψ := a₁.tone_phase h'
  obtain ⟨I,hi,hi',hm⟩ := h
  obtain ⟨J,hj,hj',hn⟩ := h'
  have hc : χ/ψ ∈ Wide.spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply he
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨r,hr⟩ := far hfn
  have hs : sizeI (I*J) ≤ big 1400000 X := by
    rw [← log_le_log_iff (sizeI_pos _) (big_pos' ..),big,log_exp]
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    have ht : 2*exp (1100000*X) ≤ exp (1400000*X) := by
      rw [show 1400000*X = 300000*X+1100000*X by ring, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [a₁.large,add_one_le_exp (300000*X)])
        (exp_pos _).le
    linarith only [hi',hj',ht]
  have hall := a₁.full (I₀:=I*J) (IsCoprime.mul_right hi hj) hs
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (hall.symm ▸ mem_univ r :
    r ∈ a₁.shell.image (readAt a₁.toSurvey (I*J)))
  have ef : a₁.toneAt χ z / a₁.toneAt ψ z = f r := by
    unfold toneAt wave
    rw [← AddChar.div_apply',← hf,ext_apply,← hz']
    rfl
  have hp := hψ.unit z
  have hne : a₁.toneAt ψ z ≠ 0 := norm_ne_zero_iff.mp (hp.symm ▸ one_ne_zero)
  refine ⟨z,hz,?_⟩
  rw [← ef,div_sub_one hne,norm_div,hp,div_one] at hr
  exact hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_cancel (h : a₁.Eligible χ) (h' : a₁.Eligible ψ) (he : χ ≠ ψ) :
    Signal.overlap a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ) ≤ 1 / (amp 1500000 X:ℝ) := by
  have r := a₁.control
  have h0 := r.sub r.zero
  rw [le_div_iff₀' (lt_of_lt_of_le zero_lt_one r.large)]
  by_contra! hbig
  obtain ⟨z,hz,hh⟩ := a₁.tones_apart h h' he
  have ht := close_on r.smooth r.large r.inB ⟨_,r.sub' h0⟩ h0
    (fun _ hm => r.inB _ (r.sub' hm)) (a₁.tone_phase h) (a₁.tone_phase h') hbig.le hz
  exact (hh.trans ht).not_gt ((div_lt_one (by linarith [r.large])).mpr (by linarith [r.large]))

end WindowData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eligible_card :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {𝒳 : Finset (Frequency F)}, (∀ χ ∈ 𝒳, a₁.Eligible χ) →
      (𝒳.card:ℝ) ≤ amp 1500000 X := by
  have h₁ : ∀ᶠ X : ℝ in atTop, 10000 * exp (30000*X)^4 ≤ exp (1200000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ X : ℝ in atTop, 16*exp (1100000*X) ≤ exp (1200000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ X : ℝ in atTop,
      exp (1200000*X)+4*exp (30000*X)^2 ≤ exp (1500000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,h₃] with X hl ht hu P F a₁ 𝒳 h
  have e : 3*old X = 30000*X := by unfold old; ring
  let rm := a₁.ctx.room
  have env : Span F (exp (30000*X)) (exp (1200000*X)) :=
    ⟨e ▸ rm.min,e ▸ rm.disc,e ▸ rm.dim,hl⟩
  have hh : ∀ χ ∈ 𝒳, Wide.Short (exp (1200000*X)) χ := by
    intro χ hχ
    obtain ⟨I,_,hi,hI⟩ := h χ hχ
    exact ⟨I,by linarith only [hi,ht],hI⟩
  have hs := env.spectrum_bound hh (singleton_subset_iff.mpr
    (cube_zero F (exp_pos _).le)) (fun _ => 1)
  simp only [sum_singleton,one_mul,norm_one,one_pow,mul_one] at hs
  have he : (∑ χ ∈ 𝒳, ‖wave χ 0‖^2) = (𝒳.card:ℝ) := by
    refine (sum_congr (s₂:=𝒳) rfl (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
    intro χ hχ
    rw [(hh χ hχ).phase.unit,one_pow]
  rw [he] at hs
  exact hs.trans ((exp_le_exp.mpr hu).trans (Nat.le_ceil _))

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tones_tested (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X) :
    Tested a₁.chart.U 𝒳 (fun _ => 1) a₁.toneAt 4 2 := by
  intro χ hχ
  let N : ℝ := amp 1500000 X
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one a₁.control.large
  apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + 1/N))
  · apply sum_le_sum
    intro ψ hψ
    rw [one_mul]
    have hz := Signal.overlap_nonneg a₁.chart.U (a₁.toneAt χ) (a₁.toneAt ψ)
    have hl := Signal.overlap_le (a₁.tone_phase (h χ hχ)) (a₁.tone_phase (h ψ hψ)) a₁.chart.U
    split
    · exact (pow_le_one₀ hz hl).trans (le_add_of_nonneg_right (by positivity))
    · rename_i he
      rw [zero_add]
      exact (pow_le_of_le_one hz hl (by decide : 4 ≠ 0)).trans (a₁.tone_cancel (h χ hχ) (h ψ hψ) he)
  rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul,
    ← mul_div_assoc,mul_one]
  linarith only [show (𝒳.card:ℝ)/N ≤ 1 from (div_le_one hn).mpr hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pointBill (X : ℝ) (P : Finset ℂ) := 2*Initial.budget X*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_square (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X)
    (hu : U ⊆ P) :
    ∑ χ ∈ 𝒳, ‖massAt U (dil a₁.mult) χ‖^2 ≤ pointBill X P * U.card := by
  have r := a₁.control
  have ht := (a₁.tones_tested h hm).lift (fun _ _ => zero_le_one)
    (fun χ hχ => a₁.tone_phase (h χ hχ)) ⟨_,r.sub' (r.sub r.zero)⟩ r.inB r.inP
  have hh := ht.dual (fun _ _ => zero_le_one) (by positivity) hu (fun _ => 1)
  simp only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold pointBill
  linarith only [r.sumset]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_pair (h : ∀ χ ∈ 𝒳, a₁.Eligible χ) (hm : (𝒳.card:ℝ) ≤ amp 1500000 X)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    ∑ χ ∈ 𝒳, billAt U (dil a₁.mult) V (dil a₁.mult) χ ≤ pointBill X P * (U.card+V.card) := by
  refine le_trans (b := ∑ χ ∈ 𝒳, (‖massAt U (dil a₁.mult) χ‖ ^ 2 +
      ‖massAt V (dil a₁.mult) χ‖ ^ 2)) ?_ ?_
  · apply sum_le_sum
    intro χ hχ
    unfold billAt
    nlinarith [sq_nonneg (‖massAt U (dil a₁.mult) χ‖ - ‖massAt V (dil a₁.mult) χ‖)]
  rw [sum_add_distrib,mul_add]
  exact add_le_add (a₁.tone_square h hm hu) (a₁.tone_square h hm hv)
end WindowData

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end


/- MediumMoments -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni

variable {P U V : Finset ℂ} {X : ℝ} {F : StableField}
    {p₀ : Place F.K} {S₀ : Finset (Place F.K)} {m : ℕ} {x y : ℂ} {s : Segment}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sample_of_unit (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : ¬prime p₀ ∣ m) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have ht : Descent.step F (m:ℂ) p₀ = 0 := by
    rw [step_nat p₀ hm]
    have := mt (natural_order p₀ hm.ne').mp hu
    omega
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he,
      step_mul (natCast_mem F.K _) (F.K.sub_mem hy hx) h he,ht,zero_add]
  unfold sample mark
  simp only [label_mark hx' hy',e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unit_collision {α β : Type} (r₁ : α → ℂ) (r₂ : β → ℂ) (x : α × β) :
    collision (F:=F) 1 r₁ r₂ x = 1 := by
  unfold collision
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]

namespace WindowData
variable (a₁ : WindowData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem usable_unit (hp : p₀ ∉ a₁.exceptSet) : ¬prime p₀ ∣ a₁.mult :=
  fun h => hp ((a₁.except_iff _).mpr (h.trans a₁.mult_dvd))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_mark (hp : p₀ ∉ a₁.exceptSet) (hs : s ∈ P ×ˢ P) :
    sample F (dil a₁.mult) (dil a₁.mult) s p₀ = mark F s p₀ := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact sample_of_unit (a₁.ctx.room.field hx) (a₁.ctx.room.field hy)
    (multiply_iff.mp (a₁.all_pt _ hx)) (multiply_iff.mp (a₁.all_pt _ hy))
    a₁.mult_pos (a₁.usable_unit hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_monomial (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet) (hu : U ⊆ P) (hv : V ⊆ P) :
    (∑ s ∈ U ×ˢ V, (1:ℝ) * ∏ p ∈ S₀, mark F s p) =
      incidence (attachI 1 S₀) U (dil a₁.mult) V (dil a₁.mult) := by
  apply sum_congr rfl
  intro s h
  rw [← (free_unit S₀).product,unit_collision]
  exact congrArg ((1:ℝ) * ·) (prod_congr rfl fun p hp =>
    (a₁.low_mark (hs _ hp) (product_subset_product hu hv h)).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_error (hs : ∀ p ∈ S₀, p ∉ a₁.exceptSet) (hu : U ⊆ P) (hv : V ⊆ P) :
    |(∑ s ∈ U ×ˢ V, (1:ℝ) * ∏ p ∈ S₀, mark F s p) -
        (U.card:ℝ)*V.card * ∏ p ∈ S₀, chance p| ≤
      Wide.prob S₀ * ∑ χ ∈ novel 1 S₀, billAt U (dil a₁.mult) V (dil a₁.mult) χ := by
  rw [a₁.low_monomial hs hu hv]
  have he : incidence (F:=F) 1 U (dil a₁.mult) V (dil a₁.mult) = (U.card:ℝ)*V.card := by
    simp [incidence,unit_collision,card_product]
  have h := extra_bound (A₁:=U) (B₁:=V) (r₁:=dil a₁.mult) (r₂:=dil a₁.mult) 1 S₀
  rw [he,sizeI_one,inv_one,one_mul] at h
  exact h
end WindowData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_moments :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₁ : WindowData P F X)
      {T₀ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))}
      {U V : Finset ℂ}, Medium a₁ T₀ → 𝒯 ⊆ T₀.powerset →
      (∀ T ∈ 𝒯, price T ≤ exp (1100000*X)) → U ⊆ P → V ⊆ P →
      totalError (fun _ => 1) (mark F) ((U.card:ℝ)*V.card) chance 𝒯 (U ×ˢ V) ≤
        exp (volume T₀ - exp X) * (WindowData.pointBill X P * (U.card+V.card)) := by
  filter_upwards [eligible_card] with X hc P F a₁ T₀ 𝒯 U V hm ht hl hu hv
  have hs : ∀ T ∈ 𝒯, ∀ p ∈ T, p ∉ a₁.exceptSet :=
    fun T hT p hp => (hm.test _ (mem_powerset.mp (ht hT) hp)).1
  let 𝒳 := 𝒯.biUnion (novel (F:=F) 1)
  have he : ∀ χ ∈ 𝒳, a₁.Eligible χ := by
    intro χ hχ
    obtain ⟨T,hT,hχ'⟩ := mem_biUnion.mp hχ
    have hh := (mem_sdiff.mp hχ').1
    rw [attachI,one_mul] at hh
    exact ⟨_,packet_valid (hs T hT) 1,(packet_log _).le.trans (hl T hT),hh⟩
  apply (sum_le_sum fun T hT => a₁.low_error (hs T hT) hu hv).trans
  rw [reverse_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (a₁.tone_pair he (hc a₁ he) hu hv) (exp_pos _).le)
  rw [mul_sum]
  exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right
    (novel_mass ht (fun _ h => (hm.test _ h).2.1.le) hχ) (bill_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def truncation (X : ℝ) := ⌈exp (0.6*X)⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev basicCost (P U V : Finset ℂ) := (P.card:ℝ) * ((U.card:ℝ)+V.card)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev lowCost (P U V : Finset ℂ) (X : ℝ) := dust 0.4 X * basicCost P U V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem area_le (hu : U ⊆ P) (V : Finset ℂ) : (U.card:ℝ)*V.card ≤ basicCost P U V :=
  mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem trunc_price :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      ∀ T ∈ chunks (Wide.order (truncation X)+1) T₀, price T ≤ exp (1100000*X) := by
  have he : ∀ᶠ X : ℝ in atTop,
      (2*(exp (0.6*X)+1)+201)*exp (1000000*X) ≤ exp (1100000*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [he] with X h P F a₁ T₀ hm T hT
  obtain ⟨ht,hk⟩ := mem_chunks.mp hT
  have hc : (T.card:ℝ) ≤ Wide.order (truncation X) := Nat.cast_le.mpr (Nat.le_of_lt_succ hk)
  rw [Wide.order,truncation] at hc
  push_cast at hc
  apply (sum_le_sum (fun p hp => (hm.test p (ht hp)).2.2)).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [hc,Nat.ceil_lt_add_one (exp_pos (0.6*X)).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem medium_rates :
    ∀ᶠ X : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {a₁ : WindowData P F X}
      {T₀ : Finset (Place F.K)}, Medium a₁ T₀ →
      exp (volume T₀ - exp X) * (2*Initial.budget X) ≤ dust 0.4 X ∧
      exp (exp 1 * volume T₀ - Wide.order (truncation X)) ≤ dust 0.4 X ∧
      ∑ p ∈ T₀, chance p ^ 2 ≤ dust 0.4 X := by
  have he : ∀ᶠ X : ℝ in atTop,
      2000000*X + 1 + 33*exp (0.00001*X) + exp (0.4*X) ≤ exp (1*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have he' : ∀ᶠ X : ℝ in atTop, 6000000*X + exp (0.4*X) ≤ exp (0.6*X) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [he,he'] with X h h' P F a₁ T₀ hm
  rw [one_mul] at h
  have hv : volume T₀ ≤ 2000000*X := by linarith only [hm.volume,a₁.large]
  have h1 : exp (volume T₀ - exp X) * (2*Initial.budget X) ≤ dust 0.4 X := by
    apply le_trans (b := exp (volume T₀ - exp X) * (exp 1 * Initial.budget X))
    · unfold Initial.budget
      gcongr
      linarith [add_one_le_exp 1]
    rw [Initial.budget,← exp_add,← exp_add,dust,exp_le_exp]
    linarith only [hv,h]
  refine ⟨h1,?_,?_⟩
  · rw [Wide.order,truncation,dust,exp_le_exp]
    push_cast
    have hh := mul_le_mul_of_nonneg_right exp_one_lt_three.le (volume_nonneg T₀)
    linarith only [hh,hv,h',Nat.le_ceil (exp (0.6*X)),exp_pos (0.6*X)]
  calc
    _ ≤ ∑ p ∈ T₀, chance p * exp (-exp X) := sum_le_sum fun p hp => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (p_cost (hm.test _ hp).2.1.le) (chance_pos _).le
    _ ≤ exp (volume T₀) * exp (-exp X) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      unfold volume
      linarith [add_one_le_exp (∑ p ∈ T₀, chance p)]
    _ ≤ dust 0.4 X := by
      rw [← exp_add,dust,exp_le_exp]
      linarith only [hv,h,exp_pos (0.00001*X)]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end


/- PrimitiveSheets -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Erdos89.Lattice Erdos89.FinitePlace Growth Descent Initial
open Bonferroni

variable {P U V : Finset ℂ} {D : Finset Segment} {X : ℝ} {F : StableField}
    {S₀ T₀ : Finset (Place F.K)}
    {m n : ℕ} {x : ℂ} {K C H Y : ℝ} {a₁ : WindowData P F X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gcd_clears (hx : IsIntegral ℤ ((m:ℂ)*x)) (hy : x ∈ multiples F n) :
    IsIntegral ℤ (((m.gcd n):ℂ)*x) := by
  have hn : IsIntegral ℤ ((n:ℂ)*x) := by
    obtain ⟨v,hv⟩ := multiply_iff.mp hy
    change F.evalC v = (n:ℂ)*x at hv
    rw [← hv]
    exact (RingOfIntegers.isIntegral_coe v).map (RingHom.toIntAlgHom F.K.subtype)
  have e := congrArg (fun z : ℤ => (z:ℂ)) (Nat.gcd_eq_gcd_ab m n)
  push_cast at e
  have e' : (m.gcd n:ℂ)*x =
      (m.gcdA n:ℂ)*((m:ℂ)*x) + (m.gcdB n:ℂ)*((n:ℂ)*x) := by rw [e]; ring
  rw [e']
  exact ((isIntegral_intCast _).mul hx).add ((isIntegral_intCast _).mul hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reducedRoom (a₁ : WindowData P F X) : Room P F (exp (3*old X)) :=
  let r := a₁.ctx.room
  { r with
    den := fun x => Nat.gcd (r.den x) a₁.mult
    pos := fun _ hx => Nat.gcd_pos_of_pos_left _ (r.pos _ hx)
    den_le := fun x hx =>
      (Nat.cast_le.mpr (Nat.le_of_dvd (r.pos _ hx) (Nat.gcd_dvd_left _ _))).trans (r.den_le x hx)
    ok := fun _ hx => gcd_clears (r.ok _ hx) (a₁.all_pt _ hx) }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def UnitDen (rm : Room P F H) (S : Finset (Place F.K)) :=
  ∀ x ∈ P, ∀ p ∈ S, ¬prime p ∣ rm.den x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reduced_units (hm : Medium a₁ T₀) (hy : High (exp (3*old X)) Y)
    (hs : Range S₀ (L P.card) Y) :
    UnitDen (reducedRoom a₁) (T₀ ∪ S₀) := by
  intro x hx p hp
  rcases mem_union.mp hp with h|h
  · intro hd
    exact a₁.usable_unit (hm.test _ h).1 (hd.trans (Nat.gcd_dvd_right _ _))
  let rm := reducedRoom a₁
  have hh : (rm.den x:ℝ) < (prime p:ℝ) :=
    (rm.den_le x hx).trans_lt ((exp_le_exp.mpr (by linarith [rm.lower])).trans_lt
      (rm.high_unit hy (hs _ h).1))
  exact Nat.not_dvd_of_pos_of_lt (rm.pos x hx) (Nat.cast_lt.mp hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem change_samples {f g : Segment → Place F.K → ℝ}
    (hf : Flat D f S₀ K C (fun _ => 1)) (he : ∀ s ∈ D, ∀ p ∈ S₀, f s p = g s p)
    (hc : C ≤ H) :
    Flat D g S₀ K H (fun _ => 1) := by
  intro A B ha hb hd 𝒟 h𝒟 hp y hy
  have hs := hf A B ha hb hd 𝒟 h𝒟 hp y hy
  refine le_trans (le_of_eq ?_) (hs.trans ?_)
  · refine sum_congr rfl fun T hT => ?_
    have ht := (mem_powerset.mp (h𝒟 hT)).trans hb
    have ha' (s) (h : s ∈ D) : (∏ p ∈ A, g s p) = ∏ p ∈ A, f s p :=
      prod_congr rfl fun p h' => (he s h _ (ha h')).symm
    have ht' (s) (h : s ∈ D) : (∏ p ∈ T, g s p) = ∏ p ∈ T, f s p :=
      prod_congr rfl fun p h' => (he s h _ (ht h')).symm
    exact congrArg abs (congrArg₂ (· - ·)
      (sum_congr rfl fun s h => by simp only [ha' s h,ht' s h])
      (congrArg (· * _) (sum_congr rfl fun s h => by rw [ha' s h])))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (prob_pos _).le) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem collect_flat {β : Type} [DecidableEq β] {tags : Finset β} {g : Segment → β}
    (ht : ∀ s ∈ D, g s ∈ tags)
    (hf : ∀ i ∈ tags, Flat (D.filter fun s => g s = i) (mark F) S₀ K C (fun _ => 1)) :
    Flat D (mark F) S₀ K (tags.card*C) (fun _ => 1) := by
  intro A B ha hb hd 𝒟 h𝒟 hp y hy
  let w (s : Segment) := (1:ℝ) * ∏ p ∈ A, mark F s p
  let term (i : β) (T : Finset (Place F.K)) :=
    (∑ s ∈ D with g s = i, w s * ∏ p ∈ T, mark F s p) -
      (∑ s ∈ D with g s = i, w s) * ∏ p ∈ T, chance p
  have hh (i) (hi : i ∈ tags) :
      ∑ T ∈ 𝒟, |term i T| ≤ (C*Wide.prob A)*exp (volume B - y) :=
    hf i hi A B ha hb hd 𝒟 h𝒟 hp y hy
  change totalError w (mark F) (∑ s ∈ D, w s) chance 𝒟 D ≤ _
  unfold totalError
  apply le_trans (b := ∑ T ∈ 𝒟, ∑ i ∈ tags, |term i T|)
  · refine sum_le_sum fun T _ => ?_
    rw [← sum_fiberwise_of_maps_to ht (fun s => w s * ∏ p ∈ T, mark F s p),
      ← sum_fiberwise_of_maps_to ht w, sum_mul,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [sum_comm]
  exact (sum_le_sum hh).trans (by rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sheetCost (H : ℝ) (P U V : Finset ℂ) :=
  exp (L P.card + 4*(4*H)^2)*((U.card:ℝ)+V.card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def allCost (H : ℝ) (P U V : Finset ℂ) :=
  ((names H ×ˢ names H).card:ℝ) * sheetCost H P U V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unit_sheet (rm : Room P F H) (hh : Ample P H) (ht : UnitDen rm S₀)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hi : i ∈ names H ×ˢ names H) :
    Flat ((U ×ˢ V).filter fun s => rm.tag s = i) (mark F) S₀ (L P.card/16)
      (sheetCost H P U V) (fun _ => 1) := by
  rw [rm.tag_split]
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n
    rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hn : 0 ≤ L P.card/16 := by linarith [(rm.span hh).large]
  have he : logN (1 : NZ F.K).val + L P.card/16 ≤ L P.card/16 := by
    change logN (1 : Ideal (𝓞 F.K)) + _ ≤ _
    rw [logN,map_one,Nat.cast_one,log_one,zero_add]
  have hr := (hb.regular (free_unit S₀) hn he).flat
  rw [sizeI_one,inv_one,one_mul] at hr
  have ec : collision (F:=F) 1 (dil n) (dil n) = fun _ => 1 :=
    funext fun x => unit_collision _ _ x
  rw [ec] at hr
  apply change_samples hr
  · intro s hs p hP
    obtain ⟨hx,hy⟩ := mem_product.mp hs
    obtain ⟨hx₀,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy₀,hy'⟩ := mem_filter.mp hy
    apply sample_of_unit (rm.field (hu hx₀)) (rm.field (hv hy₀))
      (whole_in (rm.sheet_whole hu hx ha₁ hl))
      (whole_in (rm.sheet_whole hv hy ha₂ hl)) hp
    intro hd
    rcases (natPrime p).dvd_mul.mp hd with hd|hd
    · exact ht _ (hu hx₀) _ hP (hx'.symm ▸ hd)
    exact ht _ (hv hy₀) _ hP (hy'.symm ▸ hd)
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (sqrt_le_add _ _).trans
    exact add_le_add (Nat.cast_le.mpr (card_le_card (rm.range_sheet _ _)))
      (Nat.cast_le.mpr (card_le_card (rm.range_sheet _ _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flat_box (rm : Room P F H) (hh : Ample P H) (ht : UnitDen rm S₀)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Flat (U ×ˢ V) (mark F) S₀ (L P.card/16) (allCost H P U V) (fun _ => 1) :=
  collect_flat (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ hi => unit_sheet rm hh ht hu hv hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allCost_lower (rm : Room P F H) (hh : Ample P H) (U V : Finset ℂ) :
    10 * basicCost P U V ≤ allCost H P U V := by
  have h1 : 1 ≤ ((names H ×ˢ names H).card:ℝ) := by
    have he : 1 ∈ names H := mem_Icc.mpr ⟨le_rfl,Nat.le_floor
      (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr rm.lower.le)⟩
    exact Nat.one_le_cast.mpr (card_pos.mpr ⟨(1,1),mem_product.mpr ⟨he,he⟩⟩)
  unfold basicCost allCost sheetCost
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h1)
  rw [exp_add,exp_length (rm.populated hh),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : 5 ≤ exp (4*(4*H)^2) := by nlinarith [rm.min,add_one_le_exp (4*(4*H)^2)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allCost_upper (rm : Room P F H) (hh : Ample P H) (hy : High H Y) (U V : Finset ℂ) :
    exp (-Y/2) * allCost H P U V ≤ exp (-Y/3) * basicCost P U V := by
  unfold allCost sheetCost basicCost
  linarith only [mul_le_mul_of_nonneg_right (rm.pair_error hh hy)
    (show 0 ≤ (U.card:ℝ)+V.card by positivity)]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
end
