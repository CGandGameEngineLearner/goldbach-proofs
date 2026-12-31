import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxDoubleLoss

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: carry the bound on mixed distances through the original estimates.
-/

/- BalanceDomain -/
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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

structure Angle (F : StableField) (u : ℂ) : Prop where
  field : u ∈ F.K
  unit : ‖u‖ = 1
  nonreal : Nonreal F

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem angle_of_move (rm : Room P F H) (hf : Nonreal F) (hc : c ∈ All P) (o : Bool) :
    Angle F (move o c).u := ⟨move_mem rm hc o,unit_move o hc,hf⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.ne (hu : Angle F u) : u ≠ 0 := nz_of_unit hu.unit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.rev (hu : Angle F u) (p : Place F.K) :
    step F u (F.mirror.act p) = -step F u p := reverse_order hu.nonreal hu.field hu.unit p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.denom_exists (hu : Angle F u) :
    ∃ B : NZ F.K, ∀ p, ord p B.val = (-step F u p).toNat := by
  obtain ⟨_,B,_,_,_,hb,he⟩ := numerator_ideal hu.nonreal (F.stable u hu.field)
    ((Complex.norm_conj _).trans hu.unit)
  refine ⟨⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩,fun p => ?_⟩
  rw [he,plus,step_conj hu.field hu.ne,hu.rev]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def denom (F : StableField) (u : ℂ) : NZ F.K :=
  if hu : Angle F u then hu.denom_exists.choose else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.denom_ord (hu : Angle F u) (p : Place F.K) :
    ord p (denom F u).val = (-step F u p).toNat := by
  rw [denom,dif_pos hu]
  exact hu.denom_exists.choose_spec _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.order (hu : Angle F u) (p : Place F.K) :
    step F u p = (ord (F.mirror.act p) (denom F u).val:ℤ) - ord p (denom F u).val := by
  rw [hu.denom_ord,hu.denom_ord,hu.rev]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.rates (hu : Angle F u) (hv : Angle F v) (he : denom F u = denom F v) :
    Rotation.rates F u = Rotation.rates F v := by
  funext p
  apply (step_iff hu.field hv.field hu.ne hv.ne).mp
  rw [hu.order,hv.order,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.denom_dvd (hu : Angle F u) (p : Place F.K) :
    p.asIdeal ∣ (denom F u).val ↔ step F u p < 0 := by
  rw [← pow_one p.asIdeal,← ord_ge p (nz _),hu.denom_ord]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integral_of_orders (hx : x ∈ F.K) (hn : x ≠ 0) (hp : ∀ p, 0 ≤ step F x p) :
    x ∈ integral F := by
  have he (p : Place F.K) : Rotation.rates F x p ≤ 1 := by
    rw [← WithZero.exp_zero,← WithZero.log_le_iff_le_exp (rates_ne hx hn p)]
    exact neg_nonneg.mp (hp p)
  obtain ⟨v,hv⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R:=𝓞 F.K) F.K (pick F x) he
  exact ⟨v,(congrArg F.K.subtype hv).trans (pick_spec hx)⟩

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def growthAt (F : StableField) (u : ℂ) (σ : F.K →+* ℂ) := max 0 (logs F u σ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def expansion (F : StableField) (u : ℂ) := ∑ σ, growthAt F u σ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem expansion_nn (F : StableField) (u : ℂ) : 0 ≤ expansion F u :=
  sum_nonneg (fun _ _ => le_max_left ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_bound (F : StableField) (u : ℂ) (σ : F.K →+* ℂ) :
    logs F u σ ≤ expansion F u :=
  (le_max_right _ _).trans (single_le_sum (f:=growthAt F u)
    (fun _ _ => le_max_left ..) (mem_univ σ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pick_conj (hu : u ∈ F.K) : pick F (conj u) = F.conjHom (pick F u) := by
  apply Subtype.ext
  rw [pick_spec (F.stable u hu)]
  change _ = conj (pick F u:ℂ)
  rw [pick_spec hu]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Angle.logs_le (hu : Angle F u) (σ : F.K →+* ℂ) :
    |logs F u σ| ≤ expansion F u := by
  have hc := log_mul_coord hu.field (F.stable u hu.field) hu.ne ((map_ne_zero _).mpr hu.ne) σ
  have he : logs F (conj u) σ = logs F u (σ.comp F.conjHom) := by
    rw [logs,pick_conj hu.field]; rfl
  have h : logs F 1 σ = 0 := by
    have h₁ : pick F 1 = 1 := Subtype.ext (pick_spec (one_mem F.K))
    rw [logs,h₁,map_one,norm_one,log_one]
  rw [mul_conjugate hu.unit,h,he] at hc
  exact abs_le.mpr ⟨by linarith [log_bound F u (σ.comp F.conjHom)],log_bound ..⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def charge (F : StableField) (u : ℂ) := expansion F u + logN (denom F u).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem charge_nn (F : StableField) (u : ℂ) : 0 ≤ charge F u := add_nonneg (expansion_nn ..) (logN_nonneg (nz _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_infinite (f : InfinitePlace L₀ → ℝ) :
    ∑ σ : L₀ →+* ℂ, f (InfinitePlace.mk σ) =
      ∑ w : InfinitePlace L₀, (w.mult:ℝ) * f w := by
  rw [← sum_fiberwise_of_maps_to (g:=InfinitePlace.mk)
    (fun σ (_ : σ ∈ (univ : Finset (L₀ →+* ℂ))) => mem_univ (InfinitePlace.mk σ))]
  refine sum_congr rfl fun w _ => ?_
  calc
    _ = ∑ _σ : L₀ →+* ℂ with InfinitePlace.mk _σ = w, f w :=
      sum_congr rfl fun σ hσ => congrArg f (mem_filter.mp hσ).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,InfinitePlace.card_filter_mk_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def slope (F : StableField) (H : ℝ) (u : ℂ) := (3*H - charge F u) / F.degree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem slope_eq (F : StableField) (H : ℝ) (u : ℂ) :
    (F.degree:ℝ) * slope F H u = 3*H - charge F u :=
  mul_div_cancel₀ _ (by linarith [dim_one F])

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def setting (F : StableField) (H : ℝ) (u : ℂ) (v : 𝓞 F.K) (w : InfinitePlace F.K) :=
  log (w (v:F.K)) + growthAt F u w.embedding + slope F H u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem setting_eq (F : StableField) (H : ℝ) (u : ℂ) (v : 𝓞 F.K) (σ : F.K →+* ℂ) :
    setting F H u v (InfinitePlace.mk σ) = ell σ v + growthAt F u σ + slope F H u := by
  simp only [setting,growthAt,logs,InfinitePlace.norm_embedding_eq]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem setting_sum (hv : v₀ ≠ 0) (H : ℝ) (u : ℂ) :
    ∑ w : InfinitePlace F.K, (w.mult:ℝ)*setting F H u v₀ w =
      logN (principal v₀) - logN (denom F u).val + 3*H := by
  rw [← sum_infinite]
  simp only [setting_eq,sum_add_distrib,ell_sum hv,sum_const,card_univ,
    Embeddings.card,nsmul_eq_mul]
  change _ + expansion F u + (F.degree:ℝ)*slope F H u = _
  rw [slope_eq,charge]
  ring

structure Balanced (F : StableField) (H : ℝ) (u α : ℂ) : Prop where
  field : α ∈ F.K
  ne : α ≠ 0
  logs : ∀ σ, Rotation.logs F α σ ≤ growthAt F u σ + slope F H u
  places : ∃ B : NZ F.K, logN B.val ≤ 3*H ∧
    ∀ p, step F α p + ord p (denom F u).val = (ord p B.val:ℤ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem balance_domain (rm : Room P F H) (u : ℂ) : ∃ α : ℂ, Balanced F H u α := by
  let I := (denom F u).val
  have hi := nz (denom F u)
  let v : 𝓞 F.K := (Ideal.absNorm I:𝓞 F.K)
  have hv : v ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hi (Ideal.absNorm_eq_zero_iff.mp h))
  obtain ⟨J,hj⟩ := Ideal.dvd_span_singleton.mpr (Ideal.absNorm_mem I)
  change principal v = (denom F u).val * J at hj
  have hj' : J ≠ 0 := fun h => Lattice.principal_ne.mpr hv (by rw [hj,h,mul_zero])
  have h₁ : logN (principal v) = logN (denom F u).val + logN J := by
    rw [hj,logN_mul hi hj']
  have h₂ : logN J + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*setting F H u v w := by
    rw [setting_sum hv,h₁]
    have hd : deg F.K ≤ H := rm.dim
    linarith [rm.disc,rm.min]
  obtain ⟨y,hy,hy',he⟩ := small_point hj' _ h₂
  have h₃ (σ : F.K →+* ℂ) : ell σ y ≤ ell σ v + growthAt F u σ + slope F H u := by
    rw [← setting_eq]
    exact (log_le_iff_le_exp (ell_pos _ hy')).mpr (he (InfinitePlace.mk σ))
  let α := F.evalC y / F.evalC v
  have ha : α ∈ F.K := F.K.div_mem (y:F.K).property (v:F.K).property
  have hn : α ≠ 0 := div_ne_zero (eval_ne hy') (eval_ne hv)
  have h₄ : F.evalC y = α * F.evalC v := (div_mul_cancel₀ _ (eval_ne hv)).symm
  refine ⟨α,ha,hn,fun σ => ?_,?_⟩
  · have h := log_mul_coord ha (show F.evalC v ∈ F.K from (v:F.K).property) hn (eval_ne hv) σ
    have hp (x : 𝓞 F.K) : Rotation.logs F (F.evalC x) σ = ell σ x := by
      rw [logs,show pick F (F.evalC x) = (x:F.K) from pick_coe _]
      rfl
    rw [← h₄,hp,hp] at h
    linarith [h₃ σ]
  obtain ⟨B,hb⟩ := Ideal.dvd_span_singleton.mpr hy
  change principal y = J*B at hb
  have hb' : B ≠ 0 := fun h => Lattice.principal_ne.mpr hy' (by rw [hb,h,mul_zero])
  refine ⟨⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr hb'⟩,?_,fun p => ?_⟩
  · have hg := sum_le_sum (s:=univ) (fun σ _ => h₃ σ)
    simp only [sum_add_distrib,ell_sum hv,ell_sum hy',sum_const,card_univ,
      Embeddings.card,nsmul_eq_mul] at hg
    change logN (principal y) ≤ logN (principal v) + expansion F u +
      (F.degree:ℝ)*slope F H u at hg
    rw [hb,logN_mul hj' hb',slope_eq,charge] at hg
    change logN B ≤ _
    linarith
  rw [step_eq ha hn hv h₄,hj,hb,ord_mul _ hi hj',ord_mul _ hj' hb']
  change _ = (ord p B:ℤ)
  omega

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- DomainRoom -/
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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Balanced.clear (ha : Balanced F H u r₀) (hu : Angle F u)
    (hx : x ∈ integral F) (hy : u*x ∈ integral F) : r₀*x ∈ integral F := by
  by_cases hn : x = 0
  · rw [hn,mul_zero]; exact AddSubgroup.zero_mem _
  have hm : x ∈ F.K := by
    obtain ⟨v,rfl⟩ := hx
    exact (v:F.K).property
  apply integral_of_orders (F.K.mul_mem ha.field hm) (mul_ne_zero ha.ne hn)
  obtain ⟨B,_,hp⟩ := ha.places
  intro p
  rw [step_mul ha.field hm ha.ne hn]
  have h := step_ge hy (mul_ne_zero hu.ne hn) p
  rw [step_mul hu.field hm hu.ne hn] at h
  have h' := hp p
  rw [hu.denom_ord] at h'
  have := step_ge hx hn p
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Balanced.unramified (ha : Balanced F H u r₀) (hu : Angle F u)
    (hp : 3*H < log (primeSize p₀)) (hi : step F u p₀ = 0) : step F r₀ p₀ = 0 := by
  obtain ⟨B,hb,he⟩ := ha.places
  have hh := he p₀
  rw [hu.denom_ord,hi] at hh
  have h : ord p₀ B.val = 0 := by
    by_contra! ht
    have h₁ : (1:ℝ) ≤ ord p₀ B.val := by exact_mod_cast (Nat.pos_of_ne_zero ht)
    have h₂ := ord_log_le B p₀
    change _ ≤ logN B.val at h₂
    have h₃ : 0 ≤ log (primeSize p₀) := by linarith [logN_nonneg (nz B)]
    exact hp.not_ge ((le_mul_of_one_le_left h₃ h₁).trans (h₂.trans hb))
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_integral (hx : x ∈ integral F) : IsIntegral ℤ x := by
  obtain ⟨v,rfl⟩ := hx
  exact IsIntegral.map F.K.subtype.toIntAlgHom v.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integral_twist (hx : x ∈ integral F) (o : Bool) : twist o x ∈ integral F := by
  cases o
  · exact hx
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,F.eval_flip v⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integral_scale (hx : x ∈ integral F) (m : ℕ) : (m:ℂ)*x ∈ integral F := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨(m:𝓞 F.K)*v,by rw [map_mul,map_natCast]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def recenter (o : Bool) (r z x : ℂ) := r * twist o (x-z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_inj (o : Bool) (hr : r₀ ≠ 0) (z : ℂ) :
    Function.Injective (recenter o r₀ z) :=
  fun _ _ he => sub_left_inj.mp ((twist_iso o).injective (mul_left_cancel₀ hr he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_clear (rm : Room P F H) (ha : Balanced F H g.u r₀)
    (hu : Angle F g.u) (hz : z ∈ dom o P g) (hx : x ∈ dom o P g) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ IsIntegral ℤ ((m:ℂ)*recenter o r₀ z x) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hx
  have hs : (z,x) ∈ P ×ˢ P := mem_product.mpr ⟨h₁,h₃⟩
  have ht : (send o g z,send o g x) ∈ P ×ˢ P := mem_product.mpr ⟨h₂,h₄⟩
  let a := rm.common (z,x)
  let b := rm.common (send o g z,send o g x)
  refine ⟨a*b,Nat.mul_pos (rm.common_pos hs) (rm.common_pos ht),?_,?_⟩
  · rw [Nat.cast_mul,show 4*H = 2*H+2*H by ring,exp_add]
    exact mul_le_mul (rm.common_le hs) (rm.common_le ht) (by positivity) (by positivity)
  have ha' : twist o ((a:ℂ)*(x-z)) ∈ integral F :=
    integral_twist (whole_in (whole_vec rm hs)) _
  have hb' : (b:ℂ)*(send o g x-send o g z) ∈ integral F := whole_in (whole_vec rm ht)
  rw [twist_prod,show twist o (a:ℂ) = a by cases o <;> simp [twist]] at ha'
  rw [send_sub] at hb'
  rw [recenter,Nat.cast_mul,mul_left_comm]
  apply test_integral
  apply ha.clear hu
  · convert integral_scale ha' b using 1
    ring
  convert integral_scale hb' a using 1
  ring

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cap_twist (h : Capped F x R) (o : Bool) : Capped F (twist o x) R := by
  cases o
  · exact h
  change Capped F (conj x) R
  refine ⟨pick F _,pick_spec (F.stable x h.mem),fun σ => ?_⟩
  rw [pick_conj h.mem]
  exact picked h (σ.comp F.conjHom)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Balanced.cap (ha : Balanced F H u r₀) (hu : Angle F u)
    (hx : Capped F x (exp X)) (hy : Capped F (u*x) (exp X)) :
    Capped F (r₀*x) (exp (X + slope F H u)) := by
  by_cases hn : x = 0
  · rw [hn,mul_zero]
    exact ⟨0,rfl,by simp [(exp_pos _).le]⟩
  have hm := hx.mem
  refine ⟨pick F _,pick_spec (F.K.mul_mem ha.field hm),fun σ => ?_⟩
  have hlog {y : ℂ} (he : Capped F y (exp X)) (hn : y ≠ 0) : Rotation.logs F y σ ≤ X :=
    (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero _).mpr (pick_ne he.mem hn)))).mpr
      (picked he σ)
  have h₁ := hlog hx hn
  have h₂ := hlog hy (mul_ne_zero hu.ne hn)
  rw [log_mul_coord hu.field hm hu.ne hn] at h₂
  have h₃ := ha.logs σ
  unfold growthAt at h₃
  apply (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero _).mpr
    (pick_ne (F.K.mul_mem ha.field hm) (mul_ne_zero ha.ne hn))))).mp
  change Rotation.logs F (r₀*x) σ ≤ _
  rw [log_mul_coord ha.field hm ha.ne hn]
  rcases le_total 0 (Rotation.logs F u σ) with h|h
  · rw [max_eq_right h] at h₃; linarith
  rw [max_eq_left h] at h₃; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def localRadius (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :=
  radius F (5*H) (L P.card - charge F u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_cap (rm : Room P F H) (ha : Balanced F H g.u r₀)
    (hu : Angle F g.u) (hz : z ∈ dom o P g) (hx : x ∈ dom o P g) :
    Capped F (recenter o r₀ z x) (localRadius F P H g.u) := by
  have h (s : Segment) (hs : s ∈ P ×ˢ P) :
      Capped F (vec s) (exp (2*H + stretch F (L P.card))) := by
    refine (vec_bound rm hs).mono ?_
    rw [radius,show 2*H+stretch F (L P.card) = H+(H+stretch F (L P.card)) by ring,
      exp_add H (H+_)]
    exact mul_le_mul_of_nonneg_right (by linarith [rm.min,add_one_le_exp H]) (exp_pos _).le
  have h₁ := h (z,x) (mem_product.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hx).1⟩)
  have h₂ := h (send o g z,send o g x) (mem_product.mpr
    ⟨(mem_filter.mp hz).2,(mem_filter.mp hx).2⟩)
  change Capped F (send o g x-send o g z) _ at h₂
  rw [send_sub] at h₂
  refine (ha.cap hu (cap_twist h₁ _) h₂).mono ?_
  rw [localRadius,radius,exp_le_exp]
  apply le_of_mul_le_mul_right _ (by linarith [dim_one F] : 0 < (F.degree:ℝ))
  have h₃ := slope_eq F H g.u
  nlinarith [rm.min,dim_one F,stretch_dim F (L P.card),stretch_dim F (L P.card - charge F g.u)]

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

structure DomainBox (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) (U : Finset ℂ) : Prop where
  clear : ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ IsIntegral ℤ ((m:ℂ)*x)
  cap : ∀ x ∈ U, Capped F x (localRadius F P H u)
  size : 2 ≤ U.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_box (rm : Room P F H) (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (hz : z ∈ dom o P g) (hf : 2 ≤ Spin.freq o P g) :
    DomainBox F P H g.u ((dom o P g).image (recenter o r₀ z)) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact recenter_clear rm ha hu hz hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact recenter_cap rm ha hu hz hy
  rw [card_image_of_injective _ (recenter_inj _ ha.ne _)]
  exact hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def boxWidth (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :=
  exp (4*H) * localRadius F P H u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem boxWidth_eq (F : StableField) (P : Finset ℂ) (H : ℝ) (u : ℂ) :
    boxWidth F P H u = exp (9*H+stretch F (L P.card - charge F u)) := by
  rw [boxWidth,localRadius,radius,← exp_add]
  congr 1
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem DomainBox.to_cube (b : DomainBox F P H u U) (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*H) ∧ (m:ℂ)*x ∈ cube F (boxWidth F P H u) := by
  obtain ⟨m,hm,hl,hi⟩ := b.clear _ hx
  exact ⟨m,hm,hl,mem_cube.mpr ⟨hi,((b.cap _ hx).scale _).mono
    (mul_le_mul_of_nonneg_right hl (exp_pos _).le)⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem DomainBox.lower (b : DomainBox F P H u U) : 1 ≤ boxWidth F P H u := by
  obtain ⟨x,hx,hz⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra! h
    have hh := card_le_one.mpr fun x hx y hy => (h x hx).trans (h y hy).symm
    have := b.size
    omega
  obtain ⟨m,hm,_,hc⟩ := b.to_cube hx
  have h := carrier_bound (mem_cube.mp hc) (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hz)
  have ha : 0 ≤ log (sizeI (carrierI F ((m:ℂ)*x))) := logN_nonneg (nz _)
  have hb : 0 ≤ log (boxWidth F P H u) :=
    nonneg_of_mul_nonneg_right (ha.trans h) (by linarith [dim_one F] : 0 < (F.degree:ℝ))
  rw [boxWidth_eq,log_exp] at hb
  rw [boxWidth_eq,one_le_exp_iff]
  exact hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem DomainBox.card (b : DomainBox F P H u U) :
    (U.card:ℝ) ≤ exp (4*H) * (2*boxWidth F P H u+1)^F.degree := by
  let A := Icc 1 ⌊exp (4*H)⌋₊
  let B := cube F (boxWidth F P H u)
  have hs : U ⊆ (A ×ˢ B).image (fun z => z.2 / (z.1:ℂ)) := by
    intro x hx
    obtain ⟨m,hm,he,hv⟩ := b.to_cube hx
    exact mem_image.mpr ⟨(m,(m:ℂ)*x),mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor he⟩,hv⟩,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul (by simpa [A] using Nat.floor_le (exp_pos (4*H)).le)
    (cube_card F (zero_le_one.trans b.lower)) (Nat.cast_nonneg _) (exp_pos _).le

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def gap (F : StableField) (P : Finset ℂ) (u : ℂ) (k : ℕ) :=
  max 0 (L P.card - charge F u - L k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gap_nonneg (F : StableField) (P : Finset ℂ) (u : ℂ) (k : ℕ) :
    0 ≤ gap F P u k := le_max_left ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem DomainBox.log_bound (b : DomainBox F P H u U) (rm : Room P F H) :
    L U.card ≤ L P.card - charge F u + 15*H^2 := by
  have hm := rm.min
  have hh : 2*boxWidth F P H u + 1 ≤ exp (10*H+stretch F (L P.card-charge F u)) := by
    rw [show 10*H+stretch F (L P.card-charge F u) =
      H+(9*H+stretch F (L P.card-charge F u)) by ring,exp_add,← boxWidth_eq]
    nlinarith [b.lower,add_one_le_exp H]
  apply exp_le_exp.mp
  rw [exp_length (lt_of_lt_of_le (by decide : 0 < 2) b.size)]
  calc
    _ ≤ exp H * (exp (4*H) * exp (10*H+stretch F (L P.card-charge F u))^F.degree) := by
      refine mul_le_mul (by linarith [add_one_le_exp H]) (b.card.trans ?_) (by positivity) (exp_pos _).le
      have hp := b.lower
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      nlinarith [rm.dim,stretch_dim F (L P.card-charge F u)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dom_nonempty (hf : 2 ≤ Spin.freq o P g) : (dom o P g).Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hf)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_log (rm : Room P F H) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    L (Spin.freq o P g) ≤ L P.card - charge F g.u + 15*H^2 := by
  obtain ⟨z,hz⟩ := dom_nonempty hf
  obtain ⟨r,ha⟩ := balance_domain rm g.u
  have h := (recenter_box rm ha hu hz hf).log_bound rm
  rw [card_image_of_injective _ (recenter_inj _ ha.ne _)] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem denom_limit (rm : Room P F H) (hh : Ample P H)
    (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    logN (denom F g.u).val ≤ 2*L P.card := by
  have hl := freq_log rm hu hf
  unfold charge at hl
  linarith [L_pos (show 1 ≤ Spin.freq o P g by omega),
    expansion_nn F g.u,sq_nonneg H,(rm.span hh).covered]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_cost (rm : Room P F H) (hu : Angle F g.u) (hf : 2 ≤ Spin.freq o P g) :
    (Spin.freq o P g:ℝ) ≤ P.card * exp (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)) := by
  have hp : 0 < P.card := lt_of_lt_of_le (by decide : 0 < 2)
    (hf.trans (card_le_card (filter_subset _ _)))
  have hh : L (Spin.freq o P g) ≤ L P.card +
      (15*H^2 - charge F g.u - gap F P g.u (Spin.freq o P g)) := by
    rw [gap]
    rcases le_total (L P.card - charge F g.u - L (Spin.freq o P g)) 0 with h|h
    · rw [max_eq_left h]; linarith [freq_log rm hu hf]
    rw [max_eq_right h]; nlinarith
  have he := exp_le_exp.mpr hh
  rw [exp_length (lt_of_lt_of_le (by decide : 0 < 2) hf),exp_add,exp_length hp,mul_assoc] at he
  exact le_of_mul_le_mul_left he (by norm_num)

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem to_room (h : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (hc : delta F.K ≤ H)
    (hcap : ∀ x ∈ U, Capped F x (radius F H (L U.card)))
    (hden : ∀ x ∈ U, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) :
    Nonempty (Room U F H) := by
  choose! m hm he hi using hden
  exact ⟨⟨h,hd,hc,m,hm,he,hi,hcap⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem DomainBox.room (b : DomainBox F P H u U) (rm : Room P F H) :
    Nonempty (Room U F (5*H + gap F P u U.card)) := by
  have hm := rm.min
  have hn := gap_nonneg F P u U.card
  apply to_room (by linarith) (by linarith [rm.dim]) (by linarith [rm.disc])
  · intro x hx
    apply (b.cap x hx).mono
    rw [localRadius,radius,radius,exp_le_exp]
    apply le_of_mul_le_mul_right _ (by linarith [dim_one F] : 0 < (F.degree:ℝ))
    have he := le_mul_of_one_le_right hn (dim_one F)
    have hf : L P.card - charge F u - L U.card ≤ gap F P u U.card := le_max_right ..
    linarith [stretch_dim F (L P.card-charge F u),stretch_dim F (L U.card)]
  intro x hx
  obtain ⟨m,h₁,h₂,h₃⟩ := b.clear _ hx
  exact ⟨m,h₁,h₂.trans (exp_le_exp.mpr (by linarith)),h₃⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_vec (o : Bool) (r z : ℂ) (s : Segment) :
    vec (Prod.map (recenter o r z) (recenter o r z) s) = r * twist o (vec s) := by
  simp only [vec,Prod.map,recenter,twist_sub]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem recenter_step (ha : Balanced F H g.u r₀) (hu : Angle F g.u)
    (ho : vec s ∈ F.K) (hn : vec s ≠ 0)
    (hp : 3*H < log (primeSize p₀)) (hi : step F g.u p₀ = 0) (z : ℂ) (o : Bool) :
    step F (vec (Prod.map (recenter o r₀ z) (recenter o r₀ z) s)) p₀ =
      step F (vec s) (reflectPlace F o p₀) := by
  rw [recenter_vec,step_mul ha.field (twist_mem ho _) ha.ne (twist_ne hn _),
    ha.unramified hu hp hi,zero_add,step_twist ho hn]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end


/- DomainRates -/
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

namespace Wide
open Growth Initial

variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}

variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}

namespace Terminal
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}

variable {θ θ' ξ η : ℝ}

variable {ctx : BiConditions P F θ}

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def window (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) (X Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p) ∧ log (primeSize p) ≤ limit X ∧ step F u p = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_iff :
    p₀ ∈ window F S₀ u X Z ↔
      p₀ ∈ S₀ ∧ Z < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit X ∧ step F u p₀ = 0 := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_range (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) (X Z : ℝ) :
    Range (window F S₀ u X Z) X Z :=
  fun _ h => ⟨(window_iff.mp h).2.1,(window_iff.mp h).2.2.1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_paired (h : Paired F S₀) (hu : Angle F u) (X Z : ℝ) :
    Paired F (window F S₀ u X Z) := by
  refine ⟨?_,fun _ hp => h.moved _ (window_iff.mp hp).1⟩
  intro p hp
  obtain ⟨hp,h₁,h₂,h₃⟩ := window_iff.mp hp
  rw [window_iff,F.mirror.size,hu.rev,h₃,neg_zero]
  exact ⟨h.stable _ hp,h₁,h₂,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem vol_union (S T : Finset (Place F.K)) :
    volume (S ∪ T) ≤ volume S + volume T := by
  have h : volume (S ∪ T) + volume (S ∩ T) = volume S + volume T := sum_union_inter
  linarith [volume_nonneg (S ∩ T)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lowEnd (S : Finset (Place F.K)) (Z : ℝ) := S.filter fun p => log (primeSize p) ≤ Z
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def highEnd (S : Finset (Place F.K)) (X : ℝ) := S.filter fun p => limit X < log (primeSize p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_end (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    volume (lowEnd S₀ Z) ≤ log Z - log Y + 13 := by
  have hy := hi.start
  rw [← log_div (by linarith) (by linarith)]
  apply vol_interval hi.good (by linarith) hz
  exact fun _ h => ⟨(hi.range _ (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem high_end (hi : Interval S₀ Λ Y) (hx : 0 < X) (hl : X ≤ Λ) :
    volume (highEnd S₀ X) ≤ log Λ - log X + 13 := by
  have h₀ := hi.start
  have h₁ : 0 < limit X := by unfold limit; positivity
  have h₂ : limit X ≤ limit Λ := by unfold limit; gcongr
  have h₃ := log_le_log hx hl
  rcases le_total Y (limit Λ) with h|h
  · have hb : PrimeMass.threshold F (delta F.K) ≤ max Y (limit X) := hi.good.trans (le_max_left ..)
    have hm := vol_interval (S₀:=highEnd S₀ X) hb (by exact le_max_of_le_left (by linarith))
      (max_le h h₂) (fun _ hp => ⟨max_le (hi.range _ (mem_filter.mp hp).1).1.le
        (mem_filter.mp hp).2.le,(hi.range _ (mem_filter.mp hp).1).2⟩)
    refine hm.trans (add_le_add_left ?_ _)
    rw [log_div (by linarith) (by positivity)]
    have he : log (limit Λ) - log (limit X) = log Λ - log X := by
      unfold limit
      rw [log_div (by linarith) (by norm_num),log_div hx.ne' (by norm_num)]
      ring
    linarith [log_le_log h₁ (le_max_right Y (limit X))]
  have he : highEnd S₀ X = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    exact (hi.range _ (mem_filter.mp hp).1).1.not_ge
      ((hi.range _ (mem_filter.mp hp).1).2.trans h)
  rw [he,volume,sum_empty]
  linarith

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def markedVol (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :=
  volume (marked F S₀ u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_nn (F : StableField) (S₀ : Finset (Place F.K)) (u : ℂ) :
    0 ≤ markedVol F S₀ u := volume_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_volume (hi : Interval S₀ Λ Y) (h : Paired F S₀) (hu : Angle F u)
    (hx : 0 < X) (hl : X ≤ Λ) (hz : Y ≤ Z) :
    volume S₀ ≤ volume (window F S₀ u X Z) + 2*markedVol F S₀ u +
      (log Z-log Y) + (log Λ-log X) + 26 := by
  let T := window F S₀ u X Z
  let B := marked F S₀ u
  have hs : S₀ ⊆ (T ∪ (B ∪ B.image F.mirror.act)) ∪ (lowEnd S₀ Z ∪ highEnd S₀ X) := by
    intro p hp
    by_cases h₁ : log (primeSize p) ≤ Z
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩))
    by_cases h₂ : limit X < log (primeSize p)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩))
    apply mem_union_left
    rcases lt_trichotomy (step F u p) 0 with ha|ha|ha
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,ha⟩))
    · exact mem_union_left _ (window_iff.mpr ⟨hp,lt_of_not_ge h₁,le_of_not_gt h₂,ha⟩)
    have hb : F.mirror.act p ∈ B := mem_filter.mpr ⟨h.stable _ hp,by rw [hu.rev]; omega⟩
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hb,F.mirror.inv _⟩))
  refine (volume_mono hs).trans ((vol_union _ _).trans ?_)
  have ht := vol_union B (B.image F.mirror.act)
  rw [volume_mirror] at ht
  unfold markedVol
  linarith only [ht,vol_union T (B ∪ B.image F.mirror.act),
    vol_union (lowEnd S₀ Z) (highEnd S₀ X),low_end hi hz,high_end hi hx hl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def excess (θ s : ℝ) := max 0 (s - exp (10*θ)) / 100

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem excess_nn (θ s : ℝ) : 0 ≤ excess θ s :=
  div_nonneg (le_max_left ..) (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def inner (H Y s : ℝ) := Y + 100*(5*H+s)^4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inner_high (H Y s : ℝ) (hy : 0 ≤ Y) : High (5*H+s) (inner H Y s) :=
  le_add_of_nonneg_left hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inner_large (H Y s : ℝ) : Y ≤ inner H Y s :=
  le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inner_growth :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, 0 ≤ s →
    log (inner (exp (3*t)) (exp (1000*t)) s) - log (exp (1000*t)) ≤ 1 + excess t s := by
  have h₀ : ∀ᶠ t : ℝ in atTop, 100*(400*exp (10*t))^4 ≤ exp (1000*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₀,eventually_ge_atTop 1] with t h₀ ht s hs
  have h₁ : exp (3*t) ≤ exp (10*t) := exp_le_exp.mpr (by linarith)
  have h₂ : s ≤ exp (10*t)+100*excess t s := by
    unfold excess; linarith [le_max_right 0 (s-exp (10*t))]
  have h₃ := excess_nn t s
  have h₄ : 1 ≤ exp (10*t) := one_le_exp_iff.mpr (by linarith)
  have he : 5*exp (3*t)+s ≤ 400*exp (10*t)*exp (excess t s/4) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (excess t s/4)) (exp_pos (10*t)).le]
  have hb : 100*(5*exp (3*t)+s)^4 ≤ exp (1000*t)*exp (excess t s) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 4) (by norm_num :
      (0:ℝ) ≤ 100)).trans ?_
    rw [mul_pow,← exp_nat_mul,← mul_assoc,show (↑(4:ℕ):ℝ)*(excess t s/4) = excess t s by push_cast; ring]
    exact mul_le_mul_of_nonneg_right h₀ (exp_pos _).le
  rw [sub_le_iff_le_add',log_le_iff_le_exp (by unfold inner; positivity),exp_add,exp_log
    (exp_pos _),exp_add]
  unfold inner
  nlinarith [one_le_exp_iff.mpr h₃,exp_pos (1000*t),
    mul_le_mul_of_nonneg_right (add_one_le_exp 1)
      (by positivity : 0 ≤ exp (1000*t)*exp (excess t s))]

end Weighted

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
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Signal
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}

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

namespace Weighted
open Spin
variable {o o' : Bool} {Γ : Finset Motion} {𝒢 : Finset Segment} {M₁ M₂ : ℝ}

variable {r₀ : ℂ} {pt : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def qFactor (n k : ℕ) := exp (0.75*(W n-W k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def EFactor (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  exp (excess θ (gap F P u k) + 2*markedVol F (tests P F θ) u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lowerCut (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  inner (exp (3*θ)) (exp (1000*θ)) (gap F P u k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def localTests (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :=
  window F (tests P F θ) u (L k) (lowerCut F P θ u k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem qFactor_pos (n k : ℕ) : 0 < qFactor n k := exp_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem E_ge (F : StableField) (P : Finset ℂ) (θ : ℝ) (u : ℂ) (k : ℕ) :
    1 ≤ EFactor F P θ u k := one_le_exp_iff.mpr (by
  linarith [excess_nn θ (gap F P u k),marked_nn F (tests P F θ) u])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_paired (P : Finset ℂ) (F : StableField) (θ : ℝ) : Paired F (tests P F θ) :=
  swap_paired _ _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem local_paired (hu : Angle F u) (P : Finset ℂ) (θ : ℝ) (k : ℕ) :
    Paired F (localTests F P θ u k) := window_paired (test_paired ..) hu _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem q_model :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      BiConditions P F t → ∀ {u : ℂ}, Angle F u → ∀ {k : ℕ}, 1 ≤ k → k ≤ P.card →
      model 0.75 (localTests F P t u k) ≤
        model 0.75 (tests P F t) * exp 21 * qFactor P.card k * EFactor F P t u k := by
  filter_upwards [inner_growth,bi_abundant] with t hi ha P F ctx u hu k hk hl
  have h := ha ctx
  have h₁ := ctx.room.interval (test_high h) (test_range F P t)
  have hle : L k ≤ L P.card := by
    unfold L
    exact log_le_log (by have h : 0 < k := hk; positivity) (by gcongr)
  have h₂ := window_volume h₁ (test_paired ..) hu (L_pos hk) hle
    (inner_large (exp (3*t)) _ (gap F P u k))
  have h₃ := hi _ (gap_nonneg F P u k)
  unfold localTests lowerCut model qFactor EFactor
  simp only [← exp_add,exp_le_exp]
  unfold W at *
  linarith only [h₂,h₃,excess_nn t (gap F P u k),marked_nn F (tests P F t) u]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_local (h : limit (L k) ≤ lowerCut F P θ u k) :
    localTests F P θ u k = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨_,h₁,h₂,_⟩ := window_iff.mp hp
  exact h₁.not_ge (h₂.trans h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ready_local (h : lowerCut F P θ u k < limit (L k)) :
    10000000*(5*exp (3*θ)+gap F P u k)^4 ≤ L k ∧
    exp (1000*θ)*1000000 ≤ L k := by
  have hi := inner_high (exp (3*θ)) _ (gap F P u k) (exp_pos (1000*θ)).le
  have hl := inner_large (exp (3*θ)) (exp (1000*θ)) (gap F P u k)
  unfold limit lowerCut at h
  unfold High at hi
  constructor <;> linarith [exp_pos (1000*θ)]

end Weighted

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end
