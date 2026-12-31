import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxExtract

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: retain the original pair of colors while passing to the survey.
-/

/- IndexedChart -/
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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

open Packing
variable {V₀ : Finset (𝓞 L₀)} {f : Packing.Id L₀ → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def idx (V₀ : Finset (𝓞 L₀)) := (Packing.generated V₀).toAddSubgroup.index

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem index_pos (hg : Module.finrank ℤ (Packing.generated V₀) = Module.finrank ℤ (𝓞 L₀)) :
    0 < idx V₀ := by
  obtain ⟨v,hv,hb,-⟩ := max_tuple (fullBasis L₀) hg
  have hi : Submodule.span ℤ (Set.range v) ≤ Packing.generated V₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (hv i)
  have h := AddSubgroup.index_dvd_of_le
    (show (Submodule.span ℤ (Set.range v)).toAddSubgroup ≤ (Packing.generated V₀).toAddSubgroup from hi)
  rw [index_value hb] at h
  exact Nat.pos_of_dvd_of_pos h (Int.natAbs_pos.mpr hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem index_upper (hg : Module.finrank ℤ (Packing.generated V₀) = Module.finrank ℤ (𝓞 L₀))
    (hs : ∀ x ∈ V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ)) (hx : ∑ σ, f σ ≤ Y) :
    (V₀.card:ℝ)*idx V₀ ≤ exp (Y + deg L₀^2 + 2*deg L₀) := by
  obtain ⟨v,hv,hc⟩ := pack_full (fullBasis L₀) hg (A₀ := Packing.generated V₀)
    (fun _ hx => Submodule.subset_span hx)
  rw [Embeddings.card] at hc
  have hp : (V₀.card:ℝ)*idx V₀ ≤
      3^Module.finrank ℚ L₀ * ((fullBasis L₀).det v).natAbs := by
    unfold idx; exact_mod_cast hc
  have hb := det_bound (v := v) (f:=f) (fun i σ => hs _ (hv i) σ)
  have h3 : (3:ℝ)^Module.finrank ℚ L₀ ≤ exp (2*deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) _).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]; rfl
  have hv' : (((fullBasis L₀).det v).natAbs:ℝ) ≤ ‖(cols v).det‖ := by
    rw [det_eq]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp
      (div_nonneg (PrimeMass.discr_log_nonneg L₀) (by norm_num)))
  exact hp.trans ((mul_le_mul h3 (hv'.trans hb) (by positivity) (exp_pos _).le).trans
    (by rw [← exp_add,exp_le_exp]; linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem not_thin (hs : ∀ x ∈ V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ))
    (hx : ∑ σ, f σ ≤ Y) (hy : 0 ≤ Y)
    (hl : exp (Y + 2*deg L₀ - Y / deg L₀) < V₀.card) :
    Module.finrank ℤ (Packing.generated V₀) = Module.finrank ℤ (𝓞 L₀) := by
  rcases (Packing.generated V₀).finrank_le.eq_or_lt with hh|hh
  · exact hh
  have hd := deg_pos L₀
  have hd' : 1 ≤ Module.finrank ℚ L₀ := Module.finrank_pos
  have he := one_le_exp (div_nonneg hy hd.le)
  let m := ⌈3*exp (Y/deg L₀)⌉₊
  have hm : 3*exp (Y/deg L₀) ≤ m := Nat.le_ceil _
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hk : (m:ℝ) ≤ exp (2+Y/deg L₀) := by
    have hu : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith [add_one_le_exp 1]
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*exp (Y/deg L₀))).le.trans
      (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (Y/deg L₀)).le])
  have hI : Contained ⊤ V₀ f := fun _ h => ⟨Submodule.mem_top,hs _ h⟩
  have hx' : ∑ σ, f σ ≤ logN (⊤ : Ideal (𝓞 L₀)) + Y := by simpa [logN] using hx
  have hb := pack_thin hm' hh (A₀ := (⊤ : Ideal (𝓞 L₀)).restrictScalars ℤ)
    (fun _ _ => Submodule.mem_top) (scaled_diff (show (⊤ : Ideal (𝓞 L₀)) ≠ 0 from top_ne_bot) hI hx' hm)
  rw [RingOfIntegers.rank] at hb
  exfalso
  refine hl.not_ge ((Nat.cast_le.mpr hb).trans ?_)
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
  change (deg L₀-1)*(2+Y/deg L₀) ≤ _
  linarith only [mul_div_cancel₀ Y hd.ne']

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem index_factor {V₀ : Finset (𝓞 F.K)} (hn : 0 < n) (hh : 2 ≤ H)
    (hd : (F.degree:ℝ) ≤ H) (hl : 20*H^3 ≤ L n)
    (hs : ∀ x ∈ V₀, ∀ σ, ‖emb σ x‖ ≤ radius F H (L n))
    (hc : (n:ℝ) ≤ exp H*V₀.card) :
    0 < idx V₀ ∧ (idx V₀:ℝ) ≤ exp (6*H^2) := by
  have hh' : 0 < H := by linarith
  have hd' : deg F.K ≤ H := hd
  have hp := deg_pos F.K
  let Y := L n + H^2
  let f : Packing.Id F.K → ℝ := fun _ => H + Wide.stretch F (L n)
  have hs' : ∀ x ∈ V₀, ∀ σ, ‖emb σ x‖ ≤ exp (f σ) := hs
  have hx : ∑ σ, f σ ≤ Y := by
    unfold f
    rw [sum_const,nsmul_eq_mul,card_univ,Embeddings.card,
      show (Module.finrank ℚ F.K:ℝ) = F.degree from rfl,mul_add,mul_comm _ (Wide.stretch ..),
      stretch_dim]
    unfold Y
    nlinarith
  have hz : 20*H^2 ≤ Y/deg F.K := by
    apply (le_div_iff₀ hp).mpr
    unfold Y
    linarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg H),sq_nonneg H]
  have hy : 0 ≤ Y := by unfold Y; have := L_pos hn; positivity
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₃ : exp (L n) ≤ exp 1 * (exp H * V₀.card) := by
    rw [exp_length hn]
    exact mul_le_mul h₂ hc (by positivity) (exp_pos _).le
  rw [← mul_assoc,← exp_add] at h₃
  have h₄ : exp (Y+2*deg F.K-Y/deg F.K) < (V₀.card:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (exp_pos (1+H)).le
    apply lt_of_lt_of_le _ h₃
    rw [← exp_add,exp_lt_exp]
    unfold Y at *
    nlinarith
  have hg := not_thin hs' hx hy h₄
  have hi := index_upper hg hs' hx
  refine ⟨index_pos hg,?_⟩
  apply le_of_mul_le_mul_left _ ((exp_pos _).trans h₄)
  apply hi.trans
  have h₅ : Y+deg F.K^2+2*deg F.K ≤ L n + (6*H^2-(1+H)) := by
    unfold Y
    nlinarith [pow_le_pow_left₀ hp.le hd' 2]
  calc
    _ ≤ exp (L n)*exp (6*H^2-(1+H)) := by rw [← exp_add]; exact exp_le_exp.mpr h₅
    _ ≤ exp (1+H)*V₀.card*exp (6*H^2-(1+H)) := by gcongr
    _ = _ := by rw [mul_comm (exp (1+H)),mul_assoc,← exp_add,add_sub_cancel]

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def multiples (F : StableField) (m : ℕ) : AddSubgroup ℂ :=
  (integral F).comap (AddMonoidHom.mulLeft (m:ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem multiply_iff : x ∈ multiples F m ↔ dil m x ∈ integral F := Iff.rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem multiply_more (hx : x ∈ multiples F m) (hm : m ∣ n) : x ∈ multiples F n := by
  obtain ⟨j,rfl⟩ := hm
  rw [multiply_iff,dil,Nat.cast_mul,mul_comm (m:ℂ),mul_assoc,← nsmul_eq_mul]
  exact (integral F).nsmul_mem (multiply_iff.mp hx) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem form_mem (h : ∀ i, β i ∈ A₀) (c : ι → ℤ) : form β c ∈ A₀ := by
  refine A₀.sum_mem ?_
  intro i _
  rw [← zsmul_eq_mul]
  exact A₀.zsmul_mem (h i) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clear_sum (rm : Room P F H) (hy : y ∈ n • P) :
    Capped F y (n*radius F H (L P.card)) ∧
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (n*H) ∧ y ∈ multiples F m := by
  induction n generalizing y with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hy
    subst y
    exact ⟨⟨0,by simp,fun σ => by simp⟩,1,by decide,by simp,(multiples F _).zero_mem⟩
  | succ n ih =>
    rw [succ_nsmul] at hy
    obtain ⟨u,hu,x,hx,rfl⟩ := mem_add.mp hy
    obtain ⟨ha,m,hm,he,hv⟩ := ih hu
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,exp_add]
    refine ⟨ha.add (rm.cap _ hx),m*rm.den x,Nat.mul_pos hm (rm.pos _ hx),
      by rw [Nat.cast_mul]; exact mul_le_mul he (rm.den_le _ hx) (by positivity) (by positivity),?_⟩
    have hx' : x ∈ multiples F (rm.den x) :=
      whole_in (show Progress.Whole F (dil (rm.den x) x) _ from
        ⟨rm.ok _ hx,(rm.cap _ hx).scale _⟩)
    exact (multiples F _).add_mem (multiply_more hv (dvd_mul_right _ _))
      (multiply_more hx' (dvd_mul_left _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clear_member (rm : Room P F H) (ch : Chart P ι) (hy : y ∈ ch.U) :
    Capped F y (8*radius F H (L P.card)) ∧
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (8*H) ∧ y ∈ multiples F m := by
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp (ch.inside hy)
  obtain ⟨hv',m,hm,h₁,ha⟩ := clear_sum rm hv
  obtain ⟨hw',n,hn,h₂,hb⟩ := clear_sum rm hw
  refine ⟨?_,m*n,Nat.mul_pos hm hn,?_,(multiples F _).sub_mem
    (multiply_more ha (dvd_mul_right _ _)) (multiply_more hb (dvd_mul_left _ _))⟩
  · convert hv'.sub hw' using 1
    push_cast
    ring
  · rw [Nat.cast_mul]
    refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
    rw [← exp_add,exp_le_exp]
    push_cast; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem clear_progression (rm : Room P F H) (ch : Chart P ι) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (Fintype.card ι * (8*H)) ∧
      ∀ i, ch.β i ∈ multiples F m := by
  choose q hq hq' he using fun i => (clear_member rm ch (ch.proper.mem i)).2
  refine ⟨∏ i, q i,Finset.prod_pos (fun _ _ => hq _),?_,
    fun i => multiply_more (he i) (dvd_prod_of_mem _ (mem_univ _))⟩
  rw [Nat.cast_prod,exp_nat_mul,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hq' i)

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev old (X : ℝ) := 10000*X

structure BlockData (P : Finset ℂ) (F : StableField) (X : ℝ)
    extends Layout P (exp (0.00001*X)) where
  ctx : BiConditions P F (old X)
  dim : (F.degree:ℝ) ≤ exp (0.00001*X)
  large : 1 ≤ X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev guardSize (X : ℝ) := amp 2000000 X
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev boundSize (X : ℝ) := exp (2100000*X)

namespace BlockData
variable (q : BlockData P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def shell := Signal.window q.chart.β q.chart.M (guardSize X)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def center := Signal.inner q.chart.β q.chart.M (guardSize X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_sub : q.center ⊆ q.shell :=
  core_mono _ (trim_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shell_sub : q.shell ⊆ q.chart.U := by
  rw [← q.chart.proper.image]
  exact core_mono _ (trim_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_zero : 0 ∈ q.center := core_zero _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_neg : ∀ x ∈ q.center, -x ∈ q.center := core_neg _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_sum {n : ℕ} (hn : n ≤ guardSize X) : n • q.center ⊆ q.shell :=
  core_trim _ _ _ hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scaled (hm : ∀ i, q.chart.β i ∈ multiples F m) :
    ∀ x ∈ q.chart.U, x ∈ multiples F m := by
  rw [← q.chart.proper.image]
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  exact form_mem hm u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def offsetDen := ∏ x ∈ q.chart.A, q.ctx.room.den x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem den_pos : 0 < q.offsetDen :=
  Finset.prod_pos fun _ hx => q.ctx.room.pos _ (q.chart.offsets hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem den_limit : (q.offsetDen:ℝ) ≤ exp (big 0.00001 X * exp (3*old X)) := by
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right q.cover (exp_pos (3*old X)).le)
  apply le_trans _ h
  rw [offsetDen,Nat.cast_prod,exp_nat_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ hx =>
    q.ctx.room.den_le _ (q.chart.offsets hx))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_set (hm : ∀ i, q.chart.β i ∈ multiples F m) :
    ∀ x ∈ P, x ∈ multiples F (m*q.offsetDen) := by
  intro x hx
  have hl : q.chart.label x ∈ P := q.chart.offsets (q.chart.mem x hx)
  have he : q.chart.label x ∈ multiples F (q.ctx.room.den (q.chart.label x)) :=
    whole_in (show Progress.Whole F (dil (q.ctx.room.den (q.chart.label x)) (q.chart.label x)) _
      from ⟨q.ctx.room.ok _ hl,(q.ctx.room.cap _ hl).scale _⟩)
  rw [q.chart.value _ hx]
  refine (multiples F _).add_mem (multiply_more he ?_)
    (multiply_more (form_mem hm _) (dvd_mul_right _ _))
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (q.chart.mem _ hx)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem guard_bound :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (q : BlockData P F t),
      (P.card:ℝ) ≤ exp (boundSize t) * q.center.card := by
  have he : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (0.00001*t) →
      big 0.00001 t * (2 * (guardSize t:ℝ))^(2*n) ≤ big 2100000 t := by
    unfold guardSize amp
    apply uniform_nat (by norm_num)
    intro f hf
    simp_rw [pow_mul]
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [he] with t ht P F q
  have h := inner_size q.chart.proper (show 0 < guardSize t from Nat.ceil_pos.mpr (big_pos' ..))
  rw [Fintype.card_fin] at h
  exact q.size.trans ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ht _ q.rank) (by positivity)))

end BlockData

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {q : BlockData P F X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def clearedCore (q : BlockData P F X) (m : ℕ) :=
  q.center.image (fun x => reprZ F (dil m x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem core_card (hm : 0 < m) (hc : ∀ i, q.chart.β i ∈ multiples F m) :
    (clearedCore q m).card = q.center.card := by
  have h (x) (hx : x ∈ q.center) : dil m x ∈ integral F :=
    q.scaled hc x (q.shell_sub (q.center_sub hx))
  apply card_image_iff.mpr
  intro x hx y hy he
  have hh : F.evalC (reprZ F (dil m x)) = F.evalC (reprZ F (dil m y)) :=
    congrArg F.evalC he
  rw [eval_rep (h _ hx),eval_rep (h _ hy)] at hh
  exact dil_inj hm hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem core_cap (hc : ∀ i, q.chart.β i ∈ multiples F m)
    (he : (m:ℝ) ≤ big 50000 X)
    (hh : 8 + exp (50000*X) + exp (3*old X) ≤ boundSize X)
    (hx : v₀ ∈ clearedCore q m) (σ : F.K →+* ℂ) :
    ‖emb σ v₀‖ ≤ radius F (boundSize X) (L P.card) := by
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  have hu := q.shell_sub (q.center_sub hx')
  rw [emb_rep (x:=dil m x) σ (multiply_iff.mp (q.scaled hc x hu))]
  have h := (clear_member q.ctx.room q.chart hu).1.scale m
  apply (picked h σ).trans
  have h₈ : (8:ℝ) ≤ exp 8 := by linarith [add_one_le_exp 8]
  apply (mul_le_mul he (mul_le_mul_of_nonneg_right h₈
    (by unfold radius; positivity : 0 ≤ radius F (exp (3*old X)) (L P.card)))
    (by unfold radius; positivity) (exp_pos _).le).trans
  unfold radius big
  simp only [← exp_add,exp_le_exp]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem core_index :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (q : BlockData P F t)
      {m : ℕ}, 0 < m → (m:ℝ) ≤ big 50000 t →
      (∀ i, q.chart.β i ∈ multiples F m) →
      0 < idx (clearedCore q m) ∧ (idx (clearedCore q m):ℝ) ≤ exp (6*boundSize t^2) := by
  have h : ∀ᶠ t : ℝ in atTop, 8+exp (50000*t)+exp (3*old t) ≤ boundSize t := by
    simp only [old,show (3:ℝ)*10000 = 30000 by norm_num,← mul_assoc,boundSize]
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ t : ℝ in atTop, 20*boundSize t^3 ≤ exp (1000000000000*old t) := by
    simp only [old,← mul_assoc,boundSize]
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [BlockData.guard_bound,h,hl,Growth.grows (by norm_num : (0:ℝ)<2100000) 2]
    with t hc h hl hh P F q m hm he hv
  have hd := q.dim.trans (exp_le_exp.mpr (show 0.00001*t ≤ 2100000*t by linarith [q.large]))
  refine index_factor (by have := q.ctx.many; omega : 0 < P.card) hh hd
    (hl.trans q.ctx.space) (fun _ hx => core_cap hv he h hx) ?_
  rw [core_card hm hv]
  exact hc q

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

namespace Rebox
variable {Aₛ Bₛ : Finset (Place F.K)} {𝒯 : Finset (Finset (Place F.K))} {ν ζ ψ₀ : ℝ}

variable {q : BlockData P F X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def obstruction (q : BlockData P F X) (m : ℕ) :=
  idx (clearedCore q m) * (m*q.offsetDen)

structure Survey (P : Finset ℂ) (F : StableField) (X : ℝ) extends BlockData P F X where
  baseDen : ℕ
  base_pos : 0 < baseDen
  base_clear : ∀ i, toBlockData.chart.β i ∈ multiples F baseDen
  index_ne : 0 < idx (clearedCore toBlockData baseDen)
  log_limit : log (obstruction toBlockData baseDen) ≤ big 0.001 X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem survey :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField},
      ∀ q : BlockData P F t, ∃ a₀ : Survey P F t, a₀.ctx = q.ctx := by
  have hm : ∀ᶠ t : ℝ in atTop, exp (0.00001*t)*(8*exp (3*old t)) ≤ exp (50000*t) := by
    simp only [old,← mul_assoc]; ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have he : ∀ᶠ t : ℝ in atTop, 6*boundSize t^2 +
      (exp (50000*t) + big 0.00001 t * exp (3*old t)) ≤ big 0.001 t := by
    simp only [boundSize,old,show ∀ t : ℝ, 3*(10000*t) = 30000*t by intro; ring]
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [hm,he,core_index] with t hm he hi P F q
  obtain ⟨m,hp,hl,hc⟩ := clear_progression q.ctx.room q.chart
  rw [Fintype.card_fin] at hl
  have hl' : (m:ℝ) ≤ big 50000 t :=
    hl.trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right q.rank (by positivity)).trans hm))
  obtain ⟨hi',hn⟩ := hi q hp hl' hc
  refine ⟨⟨q,m,hp,hc,hi',?_⟩,rfl⟩
  have hpos : 0 < (obstruction q m:ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hi' (Nat.mul_pos hp q.den_pos))
  rw [log_le_iff_le_exp hpos,obstruction,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul hn (mul_le_mul hl' q.den_limit (by positivity) (big_pos' ..).le)
    (by positivity) (exp_pos _).le).trans ?_
  rw [big,← exp_add,← exp_add,exp_le_exp]
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem supp_nat (hm : 0 < m) (p : Place F.K) :
    p ∈ supp F (m:ℂ) ↔ prime p ∣ m := by
  rw [mem_supp (whole_in (whole_const F m)) (Nat.cast_ne_zero.mpr hm.ne'),step_nat p hm,
      ← natural_order p hm.ne']
  exact_mod_cast Iff.rfl

namespace Survey
variable (a₀ : Survey P F X)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mult := a₀.baseDen*a₀.offsetDen
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def barrier := obstruction a₀.toBlockData a₀.baseDen
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def exceptSet := supp F (a₀.barrier:ℂ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mult_pos : 0 < a₀.mult := Nat.mul_pos a₀.base_pos a₀.den_pos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem barrier_pos : 0 < a₀.barrier := Nat.mul_pos a₀.index_ne a₀.mult_pos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mult_dvd : a₀.mult ∣ a₀.barrier := dvd_mul_left _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_pt : ∀ x ∈ P, x ∈ multiples F a₀.mult := a₀.in_set a₀.base_clear
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_chart : ∀ x ∈ a₀.chart.U, x ∈ multiples F a₀.mult :=
  fun _ hx => multiply_more (a₀.scaled a₀.base_clear _ hx) (dvd_mul_right _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem except_iff (p : Place F.K) : p ∈ a₀.exceptSet ↔ prime p ∣ a₀.barrier :=
  supp_nat a₀.barrier_pos p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mirror_iff (p : Place F.K) :
    F.mirror.act p ∈ a₀.exceptSet ↔ p ∈ a₀.exceptSet := by
  rw [a₀.except_iff,a₀.except_iff,mirror_prime]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem except_small :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (a₀ : Survey P F t),
      (a₀.exceptSet.card:ℝ) ≤ big 0.002 t := by
  have h : ∀ᶠ t : ℝ in atTop, 2*exp (0.00001*t)*big 0.001 t ≤ big 0.002 t := by
    ((with_reducible first | apply High.le | apply High.div_ceil | apply High.division | apply High.times); (with_reducible ((with_reducible repeat' first | (apply high_use; assumption) | apply High.grow | apply High.pow | apply High.mul | apply High.add | apply High.ceil | apply High.npow | apply High.exp' | apply High.simple); all_goals (try push_cast); all_goals (with_reducible repeat' first | (apply rate_use; assumption) | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add))); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [h] with t h P F a₀
  have he := supp_bound (whole_const F a₀.barrier) (Nat.cast_ne_zero.mpr a₀.barrier_pos.ne')
  have hn : 0 ≤ log (a₀.barrier:ℝ) := log_nonneg (by exact_mod_cast a₀.barrier_pos)
  exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left a₀.dim (by positivity))
    a₀.log_limit hn (by positivity)).trans h)

end Survey

end Rebox

end Terminal

end Wide

end Signal
end Erdos89.Rotation

end
end
