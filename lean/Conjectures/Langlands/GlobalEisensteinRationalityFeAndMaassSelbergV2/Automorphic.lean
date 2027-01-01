import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Invariant
import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Position

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN IsDedekindDomain
open scoped Classical
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}
  {K : Subgroup (Big m A)} {U : Bool → Submodule ℂ (Big m A → ℂ)}
  {h : Big m A → ℤ} {w : Big m A → ℂ} {tw : Family (Big m A)}

abbrev index (φ : F →+* A) (m : ℕ) (i : Cosets φ m) (g : Big m A) := rep i * g
abbrev input (φ : F →+* A) (K : Subgroup (Big m A)) (h : Big m A → ℤ) (w : Big m A → ℂ)
    (U : Bool → Submodule ℂ (Big m A → ℂ)) (tw : Family (Big m A)) :=
  Data h w U (index φ m) tw (Slices.shifts (rationals φ (m+m)) K)

structure Level (φ : F →+* A) (K : Subgroup (Big m A)) (h : Big m A → ℤ)
    (w : Big m A → ℂ) (U : Bool → Submodule ℂ (Big m A → ℂ)) : Prop where
  fac : ∀ a b, h a = h b → w a = w b
  sec : ∀ e f, f ∈ U e → SectionData φ K f
  para : ∀ p ∈ Para m A ⊓ rationals φ (m+m), ∀ x, h (p*x) = h x
  rad : ∀ u ∈ radical A (m+m) m, ∀ x, h (u*x) = h x
  right : ∀ k ∈ K, ∀ x, h (x*k) = h x
  small : ∀ r s, 1 ≤ r → r < m → ∀ u ∈ smallRad A m r s, ∀ x, h (u*x) = h x
  scalar : ∀ z : Aˣ, ∀ x, h (central (m+m) z * x) = h x
  phase : ∀ z : Aˣ, ∃ c : ℂ, ∀ e f, f ∈ U e → ∀ g, f (central (m+m) z * g) = c * f g
  fin : ConstantTerm.FiniteSmall φ K

def seed (w : Big m A → ℂ) (x : space h U) (g : Big m A) := w g * x.val g

namespace Level
variable [Nontrivial A] (L : Level φ K h w U)
include L

omit [Nontrivial A] in
lemma cusp (r : ℕ) (s : Bool) (hr : 1 ≤ r) (hm : r < m) :
    ∀ x : space h U, cuspidal (rationals φ (m+m)) K (smallRad A m r s) (seed w x) := by
  apply induction
  · intro g B T _
    simp [seed]
  · intro x y hx hy g B T hT
    simp only [seed,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx g T hT) (hy g T hT)).trans (add_zero _)
  · intro c x hx g B T hT
    simp only [seed,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum]
    exact (congrArg (c * ·) (hx g T hT)).trans (mul_zero _)
  intro e f hf n g B T hT
  have hz := (L.sec e f hf).cusp r s hr hm g T hT
  have ht (i : smallRad A m r s ⧸ B) := L.small r s hr hm _ i.out.property g
  have wt (i : smallRad A m r s ⧸ B) := L.fac _ _ (ht i)
  by_cases hv : h g = n
  · simp only [seed,p_val hf,strip,wt,ht,hv,ite_true,← Finset.mul_sum]
    rw [hz,mul_zero]
  · simp only [seed,p_val hf,strip,wt,ht,ite_eq_right hv,mul_zero,Finset.sum_const_zero]

lemma properties (B : input φ K h w U tw) (x : space h U) : ConstantTerm.Seed φ K (seed w x) := by
  refine ⟨?_,?_,?_,fun r s hr hm => L.cusp r s hr hm x,fun g => B.sum g x⟩
  · intro p hp g
    have hh := L.para p hp g
    rw [seed,seed,L.fac _ _ hh,invariant hh (fun e f hf => para_invariance (L.sec e f hf) _ hp _) x]
  · intro k hk g
    have hh := L.right k hk g
    rw [seed,seed,L.fac _ _ hh,invariant hh (fun e f hf => (L.sec e f hf).right k hk _) x]
  · intro u hu g
    have hh := L.rad u hu g
    rw [seed,seed,L.fac _ _ hh,invariant hh (fun e f hf => (L.sec e f hf).invN u hu _) x]

set_option maxHeartbeats 1400000 in
lemma automorphic (B : input φ K h w U tw) (x : space h U) :
    ShiftSpace.autoLaws (rationals φ (m+m)) K (B.E x) := by
  have P := L.properties B x
  change ShiftSpace.autoLaws (rationals φ (m+m)) K (ConstantTerm.eisen (rationals φ (m+m)) (Para m A) (seed w x))
  refine ⟨ConstantTerm.eisen_left P.left,?_,?_,fun _ hr ht hn => ConstantTerm.off_middle P L.fin hr ht hn⟩
  · intro k hk g
    change ConstantTerm.eisen (rationals φ (m+m)) (Para m A) (seed w x) (g*k) = ConstantTerm.eisen (rationals φ (m+m)) (Para m A) (seed w x) g
    apply tsum_congr
    intro i
    rw [ConstantTerm.atRep,ConstantTerm.atRep,← mul_assoc,P.right k hk]
  · intro z g hg
    obtain ⟨c,hc⟩ := L.phase z
    have phase (t : Big m A) : seed w x (central (m+m) z*t) = c * seed w x t := by
      have hh := L.scalar z t
      rw [seed,seed,L.fac _ _ hh,covariant hh (fun e f hf => hc e f hf t) x,mul_left_comm]
    have he : B.E x (central (m+m) z*g) = c * B.E x g := by
      change ConstantTerm.eisen (rationals φ (m+m)) (Para m A) (seed w x) _ =
        c * ConstantTerm.eisen (rationals φ (m+m)) (Para m A) (seed w x) _
      rw [ConstantTerm.eisen,ConstantTerm.eisen,← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [ConstantTerm.atRep,ConstantTerm.atRep,← mul_assoc,← central_commute,mul_assoc,phase]
    change B.E x (central (m+m) z*g) = 0
    change B.E x g = 0 at hg
    rw [he,hg,mul_zero]
end Level
end
end Packet.Cuspidal