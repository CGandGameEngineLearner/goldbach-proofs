import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerAction
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerIwasawa
import Mathlib.Analysis.Real.Sqrt

/-!
# Detecting nonzero spherical Whittaker families at the identity

Liu, 2612.0205v1, p. 63, Type A. Apply the integral Hecke equations
from the Langlands project to a family closed under the operators,
without requiring a simultaneous eigenfunction. Column induction on
the coweight lattice then propagates vanishing at the identity to
every group element. The family need not be a vector space.
-/

noncomputable section
namespace Liuxiv.WhittakerRadialDetection
open Finset LanglandsAutomorphic.GodementJacquetCS
open LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {π : F} {O : Subring F}
    (hπ : π ≠ 0) {lift : Fin q → F} (R : Residues O π lift) (ψ : F → ℂ)
    (ht : ∀ x ∈ O, ψ x = 1) (hd : ∃ b ∈ O, ψ (b * π⁻¹) ≠ 1)

def back (W : GroupOf n F → ℂ) (g : GroupOf n F) : ℂ :=
  W (g * torus hπ (fun _ => -1))

def step (O : Subring F) (r : ℕ) (W : GroupOf n F → ℂ) : GroupOf n F → ℂ :=
  operator O (torus hπ (column (front n r))) W

variable (A : Set (GroupOf n F → ℂ))

def closedUnder (O : Subring F) : Prop :=
  ∀ W ∈ A, Spherical O ψ W ∧ back hπ W ∈ A ∧ ∀ r, 0 < r → r ≤ n → step hπ O r W ∈ A

include R in
theorem digits_pos : 0 < q := by
  obtain ⟨i,_⟩ := R.exists_rep 0 O.zero_mem
  exact Nat.zero_lt_of_lt i.isLt

theorem back_apply (W : GroupOf n F → ℂ) (μ : Fin n → ℤ) :
    back hπ W (torus hπ (fun i => μ i + 1)) = W (torus hπ μ) := by
  rw [back,torus_add]
  congr 2
  funext i
  simp

include R ht in
theorem radial (W : GroupOf n F → ℂ) (hw : Spherical O ψ W)
    (μ : Fin n → ℤ) (hm : Antitone μ) (r : ℕ) (hr : r ≤ n) :
    step hπ O r W (torus hπ μ) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, (q : ℂ) ^ CS.free S *
        W (torus hπ (fun i => μ i + if i ∈ S then 1 else 0)) := by
  have hs : (↑(Real.sqrt (q : ℝ)) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  rw [step,radial_operator hπ R hr ht hw hs hm,CS.hecke,hs]

include R ht hd in
theorem torus_vanish (ha : closedUnder hπ ψ A O) (hz : ∀ W ∈ A, W 1 = 0) :
    ∀ μ : Fin n → ℤ, ∀ W ∈ A, W (torus hπ μ) = 0 := by
  refine CS.coweight_induction (fun μ => ∀ W ∈ A, W (torus hπ μ) = 0) ?_ ?_ ?_ ?_
  · intro W hw
    rw [torus_zero]
    exact hz W hw
  · intro μ hm W hw
    exact Whittaker.support hπ R.uniformizer hd (ha W hw).1 μ hm
  · intro μ _ ih W hw
    rw [← back_apply hπ W μ]
    exact ih _ (ha W hw).2.1
  · intro μ hm ih S hs smaller W hw
    have hr := card_le_univ S
    rw [Fintype.card_fin] at hr
    have hz' := ih _ ((ha W hw).2.2 S.card (card_pos.mpr hs) hr)
    have hmem : S ∈ (univ : Finset (Fin n)).powersetCard S.card :=
      mem_powersetCard.mpr ⟨subset_univ S,rfl⟩
    rw [radial hπ R ψ ht W (ha W hw).1 μ hm S.card hr, sum_eq_single_of_mem S hmem] at hz'
    · exact (mul_eq_zero.mp hz').resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (digits_pos R).ne'))
    · intro T ht' hne
      rw [smaller T (mem_powersetCard.mp ht').2 hne W hw,mul_zero]

include R ht hd in
theorem vanish (hdisc : discrete O π) (ha : closedUnder hπ ψ A O)
    (hz : ∀ W ∈ A, W 1 = 0) : ∀ W ∈ A, W = 0 := by
  intro W hw
  funext g
  obtain ⟨u,hu,μ,k,hk,rfl⟩ := iwasawa hπ R.uniformizer R.nonunit hdisc g
  have hW := (ha W hw).1
  rw [hW.right _ _ hk,hW.left _ _ hu,torus_vanish hπ R ψ ht hd A ha hz μ W hw,mul_zero]
  rfl

include R ht hd in
theorem detect (hdisc : discrete O π) (ha : closedUnder hπ ψ A O)
    (W : GroupOf n F → ℂ) (hw : W ∈ A) (hne : W ≠ 0) : ∃ V ∈ A, V 1 ≠ 0 := by
  by_contra! hz
  exact hne (vanish hπ R ψ ht hd A hdisc ha hz W hw)

include R ht hd in
theorem detect_iff (hdisc : discrete O π) (ha : closedUnder hπ ψ A O) :
    (∃ W ∈ A, W ≠ 0) ↔ ∃ W ∈ A, W 1 ≠ 0 := by
  constructor
  · rintro ⟨W,hw,hne⟩
    exact detect hπ R ψ ht hd A hdisc ha W hw hne
  · rintro ⟨W,hw,hne⟩
    exact ⟨W,hw,fun h => hne (by rw [h]; rfl)⟩

include R ht hd in
theorem normalize (hdisc : discrete O π) (ha : closedUnder hπ ψ A O)
    (hsmul : ∀ c : ℂ, ∀ W ∈ A, c • W ∈ A) (W : GroupOf n F → ℂ)
    (hw : W ∈ A) (hne : W ≠ 0) (z : ℂ) : ∃ V ∈ A, V 1 = z := by
  obtain ⟨V,hv,h1⟩ := detect hπ R ψ ht hd A hdisc ha W hw hne
  exact ⟨(z / V 1) • V,hsmul _ V hv,div_mul_cancel₀ z h1⟩

theorem inter {B : Set (GroupOf n F → ℂ)} (ha : closedUnder hπ ψ A O)
    (hb : closedUnder hπ ψ B O) : closedUnder hπ ψ (A ∩ B) O := by
  intro W hw
  obtain ⟨hs,hl,hr⟩ := ha W hw.1
  obtain ⟨_,hl',hr'⟩ := hb W hw.2
  exact ⟨hs,⟨hl,hl'⟩,fun r h1 h2 => ⟨hr r h1 h2,hr' r h1 h2⟩⟩

end Liuxiv.WhittakerRadialDetection
end
