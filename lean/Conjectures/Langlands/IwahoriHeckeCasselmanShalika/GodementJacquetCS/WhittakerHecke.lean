
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerCosets
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.BigOperators.Finprod


/-!
# Convolution on actual GLₙ(F) / GLₙ(O) cosets

The operator below uses the quotient itself, with no distinguished
system of representatives. Its support is finite by the echelon
bijection. For right invariant functions it agrees with summation over
the matrices parametrized by residue digits.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {lift : Fin q → F} {r : ℕ}

abbrev Indices (n q r : ℕ) :=
  Σ S : ↥((univ : Finset (Fin n)).powersetCard r), ↥(slots S.val) → Fin q

abbrev Fiber (O : Subring F) (t : GroupOf n F) :=
  {a : GroupOf n F ⧸ compact O n // ∃ g ∈ doubleCoset O t, QuotientGroup.mk g = a}

def toFiber (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    (p : Indices n q r) : Fiber O (torus hπ (column (front n r))) :=
  ⟨QuotientGroup.mk (rep hπ lift p.1.val p.2), _, rep_mem hπ R
    ((mem_powersetCard.mp p.1.property).2.trans (card_front hr).symm) _, rfl⟩

theorem toFiber_bijective (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n) :
    Function.Bijective (toFiber hπ R hr) := by
  constructor
  · rintro ⟨⟨S,hs⟩,v⟩ ⟨⟨T,ht⟩,w⟩ he
    have h : (QuotientGroup.mk (rep hπ lift S v) : GroupOf n F ⧸ compact O n) =
        QuotientGroup.mk (rep hπ lift T w) := congrArg Subtype.val he
    have heq := rep_injective hπ R (QuotientGroup.eq.mp h)
    cases heq
    rfl
  · rintro ⟨a, g, hg, rfl⟩
    obtain ⟨S, hs, v, hv⟩ := rep_cover hπ R hg
    have hm : S ∈ (univ : Finset (Fin n)).powersetCard r :=
      mem_powersetCard.mpr ⟨subset_univ _, hs.trans (card_front hr)⟩
    refine ⟨⟨⟨S, hm⟩, v⟩, Subtype.ext ?_⟩
    exact QuotientGroup.eq.mpr hv

/-- Counting measure on right cosets corresponds to vol(K)=1. -/
def operator (O : Subring F) (t : GroupOf n F)
    (W : GroupOf n F → ℂ) (g : GroupOf n F) : ℂ :=
  ∑ᶠ x : Fiber O t, W (g * x.val.out)

theorem operator_eq (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    {ψ : F → ℂ} {W : GroupOf n F → ℂ} (hW : Spherical O ψ W) (g : GroupOf n F) :
    operator O (torus hπ (column (front n r))) W g = convolution hπ lift r W g := by
  let E := Equiv.ofBijective _ (toFiber_bijective hπ R hr)
  let inst := Fintype.ofEquiv _ E
  rw [operator, finsum_eq_sum_of_fintype]
  trans ∑ p : Indices n q r, W (g * rep hπ lift p.1.val p.2)
  · symm
    apply Fintype.sum_equiv E
    intro p
    let k := (rep hπ lift p.1.val p.2)⁻¹ * (E p).val.out
    have hk : k ∈ compact O n := QuotientGroup.eq.mp (QuotientGroup.out_eq' (E p).val).symm
    have h := hW.right (g * rep hπ lift p.1.val p.2) k hk
    simpa only [k, mul_assoc, mul_inv_cancel_left] using h.symm
  · rw [Fintype.sum_sigma, convolution]
    exact sum_coe_sort _ (fun S => ∑ v : ↥(slots S) → Fin q, W (g * rep hπ lift S v))

/-- Radial part of the genuine spherical Hecke action. -/
theorem radial_operator (hπ : π ≠ 0) (R : Residues O π lift) (hr : r ≤ n)
    {ψ : F → ℂ} (triv : ∀ x ∈ O, ψ x = 1) {W : GroupOf n F → ℂ} (hW : Spherical O ψ W)
    {Q : ℂ} (hQ : Q ^ 2 = q) {μ : Fin n → ℤ} (hm : Antitone μ) :
    operator O (torus hπ (column (front n r))) W (torus hπ μ) =
    CS.hecke Q r (fun ν => W (torus hπ ν)) μ := by
  rw [operator_eq hπ R hr hW, radial hπ R.uniformizer triv hW hm R.integral hQ]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
