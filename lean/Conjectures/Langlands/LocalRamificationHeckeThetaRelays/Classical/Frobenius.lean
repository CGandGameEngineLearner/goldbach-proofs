import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Transfer
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.SemidirectProduct

namespace LanglandsBCKit.LocalInterfaces

/-! On the unramified cyclic source, vertical isomorphism is twisted
conjugacy. Changing the degree uses the power in the semidirect product. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

open SemidirectProduct CategoryTheory


variable {G W L : Type*} [Group G] [Group W] [Group L]

def degreeMap (n : ℕ) := zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd n)

theorem basePower (w : W) (n : ℕ) :
    (zpowersHom W w).comp (degreeMap n) = zpowersHom W (w ^ n) := by
  apply MonoidHom.ext_mint
  simp [degreeMap]

def rescale (p : L →* W) (w : W) (n : ℕ) :
    Lifts p (zpowersHom W w) ⥤ Lifts p (zpowersHom W (w ^ n)) :=
  (basePower w n) ▸ restrict p (zpowersHom W w) (degreeMap n)

theorem readRescale {p : L →* W} {w : W} (A : Lifts p (zpowersHom W w)) (n : ℕ) :
    read ((rescale p w n).obj A) = (read A).comp (degreeMap n) := by
  unfold rescale
  generalize (basePower w n) = h
  generalize zpowersHom W (w ^ n) = c at h ⊢
  cases h
  exact readRestrict A _

variable (φ : W →* MulAut G) (w : W)

abbrev frobeniusSide :=
  Lifts (rightHom : G ⋊[φ] W →* W) (zpowersHom W w)

abbrev frobeniusClasses :=
  Classes (rightHom : G ⋊[φ] W →* W) (zpowersHom W w)

def frobenius (x : G) : frobeniusSide φ w :=
  ofHom (zpowersHom _ (⟨x,w⟩ : G ⋊[φ] W)) (by
    apply MonoidHom.ext_mint
    simp [rightHom])

theorem generator (x : G) :
    read (frobenius φ w x) (Multiplicative.ofAdd 1) = (⟨x,w⟩ : G ⋊[φ] W) := by
  simp [frobenius, readOf]

theorem cyclicSurjective : Function.Surjective (frobenius φ w) := by
  intro A
  let a := read A (Multiplicative.ofAdd 1)
  refine ⟨a.left, readInjective (MonoidHom.ext_mint ?_)⟩
  rw [generator]
  apply SemidirectProduct.ext
  · rfl
  · have h := DFunLike.congr_fun (over A) (Multiplicative.ofAdd 1)
    simpa [rightHom] using h.symm

theorem twisted (x y : G) :
    label (frobenius φ w x) = label (frobenius φ w y) ↔
      ∃ z, y = z * x * (φ w z)⁻¹ := by
  rw [labelEq]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht⟩ := (show z.val ∈ (inl : G →* G ⋊[φ] W).range by
      rw [range_inl_eq_ker_rightHom]
      exact z.property)
    have h := hz (Multiplicative.ofAdd 1)
    rw [generator, generator, ← ht] at h
    refine ⟨t, (eq_mul_inv_iff_mul_eq).mpr ?_⟩
    simpa using congrArg SemidirectProduct.left h.symm
  · rintro ⟨z,rfl⟩
    have h : SemiconjBy (inl z) (⟨x,w⟩ : G ⋊[φ] W)
        (⟨z * x * (φ w z)⁻¹,w⟩ : G ⋊[φ] W) := by
      apply SemidirectProduct.ext <;> simp [mul_assoc]
    refine ⟨⟨inl z, rightHom_inl z⟩, fun g => ?_⟩
    exact h.zpow_right g.toAdd

theorem power (x : G) (n : ℕ) :
    (rescale rightHom w n).obj (frobenius φ w x) =
      frobenius φ (w ^ n) ((⟨x,w⟩ : G ⋊[φ] W) ^ n).left := by
  apply readInjective
  rw [readRescale]
  apply MonoidHom.ext_mint
  rw [generator, MonoidHom.comp_apply]
  have e : degreeMap n (Multiplicative.ofAdd 1) = Multiplicative.ofAdd (n : ℤ) := by
    simp [degreeMap]
  rw [e, frobenius, readOf, zpowersHom_apply]
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd (n : ℤ)) = n from rfl, zpow_natCast]
  apply SemidirectProduct.ext
  · rfl
  · exact map_pow (rightHom : G ⋊[φ] W →* W) ⟨x,w⟩ n

end LanglandsBCLocal.Parameters
end

end LanglandsBCKit.LocalInterfaces
