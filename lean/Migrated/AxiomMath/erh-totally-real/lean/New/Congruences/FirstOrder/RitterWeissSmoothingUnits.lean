import New.Congruences.FirstOrder.RitterWeissAuxiliaryUnits
import Lib.General.Algebra.NakayamaTateProjective

/-! # The residual term at a dyadic smoothing prime

At a prime of odd residue characteristic in the smoothing modulus the
residual coefficient is the group of principal units. Squaring is bijective
on that group, so every subgroup of the dyadic Sylow group has vanishing
positive-degree cohomology there in degrees one and two. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped NumberField.AdeleRing MonoidAlgebra
variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)
  {B : Finset (FinPlace K)} {T : Set (FinPlace K)}
local notation "U" => auxiliaryUnitsAt w (residualUnits B (rayIdeleSubgroup K B T))

/-- At a smoothing coordinate the ray condition gives exactly the principal units. -/
theorem mem_residual_at_smoothing (hB : w ∉ B) (hT : w ∈ T) (x : (LocField w)ˣ) :
    x ∈ U ↔ Valued.v ((x : LocField w) - 1) < 1 := by
  constructor
  · intro hx
    simpa only [locIdele_apply_self] using hx.1.1 w hT
  · intro hx
    refine ⟨⟨?_, ?_⟩, Subgroup.mem_iInf.mpr fun v ↦ ?_⟩
    · intro v _
      by_cases h : v = w
      · subst v
        simpa only [locIdele_apply_self] using hx
      · simp [locIdele_apply_of_ne h]
    · intro v hv
      have h : v ≠ w := fun e ↦ hv (Or.inr (e ▸ hT))
      simp [locIdele_apply_of_ne h]
    · have hne : v.val ≠ w := fun e ↦ hB (e ▸ v.property)
      exact Units.ext (locIdele_apply_of_ne hne x)

/-- Raising a principal unit to any power invertible at the smoothing place is bijective. -/
theorem bijective_pow_residual_at_smoothing {m : ℕ} (hB : w ∉ B) (hT : w ∈ T)
    (hm : (m : 𝓞 K) ∉ w.asIdeal) : Function.Bijective (fun x : U ↦ x ^ m) := by
  have hv := val_natCast_eq_one_of_notMem (ℓ := m) hm
  have memU := mem_residual_at_smoothing w hB hT
  constructor
  · apply (injective_iff_map_eq_one (powMonoidHom (α := U) m)).2
    intro x hx
    exact Subtype.ext (Units.ext (eq_one_of_principal_pow w hv ((memU x.val).mp x.property)
      (congrArg (fun a : U ↦ (a.val : LocField w)) hx)))
  · intro x
    obtain ⟨y,hy,hprincipal⟩ := exists_principal_pow_root w hv ((memU x.val).mp x.property)
    exact ⟨⟨y,(memU y).mpr hprincipal⟩, Subtype.ext (Units.ext hy)⟩

/-- Squaring on the principal units at a dyadic smoothing prime. -/
theorem bijective_sq_residual_at_smoothing (hB : w ∉ B) (hT : w ∈ T)
    (h₂ : (2 : 𝓞 K) ∉ w.asIdeal) : Function.Bijective (fun x : U ↦ x ^ 2) :=
  bijective_pow_residual_at_smoothing w hB hT h₂

theorem cohomology_of_card_bijective {P M : Type} [Group P] [Fintype P]
    [AddCommGroup M] [Module ℤ[P] M] (hc : Function.Bijective (fun x : M ↦ Fintype.card P • x)) :
    New.Selmer.H1Vanishes ℤ P M ∧ New.Selmer.H2Vanishes ℤ P M := by
  classical
  constructor
  · intro z hz
    let t := ∑ g : P, z g
    obtain ⟨a, ha⟩ := hc.surjective (-t)
    refine ⟨a, fun g ↦ hc.injective ?_⟩
    have e : t = Fintype.card P • z g + MonoidAlgebra.single g (1 : ℤ) • t := by
      calc
        _ = ∑ j : P, z (g * j) := (Equiv.sum_comp (Equiv.mulLeft g) z).symm
        _ = _ := by simp only [hz, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.smul_sum, t]
    change Fintype.card P • a = -t at ha
    change Fintype.card P • z g = _
    rw [nsmul_sub, ← smul_comm (MonoidAlgebra.single g (1 : ℤ)), ha, smul_neg]
    rw [neg_sub_neg]
    exact eq_sub_iff_add_eq.mpr e.symm
  · intro f hf
    let r := fun g ↦ ∑ k : P, f (g,k)
    choose c hc' using fun g ↦ hc.surjective (r g)
    change ∀ g, Fintype.card P • c g = r g at hc'
    refine ⟨c, fun g h ↦ hc.injective ?_⟩
    have es : (∑ k : P, (MonoidAlgebra.single g (1 : ℤ) • f (h,k) - f (g*h,k) + f (g,h*k) - f (g,h))) = 0 := by
      simp only [hf, Finset.sum_const_zero]
    have perm : (∑ k : P, f (g,h*k)) = r g := Equiv.sum_comp (Equiv.mulLeft h) (fun k ↦ f (g,k))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Finset.smul_sum, perm] at es
    change Fintype.card P • f (g,h) = Fintype.card P • _
    rw [nsmul_add, nsmul_sub, ← smul_comm (MonoidAlgebra.single g (1 : ℤ)), hc', hc', hc']
    exact (sub_eq_zero.mp es).symm

/-- Both obstructions vanish on the physical principal units at the smoothing
place for any action of a finite 2-group, including the restricted place action. -/
theorem smoothingUnits_h1_h2 (hB : w ∉ B) (hT : w ∈ T) (h₂ : (2 : 𝓞 K) ∉ w.asIdeal)
    (P : Type) [Group P] [Fintype P] (hP : IsPGroup 2 P) [Module ℤ[P] (Additive U)] :
    New.Selmer.H1Vanishes ℤ P (Additive U) ∧ New.Selmer.H2Vanishes ℤ P (Additive U) := by
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  apply cohomology_of_card_bijective
  rw [← Nat.card_eq_fintype_card, hn]
  have h2 : Function.Bijective (fun x : Additive U ↦ (2 : ℕ) • x) :=
    bijective_sq_residual_at_smoothing w hB hT h₂
  clear hn
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact Function.bijective_id
  | succ n ih =>
    rw [pow_succ]
    simpa only [mul_smul, Function.comp_def] using ih.comp h2

end New.OddPart.RitterWeiss.Tate
