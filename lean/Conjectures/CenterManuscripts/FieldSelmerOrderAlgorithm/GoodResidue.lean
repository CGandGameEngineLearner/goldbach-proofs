import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodSpec
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodProper

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral


open scoped NNReal
open IsLocalRing

variable (A : Type) [NormedField A] [IsUltrametricDist A]

def normV : Valuation A ℝ≥0 := ⟨nnNormHom,IsUltrametricDist.nnNorm_add_le_max⟩

abbrev Ints := (normV A).valuationSubring
abbrev RF := ResidueField (Ints A)

variable {A}

lemma red_eq (x y : Ints A) :
    residue (Ints A) x = residue _ y ↔ ‖(x:A) - y‖ < 1 := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  change ¬ IsUnit (x-y) ↔ _
  rw [Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers (normV A)),
    show ¬ normV A (algebraMap (Ints A) A (x-y)) = 1 ↔ _ from
      (Iff.intro (lt_of_le_of_ne (show normV A (algebraMap (Ints A) A (x-y)) ≤ 1 from (x-y).property)) ne_of_lt)]
  exact NNReal.coe_lt_coe.symm

lemma finite_residue (A : Type) [NormedField A] [IsUltrametricDist A] [ProperSpace A] :
    Finite (RF A) := by
  let U := fun x : Ints A => Metric.ball x.val 1
  have hc : Metric.closedBall (0:A) 1 ⊆ ⋃ x : Ints A, U x := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact Set.mem_iUnion.mpr ⟨⟨x,NNReal.coe_le_coe.mp hx⟩,Metric.mem_ball_self one_pos⟩
  obtain ⟨t,ht⟩ := (isCompact_closedBall (0:A) 1).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hc
  apply Finite.of_surjective (fun x : t => residue (Ints A) x.val)
  intro a
  obtain ⟨x,rfl⟩ := residue_surjective a
  have hx : (x:A) ∈ Metric.closedBall (0:A) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right];exact NNReal.coe_le_coe.mpr x.property
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨⟨y,hy⟩,(red_eq x y |>.mpr ?_).symm⟩
  rw [← dist_eq_norm];exact hxy

lemma cyc_auto (F : Type) [Field F] [Finite F] :
    IsCyclic (F ≃+* F) ∧ Finite (F ≃+* F) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  letI := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let f : (F ≃+* F) →* (F ≃ₐ[ZMod p] F) :=
    { toFun := fun σ => {σ with commutes' := fun x => DFunLike.congr_fun (Subsingleton.elim (σ.toRingHom.comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) F)) x}
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y h
    exact RingEquiv.ext fun z => DFunLike.congr_fun h z
  exact ⟨isCyclic_of_injective f hi, Finite.of_injective f hi⟩


variable {U : Type} [Group U] {V : Type} [Field V] [Algebra V A]

def redAux (σ : A ≃ₐ[V] A) (hi : ∀ x, normV A (σ x) = normV A x) :
    Ints A ≃+* Ints A where
  toFun x := ⟨σ x,(hi x).trans_le x.property⟩
  invFun x := ⟨σ.symm x,by
    change normV A (σ.symm x) ≤ 1
    rw [← hi,σ.apply_symm_apply];exact x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add σ (x:A) (y:A))
  map_mul' x y := Subtype.ext (map_mul σ (x:A) (y:A))

lemma re_apply (e : Ints A ≃+* Ints A) (x : Ints A) :
    ResidueField.mapEquiv e (residue _ x) = residue _ (e x) := by
  rw [ResidueField.mapEquiv_apply,ResidueField.map_residue];rfl

def redAct (f : U →* (A ≃ₐ[V] A)) (hf : ∀ u x, normV A (f u x) = normV A x) :
    U →* (RF A ≃+* RF A) where
  toFun u := ResidueField.mapEquiv (redAux (f u) (hf u))
  map_one' := by
    apply RingEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    rw [re_apply]
    change residue (Ints A) _ = residue (Ints A) x
    apply congrArg (residue _)
    apply Subtype.ext
    change f 1 x.val = _
    rw [map_one];rfl
  map_mul' u v := by
    apply RingEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := residue_surjective x
    change _ = ResidueField.mapEquiv (redAux (f u) (hf u)) (ResidueField.mapEquiv (redAux (f v) (hf v)) (residue _ x))
    rw [re_apply,re_apply,re_apply]
    apply congrArg (residue _)
    apply Subtype.ext
    change f (u*v) x.val = _
    rw [map_mul];rfl

lemma red_gen [ProperSpace A] (f : U →* (A ≃ₐ[V] A))
    (hf : ∀ u x, normV A (f u x) = normV A x) :
    ∃ ρ : U, ∀ τ : U, ∃ n : ℕ, ∀ x : A, normV A x ≤ 1 →
      normV A (f τ x - f (ρ^n) x) < 1 := by
  have := finite_residue A
  obtain ⟨hc,hf'⟩ := cyc_auto (RF A)
  let g := redAct f hf
  obtain ⟨⟨_,ρ,rfl⟩,hρ⟩ := IsCyclic.exists_monoid_generator (α:=g.range)
  refine ⟨ρ,fun τ => ?_⟩
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hρ ⟨g τ,τ,rfl⟩)
  have he : g (ρ^n) = g τ := (map_pow g ρ n).trans (congrArg Subtype.val hn)
  refine ⟨n,fun x hx => ?_⟩
  let t : Ints A := ⟨x,hx⟩
  have hz := DFunLike.congr_fun he.symm (residue _ t)
  change ResidueField.mapEquiv (redAux (f τ) (hf τ)) (residue _ t) = ResidueField.mapEquiv (redAux (f (ρ^n)) (hf _)) (residue _ t) at hz
  rw [re_apply,re_apply] at hz
  exact NNReal.coe_lt_coe.mp ((red_eq _ _).mp hz)


end
end SelOrder.Good
