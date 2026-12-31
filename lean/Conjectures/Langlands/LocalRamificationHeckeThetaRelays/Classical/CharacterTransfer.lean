import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.LinearLifts
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Dyadic

namespace LanglandsBCKit.LocalInterfaces

/-! Characters as maps of split L-groups. The ordinary parameter
category controls the determinant-twist square for the dyadic relay. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

variable {W : Type*} [Group W] [TopologicalSpace W] (V : Type*) [AddCommGroup V] [Module ℂ V]
  (χ : characters W)

def twistedFirst : (Module.End ℂ V)ˣ × W →* Module.End ℂ V where
  toFun a := (χ.val a.2 : ℂ) • a.1.val
  map_one' := by simp
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, LinearMap.smul_apply,
      mul_apply_eq_comp, map_smul, mul_smul]
    exact smul_comm _ _ _

def byCharacter : (Module.End ℂ V)ˣ × W →* (Module.End ℂ V)ˣ × W :=
  (twistedFirst V χ).toHomUnits.prod (splitProjection V W)

theorem byCharacterOver :
    (splitProjection V W).comp (byCharacter V χ) = splitProjection V W := rfl

variable {V} [Module.Finite ℂ V] {q : ℕ} {d : W →* Multiplicative ℤ} {φ : W}

theorem pushTwist (hq : 1 < q) (hV : Module.finrank ℂ V = 2)
    (D : Weil.Parameter d φ q V) :
    (push (Weil.liftProjection d hq) (byCharacter V χ) (byCharacterOver V χ)).obj
      (D.asLift hq hV) = (D.twist χ).asLift hq hV := by
  apply readInjective
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · apply Units.ext
    apply LinearMap.ext
    intro v
    change (χ.val a.right : ℂ) • D.integrate hq (D.square hV) a v =
      (D.twist χ).integrate hq ((D.twist χ).square hV) a v
    rw [Weil.Parameter.integrate_apply, Weil.Parameter.integrate_apply]
    change _ = (χ.val a.right : ℂ) • D.rep a.right v +
      a.left.toAdd • D.monodromy ((χ.val a.right : ℂ) • D.rep a.right v)
    rw [smul_add, map_smul, smul_comm]
  · rfl

theorem classTwist (hq : 1 < q) (hV : Module.finrank ℂ V = 2)
    (X : Weil.Classes d φ q V) :
    onClasses (push (Weil.liftProjection d hq) (byCharacter V χ) (byCharacterOver V χ))
      (Weil.embed hq hV X) = Weil.embed hq hV (Weil.twist χ X) := by
  induction X using Quotient.inductionOn with
  | _ D => exact congrArg label (pushTwist χ hq hV D)

end LanglandsBCLocal.Parameters

namespace LanglandsBCLocal.GL2.Inputs

universe u v

open Weil.LinearLifts
variable {F W : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {R : Reciprocity F W} {n : ℕ} {I : Type v} {L : Inputs R (2 ^ n)} {M : L.Models I}

theorem two : Module.finrank ℂ (ℂ × ℂ) = 2 := by simp [Module.finrank_prod]

theorem ordinary (hn : 0 < n) (tame : TameExhaustion M) (wild : WildExhaustion M)
    (smooth : SmoothExhaustion M) (left : L.WDConverse) (right : L.SmoothConverse) :
    let size : 1 < 2 ^ n := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hn.ne'
    let c := equivalence R.degree R.frobenius size two
    ∃! e : Labels R.degree R.frobenius size (ℂ × ℂ) ≃ Spectrum F,
      ∀ x, L.Matches x (e (c x)) := by
  intro size c
  obtain ⟨e, he, _⟩ := dyadicRelay hn tame wild smooth left right
  refine ⟨c.symm.trans e, fun x => ?_, fun f hf => Equiv.ext fun y => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact Orbit.compatibleTests he x
  · obtain ⟨x, rfl⟩ := c.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact Orbit.separates right ((hf x).symm.trans (Orbit.compatibleTests he x))

open LanglandsBCLocal.Parameters

theorem inverseTwist (size : 1 < 2 ^ n) {e : GL2.Parameters R (2 ^ n) ≃ Spectrum F}
    (he : L.Compatible e) (χ : characters Fˣ) (y : Spectrum F) :
    let ψ := pullCharacters R.invArt R.continuous χ
    onClasses (push (Weil.liftProjection R.degree size) (byCharacter (ℂ × ℂ) ψ)
      (byCharacterOver (ℂ × ℂ) ψ)) (Weil.embed size two (e.symm y)) =
        Weil.embed size two (e.symm (determinantTwists F 2 χ y)) := by
  intro ψ
  rw [classTwist]
  apply congrArg (Weil.embed size two)
  apply e.injective
  change e (arithmeticTwists R (2 ^ n) χ (e.symm y)) = _
  rw [he.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end LanglandsBCLocal.GL2.Inputs
end

end LanglandsBCKit.LocalInterfaces
