import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfAllFields
import Conjectures.LanglandsBridges.Assembly.LiuV4.FormGround
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial
set_option maxHeartbeats 6000000
variable {F L : Type} [Field F] [Field L] {m : ℕ}

def DefinedOver (F : Type) [Field F] (H : Subgroup (U (Fin m) (B F))) :=
  let van := fun f : MvPolynomial (Index m) (B F) => ∀ x ∈ H, eval (coords x) f = 0
  ∀ f, van f → f ∈ Ideal.span {q | van q ∧ ∃ a : MvPolynomial (Index m) F,
    MvPolynomial.map (algebraMap F (B F)) a = q}

theorem equations {H : Subgroup (U (Fin m) (B F))} (h : DefinedOver F H)
    (e : B F →+* L) (x : U (Fin m) L) :
    Point e H x ↔ ∀ p : MvPolynomial (Index m) F,
      (∀ y ∈ H, eval₂ (algebraMap F (B F)) (coords y) p = 0) →
      eval₂Hom (e.comp (algebraMap F (B F))) (coords x) p = 0 := by
  constructor
  · intro hx p hp
    rw [← eval₂Hom_map_hom]
    apply hx
    intro y hy
    change eval (coords y) _ = _
    rw [eval_map]
    exact hp y hy
  intro hx q hq
  let I := RingHom.ker (eval₂Hom e (coords x))
  suffices q ∈ I from this
  apply Ideal.span_le.mpr _ (h q hq)
  rintro f ⟨hf,p,rfl⟩
  change eval₂Hom e (coords x) _ = 0
  rw [eval₂Hom_map_hom]
  apply hx
  intro y hy
  rw [← eval_map]
  exact hf y hy

variable [TopologicalSpace L] [IsTopologicalDivisionRing L]
noncomputable def incl (e : B F →+* L) : F →+* ground e :=
  (e.comp (algebraMap F (B F))).codRestrict (ground e)
    (fun a => Subfield.le_topologicalClosure _ (show e (algebraMap F (B F) a) ∈
      (e.comp (algebraMap F (B F))).fieldRange from ⟨a,rfl⟩))

#print axioms equations
end LiuGlobalTransfer.Hopf
