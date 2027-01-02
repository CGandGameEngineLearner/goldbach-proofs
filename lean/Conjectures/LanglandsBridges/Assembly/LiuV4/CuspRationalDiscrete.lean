import Conjectures.LanglandsBridges.Assembly.LiuV4.PeriodDone
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspCompactPeriods
namespace LiuGlobalTransfer.Parabolic
open ResearchSupport.Defs.Ramanujan (Place)
open TMA RadA
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (V : Place F → ValuationSubring (B F))
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (H : ∀ v, Subgroup (U I (E (V v)))) (σ : G F →* Equiv.Perm I)
    (ho : ∀ v, IsOpen (Kloc V H v : Set (H v)))
include p hv ho in
theorem ratDiscrete (N : Subgroup (A V H)) :
    DiscreteTopology ((ratSG V H σ).comap N.subtype) := by
  classical
  let : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨ho⟩
  let : IsTopologicalGroup (A V H) := inferInstance
  have pair : ∀ᶠ v in Filter.cofinite, intPair (O (V v)) (1 : U I (E (V v))) := by
    apply Filter.Eventually.of_forall
    intro v
    exact (Kloc V H v).one_mem
  obtain ⟨W,op,mem,only⟩ := TMA.disc (fun _ => 1) σ (ZMod p) V hv (fun _ => 1) pair H ho
  let D := (ratSG V H σ).comap N.subtype
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have eq : (fun d : D => d.val.val) ⁻¹' W = ({1} : Set D) := by
    ext d
    constructor
    · intro h
      apply Subtype.ext
      apply Subtype.ext
      apply only d.val.val h
      obtain ⟨y,hy,ey⟩ := d.property
      refine ⟨y,hy,fun v => ?_⟩
      simp only [iso,Units.val_one,show (1 : U I (E (V v))).inv = 1 by rfl,one_mul,mul_one]
      exact ey v
    · rintro (rfl : d = 1)
      exact mem
  rw [← eq]
  exact op.preimage (continuous_subtype_val.comp continuous_subtype_val)
#print axioms ratDiscrete
end LiuGlobalTransfer.Parabolic
