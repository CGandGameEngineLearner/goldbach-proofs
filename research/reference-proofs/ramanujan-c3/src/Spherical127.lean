import LocalCompact126
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P Q : LocalWD D B)

theorem spherical_spectrum (hp : PureZero P) (op : Q.openOrbit) (hz : Q.N = 0)
    (g : B.G) (hg : g.val ∈ B.J) (he : ∀ w, g * P.r w * g⁻¹ = Q.r w) :
    Matches P Q ∧ P.N = 0 ∧ UnitRoots (Q.r D.frob).val.val := by
  have hm := P.open_match Q (pure_has_open hp) op g hg he
  have hq := (PureZeroTransport W V D B P Q hm).mp hp
  refine ⟨hm,?_,?_⟩
  · obtain ⟨a,_,_,ha⟩ := hm
    change a.val.val * P.N * (a.val⁻¹).val = Q.N at ha
    have e := congrArg (fun X => (a.val⁻¹).val * X * a.val.val) (ha.trans hz)
    rwa [← mul_assoc,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,
      one_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one,mul_zero,zero_mul] at e
  intro x hx z hez
  apply ((primitive_pure_iff Q).mp hq).2 z
  exact (primitive_iff_root Q _ (complete_zero Q hz) z).mpr ⟨x,hx,hez⟩

#print axioms spherical_spectrum
