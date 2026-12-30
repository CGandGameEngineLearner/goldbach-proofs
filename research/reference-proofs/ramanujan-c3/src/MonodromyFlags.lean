import InertiaFlags
import InertialOrder
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Field Conjectures.GeneralizedRamanujan
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ} {s : GlobalLabel F ℓ ι B} {p : PlaceLift v}
  {t : TameSystem p ℓ} {Q : LocalWD p.frame (localDual B p)}


theorem monodromy_flags_unique (h : WDRestriction s p t Q)
    {u : TameSystem p ℓ} {R : LocalWD p.frame (localDual B p)} (h' : WDRestriction s p u R) :
    sameFlags Q.N R.N := by
  by_cases hz : Q.N = 0
  · have hr := (inertia_finite_exact h').mp ((inertia_finite_exact h).mpr hz)
    rw [hz,hr]
    exact fun _ => ⟨rfl,rfl⟩
  obtain ⟨a,ha⟩ := KummerInertiaNonzero F v p ℓ t ι
  have ha' : tameValue u ι a ≠ 0 := by
    intro he
    exact ((inertial_order h a).mp ((inertial_order h' a).mpr (Or.inl he))).elim ha hz
  obtain ⟨k,hk,ek⟩ := power_flags h a ha
  obtain ⟨l,hl,el⟩ := power_flags h' a ha'
  have e := el k hk
  rw [mul_comm l] at e
  intro j
  exact ⟨((ek l hl j).1.symm.trans (e j).1),((ek l hl j).2.symm.trans (e j).2)⟩

theorem monodromy_dimensions (h : WDRestriction s p t Q)
    {u : TameSystem p ℓ} {R : LocalWD p.frame (localDual B p)} (h' : WDRestriction s p u R)
    (i j : ℕ) : Module.finrank ℂ (LinearMap.ker (Q.N^i) ⊓ LinearMap.range (Q.N^j) : Submodule ℂ V) =
      Module.finrank ℂ (LinearMap.ker (R.N^i) ⊓ LinearMap.range (R.N^j) : Submodule ℂ V) := by
  rw [(monodromy_flags_unique h h' i).1,(monodromy_flags_unique h h' j).2]

#print axioms exp_unit_factor
#print axioms exp_flags
#print axioms inertia_flags
#print axioms power_flags
#print axioms monodromy_flags_unique
#print axioms monodromy_dimensions
