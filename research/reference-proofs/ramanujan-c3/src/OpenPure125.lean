import RestoreDet125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w)

def OpenPure {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (absoluteGaloisGroup F) V) : Prop :=
  {v : Ramanujan.Place F | ¬ UnitRoots (ρ ((Y v).toGlobal (Y v).frame.frob))}.Finite

def FiniteDetPurity (ι : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ringChar F ≠ ℓ →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (absoluteGaloisGroup F) V),
    SimpleBlock ρ ⊤ →
    (∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Continuous (fun g => ι.symm (l (ρ g x)))) →
    Set.Finite {v : Place F | ¬ UnramifiedAt ρ.toHomUnits v} →
    Set.Finite (Set.range fun g => LinearMap.det (ρ g)) → OpenPure Y ρ

include k in
theorem block_open_pure (law : FiniteDetPurity Y ι)
    (a : Ramanujan.Place F) (ha : UnitRoots (labelAction s ((Y a).toGlobal (Y a).frame.frob))) :
    ∃ c, NormalizesBlock s hl c ∧ OpenPure Y (shiftedBlock s hl c) ∧
    (∀ w, ‖c ((Y w).toGlobal (Y w).frame.frob)‖ = 1) ∧ OpenPure Y (blockAction hl.1) := by
  obtain ⟨c,hc⟩ := normalized_blocks s hl k Y
  have hp := law s.different L (shiftedBlock s hl c) (simple_shift _ _ hl)
    (hc.continuous s hl c) (hc.ramification s hl c) hc.2.2
  have hg := geometric_det_of_unramified s k Y
    Conjectures.GeneralizedRamanujan.UnramifiedGeometricImage L hl
  have hu (w) := hc.complex_unit s hl c _ (character_places k _ hg (Y w) (Y a)
    (unit_det (restrict_roots ha L (hl.1 _))))
  refine ⟨c,hc,hp,hu,hp.subset ?_⟩
  intro v hv he
  apply hv
  intro x hx z hz
  let g := (Y v).toGlobal (Y v).frame.frob
  have h := he x hx ((c g)⁻¹*z) (by
    change (c g)⁻¹ • blockAction hl.1 g x = _
    rw [show blockAction hl.1 g x = _ from hz,smul_smul])
  simpa only [g,norm_mul,norm_inv,hu,inv_one,one_mul] using h

#print axioms block_open_pure
