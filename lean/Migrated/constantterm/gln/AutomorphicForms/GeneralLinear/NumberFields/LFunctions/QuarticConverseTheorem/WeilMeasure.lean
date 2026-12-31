-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.ExplicitFormulaSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesAtOnePrime

open Filter Topology Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Ram QuaternionForms.Local.Fields
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Converse.Prime
open Automorphic (IsChar)
variable {p : Nat.Primes}

instance instSecondCountableTopologyGalPValNatPrime : SecondCountableTopology (PadicAbsoluteGaloisGroup p) :=
  have := Motives.GalQ.secondCountable
  let ι : Motives.Qbar →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  ((Weil.continuous_restrict ι).isClosedEmbedding (Weil.restrict_injective ι)).isEmbedding.secondCountableTopology

instance instSecondCountableTopologySubtypeProdGalPValNatPrimeMultiplicativeIntMemSubgroupWeilGroup : SecondCountableTopology (WeilGroup p) :=
  have : SecondCountableTopology (Multiplicative ℤ) := inferInstanceAs (SecondCountableTopology ℤ)
  TopologicalSpace.Subtype.secondCountableTopology _

abbrev S (p : Nat.Primes) (k : ℤ) : Set (LocalWeilGroupProdSphere p) := {g | WeilGroup.deg g.1 = k}

theorem isOpen_S (k : ℤ) : IsOpen (S p k) :=
  (isOpen_discrete {k}).preimage (Weil.Numbers.continuous_deg.comp continuous_fst)

theorem isCompact_S (k : ℤ) : IsCompact (S p k) := by
  convert (Weil.Numbers.isCompact_deg (p := p) k).prod (isCompact_univ (X := Lie.S3)) using 1
  ext g; simp

theorem meas_S (k : ℤ) : MeasurableSet (S p k) := (isOpen_S k).measurableSet

theorem one_mem_S : (1 : LocalWeilGroupProdSphere p) ∈ S p 0 := deg_one

instance : LocallyCompactSpace (LocalWeilGroupProdSphere p) :=
  (isCompact_S 0).locallyCompactSpace_of_mem_nhds_of_group ((isOpen_S 0).mem_nhds one_mem_S)

theorem volume_spec : (WeilGroup.volume p).IsHaarMeasure ∧ WeilGroup.volume p (S p 0) = 1 :=
  Classical.epsilon_spec (p := fun μ : Measure (LocalWeilGroupProdSphere p) => μ.IsHaarMeasure ∧ μ (S p 0) = 1)
    ⟨Measure.haarMeasure ⟨⟨S p 0, isCompact_S 0⟩, 1, (isOpen_S 0).interior_eq.symm ▸ one_mem_S⟩, inferInstance, Measure.haarMeasure_self⟩

instance instIsHaarMeasureProdSubtypeGalPValNatPrimeMultiplicativeIntMemSubgroupWeilGroupElemQuaternionRealS3Volume : (WeilGroup.volume p).IsHaarMeasure := volume_spec.1

theorem descends : Descends (LocalRamificationGroup p) := by
  convert (Local.isFiltration_ram p).descends.map (MonoidHom.inl _ Lie.S3) (Continuous.prodMk_left 1) using 2 with s
  ext ⟨a, b⟩
  exact ⟨fun h => ⟨a, h.1, Prod.ext rfl (Subgroup.mem_bot.1 h.2).symm⟩, by rintro ⟨c, h, ⟨⟩⟩; exact ⟨h, Subgroup.mem_bot.2 rfl⟩⟩

theorem deg_eq_zero_of_mem_localRamificationGroup {s : ℝ} {x : LocalWeilGroupProdSphere p} (h : x ∈ LocalRamificationGroup p s) : WeilGroup.deg x.1 = 0 ∧ x.2 = 1 := ⟨mem_inertia.1 h.1.1, h.2⟩

def dens (g : LocalWeilGroupProdSphere p) : ℝ≥0∞ := ‖WeilGroup.weilToQuaternion g‖ₑ ^ 2 / ‖1 - WeilGroup.weilToQuaternion g‖ₑ ^ 2

def m (p : Nat.Primes) (k : ℤ) : Measure (LocalWeilGroupProdSphere p) := ((WeilGroup.volume p).withDensity dens).restrict (S p k)

instance (k : ℤ) : SFinite (m p k) := by unfold m; infer_instance

theorem ae_spread (T : Set ℝ) : ∀ᵐ g ∂spread (LocalRamificationGroup p) T, g ∈ S p 0 := by
  rw [ae_iff]
  refine ((descends (p := p)).spread_apply (meas_S 0).compl T).trans ?_
  rw [lintegral_congr (g := fun _ => 0), lintegral_zero]
  exact fun r => ae_iff.1 ((ae_prob ((descends (p := p)).compact r)).mono fun x h => (deg_eq_zero_of_mem_localRamificationGroup h).1)

theorem restrict_zero : (WeilGroup.measure p).restrict (S p 0) = ENNReal.ofReal (Real.log (p : ℕ)) • (m p 0 + spread (LocalRamificationGroup p) (Set.Ioi 1)) := by
  rw [WeilGroup.measure, Measure.restrict_smul, Measure.restrict_add]
  congr 2
  exact Measure.restrict_eq_self_of_ae_mem (ae_spread _)

theorem log_pos : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)

end GeneralLinearForms.Converse.Prime
