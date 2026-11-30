import New.Congruences.FirstOrder.RitterWeissAuxiliaryValuation
import Mathlib.RingTheory.DedekindDomain.Different

/-! # The finite roster of ramified places outside the marked sets -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField IsDedekindDomain
open scoped Classical Pointwise
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable (B : Finset (FinPlace K)) (T : Set (FinPlace K))
local notation "G" => K ≃ₐ[F] K

/-- Exactly the places where the DKSW lower term has two regular coordinates. -/
def omittedRamifiedPlaces : Finset (FinPlace K) :=
  (Ideal.finite_factors (differentIdeal_ne_bot : differentIdeal (𝓞 F) (𝓞 K) ≠ ⊥)).toFinset.filter
    (fun v ↦ v ∉ B ∧ v ∉ T)

theorem mem_omittedRamifiedPlaces (v : FinPlace K) :
    v ∈ omittedRamifiedPlaces (F := F) B T ↔
      v ∉ B ∧ v ∉ T ∧ v.asIdeal.ramificationIdx (𝓞 F) ≠ 1 := by
  rw [omittedRamifiedPlaces, Finset.mem_filter, Set.Finite.mem_toFinset]
  have h : ¬ v.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 K) ↔ v.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    not_dvd_differentIdeal_iff.trans Ideal.ramificationIdx_eq_one_iff.symm
  change (v.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 K)) ∧ _ ↔ _
  tauto

theorem omittedRamifiedPlaces_stable
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (g : G) (v : FinPlace K) (hv : v ∈ omittedRamifiedPlaces (F := F) B T) :
    g • v ∈ omittedRamifiedPlaces (F := F) B T := by
  obtain ⟨hb,ht,he⟩ := (mem_omittedRamifiedPlaces (F := F) B T v).mp hv
  exact (mem_omittedRamifiedPlaces (F := F) B T _).mpr
    ⟨fun h ↦ hb (by simpa using hB g⁻¹ _ h),fun h ↦ ht (by simpa using hT g⁻¹ _ h),fun h ↦
      he ((Ideal.ramificationIdx_smul (𝓞 F) v.asIdeal g).symm.trans h)⟩

/-- Finite orbit indices with one actual place chosen in each orbit. -/
abbrev omittedRamifiedOrbits := ↥((omittedRamifiedPlaces (F := F) B T).image
  (Quotient.mk (MulAction.orbitRel G (FinPlace K))))

private theorem representative_exists (i : omittedRamifiedOrbits (F := F) B T) :
    ∃ v ∈ omittedRamifiedPlaces (F := F) B T, Quotient.mk (MulAction.orbitRel G (FinPlace K)) v = i.val :=
  Finset.mem_image.mp i.property

def omittedRamifiedRepresentative (i : omittedRamifiedOrbits (F := F) B T) : FinPlace K :=
  (representative_exists B T i).choose

theorem omittedRamifiedRepresentative_mem (i : omittedRamifiedOrbits (F := F) B T) :
    omittedRamifiedRepresentative B T i ∈ omittedRamifiedPlaces (F := F) B T :=
  (representative_exists B T i).choose_spec.1

theorem omittedRamifiedRepresentative_orbit (i : omittedRamifiedOrbits (F := F) B T) :
    Quotient.mk (MulAction.orbitRel G (FinPlace K)) (omittedRamifiedRepresentative B T i) = i.val :=
  (representative_exists B T i).choose_spec.2

theorem omittedRamifiedRepresentative_covers (v : FinPlace K) (hv : v ∈ omittedRamifiedPlaces (F := F) B T) :
    ∃ i : omittedRamifiedOrbits (F := F) B T, ∃ g : G, g • omittedRamifiedRepresentative B T i = v := by
  let i : omittedRamifiedOrbits (F := F) B T := ⟨_,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  exact ⟨i, MulAction.orbitRel_apply.mp (Quotient.exact (omittedRamifiedRepresentative_orbit B T i).symm)⟩

theorem omittedRamifiedOrbits_isEmpty_iff :
    IsEmpty (omittedRamifiedOrbits (F := F) B T) ↔
      ∀ v : FinPlace K, v.asIdeal.ramificationIdx (𝓞 F) ≠ 1 → v ∈ (B : Set (FinPlace K)) ∪ T := by
  constructor
  · intro h v hv
    by_contra hm
    have hmem := (mem_omittedRamifiedPlaces (F := F) B T v).mpr ⟨fun h ↦ hm (Or.inl h), fun h ↦ hm (Or.inr h), hv⟩
    exact h.false (omittedRamifiedRepresentative_covers (F := F) B T v hmem).choose
  · intro h
    refine ⟨fun i ↦ ?_⟩
    obtain ⟨hb,ht,he⟩ := (mem_omittedRamifiedPlaces (F := F) B T _).mp (omittedRamifiedRepresentative_mem B T i)
    exact (h _ he).elim hb ht

end New.OddPart.RitterWeiss.Tate
