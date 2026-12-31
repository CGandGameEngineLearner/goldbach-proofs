
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.Weil.Swan
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.FieldTheory.Galois.Basic

/-! Lower numbering on a chosen valuation subring. Finiteness and the DVR
hypothesis enter only at the separation and termination steps. -/

noncomputable section
namespace LFInfra.Weil
open IsLocalRing

section Jets
variable (G R : Type*) [Group G] [CommRing R] [IsLocalRing R] [MulSemiringAction G R]

/-- Action by ring automorphisms on the quotient by the (i+1)-st power. -/
def jetAction (i : ℕ) : G →* RingAut (R ⧸ (maximalIdeal R) ^ (i+1)) where
  toFun g := Ideal.quotientEquiv _ _ (MulSemiringAction.toRingAut G R g) (by
    rw [Ideal.map_pow]
    exact congrArg (· ^ (i+1))
      (map_ringEquiv_maximalIdeal (MulSemiringAction.toRingAut G R g)).symm)
  map_one' := by
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk _) (one_smul G x)
  map_mul' g h := by
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk _) (mul_smul g h x)

theorem mem_jet_ker (i : ℕ) (g : G) :
    g ∈ (jetAction G R i).ker ↔ ∀ x : R, g • x - x ∈ maximalIdeal R ^ (i+1) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    apply Ideal.Quotient.eq.mp
    exact DFunLike.congr_fun h (Ideal.Quotient.mk _ x)
  · intro h
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (h x)
end Jets

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (A : ValuationSubring E)

/-- The i-th lower ramification subgroup inside Mathlib's decomposition group. -/
def lower (i : ℕ) : Subgroup (A.decompositionSubgroup K) :=
  (jetAction (A.decompositionSubgroup K) A i).ker

theorem mem_lower (i : ℕ) (σ : A.decompositionSubgroup K) :
    σ ∈ lower K A i ↔ ∀ x : A, σ • x - x ∈ maximalIdeal A ^ (i+1) :=
  mem_jet_ker _ _ _ _

theorem lower_normal (i : ℕ) : (lower K A i).Normal := MonoidHom.normal_ker _

theorem lower_antitone : Antitone (lower K A) := by
  intro i j hij σ hσ
  exact (mem_lower K A i σ).mpr fun x =>
    Ideal.pow_le_pow_right (Nat.succ_le_succ hij) ((mem_lower K A j σ).mp hσ x)

theorem lower_succ_le (i : ℕ) : lower K A (i+1) ≤ lower K A i :=
  lower_antitone K A (Nat.le_succ i)

theorem lower_zero : lower K A 0 = A.inertiaSubgroup K := by
  ext σ
  rw [mem_lower, pow_one]
  change _ ↔ σ ∈ (MulSemiringAction.toRingAut (A.decompositionSubgroup K) (ResidueField A)).ker
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    change residue A (σ • x) = residue A x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact h x
  · intro h x
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h (residue A x)

variable [IsDiscreteValuationRing A]

/-- Krull separation on A, followed by faithfulness on its fraction field. -/
theorem eq_one_of_mem_all (σ : A.decompositionSubgroup K)
    (h : ∀ i, σ ∈ lower K A i) : σ = 1 := by
  have fix (x : A) : σ • x = x := by
    have hm : σ • x - x ∈ ⨅ n : ℕ, maximalIdeal A ^ n := by
      apply Ideal.mem_iInf.mpr
      rintro (_ | n)
      · simp
      exact (mem_lower K A n σ).mp (h n) x
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', Ideal.mem_bot] at hm
    exact sub_eq_zero.mp hm
  apply Subtype.ext
  apply AlgEquiv.ext
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective A z
  have fixed (a : A) : σ.val (algebraMap A E a) = algebraMap A E a :=
    congrArg (fun u : A => (u : E)) (fix a)
  change σ.val _ = _
  rw [map_div₀, fixed, fixed]
  rfl

variable [FiniteDimensional K E]

/-- A finite decomposition group has one common cutoff for all nonidentity elements. -/
theorem lower_eventually_bot : ∃ m, lower K A m = ⊥ := by
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range (lower K A)) (Set.range_nonempty _)
  refine ⟨m, bot_unique fun σ hσ => Subgroup.mem_bot.mpr (eq_one_of_mem_all K A σ ?_)⟩
  intro i
  have hle := lower_antitone K A (le_max_left m i)
  have he := hle.eq_of_not_lt (hmin _ ⟨max m i, rfl⟩)
  exact lower_antitone K A (le_max_right m i) (he.symm ▸ hσ)

/-- The filtration is on inertia itself. The ambient decomposition group
need not act trivially on the residue field. -/
def lowerFiltration : Filtration (A.inertiaSubgroup K) where
  level i := (lower K A i).subgroupOf (A.inertiaSubgroup K)
  zero := by
    rw [lower_zero]
    exact top_unique fun σ _ => σ.property
  anti := fun _ _ h _ hσ => lower_antitone K A h hσ
  last := (lower_eventually_bot K A).choose
  stop := by
    apply bot_unique
    intro σ hσ
    have h := lower_succ_le K A _ (show σ.val ∈ lower K A
      ((lower_eventually_bot K A).choose + 1) from hσ)
    rw [(lower_eventually_bot K A).choose_spec, Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (Subtype.ext h)

theorem mem_lowerFiltration (i : ℕ) (σ : A.inertiaSubgroup K) :
    σ ∈ (lowerFiltration K A).level i ↔
      ∀ x : A, σ.val • x - x ∈ maximalIdeal A ^ (i+1) :=
  mem_lower K A i σ.val

/-- Swan vanishes precisely when every element congruent to the identity
modulo the square of the maximal ideal acts trivially on V. -/
theorem swan_lower_zero_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k (A.inertiaSubgroup K) V) :
    swan (lowerFiltration K A) ρ = 0 ↔
      ∀ σ : A.inertiaSubgroup K, (∀ x : A, σ.val • x - x ∈ maximalIdeal A ^ 2) → ρ σ = 1 := by
  rw [swan_zero_iff]
  exact ⟨fun h σ hσ => h ((mem_lowerFiltration K A 1 σ).mpr hσ),
    fun h σ hσ => h σ ((mem_lowerFiltration K A 1 σ).mp hσ)⟩

end LFInfra.Weil
