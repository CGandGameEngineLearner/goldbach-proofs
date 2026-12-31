
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Characters
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Valuation.Basic



noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Filtration
variable {G : Type*} [Group G] [Finite G] (F : Filtration G)

/-- The right endpoint criterion for a step filtration. -/
theorem hasseArf_iff_ceiling :
    F.HasseArf ↔ ∀ v : ℚ, 0 ≤ v → F.upper v ≤ F.upper (⌈v⌉₊ : ℚ) := by
  classical
  constructor
  · intro h v hv
    by_contra hn
    let n := F.index (⌈v⌉₊ : ℚ)
    have he : ∃ i, F.index v ≤ i ∧ F.lower i ≤ F.upper (⌈v⌉₊ : ℚ) :=
      ⟨n, F.index_mono (Nat.le_ceil v), (F.upper_index _).symm.le⟩
    obtain ⟨ha, hb⟩ := Nat.find_spec he
    have lt : F.index v < Nat.find he :=
      ha.lt_of_ne fun e => hn ((F.upper_index v).le.trans (e.symm ▸ hb))
    have hn' : Nat.find he ≤ n := Nat.find_min' he
      ⟨F.index_mono (Nat.le_ceil v), (F.upper_index _).symm.le⟩
    let i := Nat.find he - 1
    have hi : i + 1 = Nat.find he := Nat.sub_add_cancel (by omega)
    have prev : ¬ F.lower i ≤ F.upper (⌈v⌉₊ : ℚ) :=
      fun hi' => Nat.find_min he (show i < Nat.find he by omega) ⟨by omega, hi'⟩
    have drop : F.lower (i+1) < F.lower i :=
      lt_of_le_not_ge (F.anti i.le_succ) fun he' => prev (he'.trans (hi.symm ▸ hb))
    obtain ⟨m, hm⟩ := h _ ((F.jump_iff _).mpr ⟨i, rfl, drop⟩)
    have hvm : v ≤ m := hm ▸ F.index_le.mp (show F.index v ≤ i by omega)
    have hmi : F.index (⌈v⌉₊ : ℚ) ≤ i :=
      F.index_le.mpr (hm.symm ▸ Nat.cast_le.mpr (Nat.ceil_le.mpr hvm))
    change n ≤ i at hmi
    omega
  · intro h v hj
    refine ⟨⌈v⌉₊, (Nat.le_ceil v).eq_or_lt.resolve_right fun ht => ?_⟩
    exact hj.2 _ ht (le_antisymm (F.upper_anti ht.le) (h _ hj.1))

/-- Full compatibility with the upper numbering, stated using sets of units.
Only the two inclusions at v and its ceiling are used. -/
theorem hasseArf_of_reciprocity {U : Type*} [Group U] (units : ℕ → Set U)
    (θ : U →* G) (compatible : ∀ v : ℚ, 0 ≤ v →
      (F.upper v : Set G) = θ '' units ⌈v⌉₊) : F.HasseArf := by
  apply F.hasseArf_iff_ceiling.mpr
  intro v hv g hg
  change g ∈ (F.upper (⌈v⌉₊ : ℚ) : Set G)
  rw [compatible _ (Nat.cast_nonneg _), Nat.ceil_natCast, ← compatible _ hv]
  exact hg

/-- Passage to an arbitrary cyclic quotient. The quotient law is required
only in upper numbering, precisely where Herbrand's theorem applies. -/
theorem line_of_quotient (χ : G →* ℂˣ) (Q : Filtration (G ⧸ χ.ker))
    (law : ∀ v : ℚ, 0 ≤ v →
      (F.upper v).map (QuotientGroup.mk' χ.ker) = Q.upper v)
    (h : Q.HasseArf) : Natural (F.swan χ) ∧ Natural (F.artin χ) := by
  by_cases hu : F.lower 0 ≤ χ.ker
  · obtain ⟨a,b⟩ := F.unramified hu
    rw [a,b]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  obtain ⟨i, hi, hj⟩ := F.last_active hu
  have jump : Q.Jump (F.tick i) := by
    refine ⟨F.tick_nonneg i, fun w hw he => hi ?_⟩
    rw [← law _ ((F.tick_nonneg i).trans hw.le), ← law _ (F.tick_nonneg i), F.upper_tick] at he
    intro g hg
    obtain ⟨x,hx,hxg⟩ := Subgroup.mem_map.mp (he.symm ▸
      (Subgroup.mem_map_of_mem (QuotientGroup.mk' χ.ker) hg :
        QuotientGroup.mk' χ.ker g ∈ (F.lower i).map (QuotientGroup.mk' χ.ker)))
    have killed : F.upper w ≤ χ.ker := by
      rw [F.upper_index]
      exact (F.anti (Nat.lt_of_not_ge fun hh => hw.not_ge (F.index_le.mp hh))).trans hj
    exact (QuotientGroup.eq_one_iff g).mp (hxg.symm.trans
      ((QuotientGroup.eq_one_iff x).mpr (killed hx)))
  obtain ⟨m,hm⟩ := h _ jump
  rw [F.swan_at hi hj, F.artin_at hi hj, hm]
  exact ⟨⟨m,rfl⟩, ⟨m+1, by simp⟩⟩

end Filtration

open ValuativeRel

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- U⁰ is the whole unit group of the valuation ring. -/
def principalUnits (n : ℕ) : Set Kˣ :=
  {u | valuation K (u : K) = 1 ∧ valuation K ((u : K) - 1) ≤ uniformizer K ^ n}

/-- Normalization is intrinsic to each field. The condition on algebraMap
identifies the base valuation ring with the intersection with K. -/
structure LocalExtension [FiniteDimensional K L] [IsGalois K L] where
  compatible : ∀ x : K, valuation L (algebraMap K L x) ≤ 1 ↔ valuation K x ≤ 1
  groups : Filtration (L ≃ₐ[K] L)
  lower_iff : ∀ (i : ℕ) (g : L ≃ₐ[K] L), g ∈ groups.lower i ↔
    ∀ x : L, valuation L x ≤ 1 → valuation L (g x - x) ≤ uniformizer L ^ (i+1)

namespace LocalExtension
variable {K L} [FiniteDimensional K L] [IsGalois K L] (E : LocalExtension K L)

/-- A reciprocity map on K-units with its actual norm kernel. Surjectivity
already forces the Galois group to be abelian. -/
structure Reciprocity where
  theta : Kˣ →* (L ≃ₐ[K] L)
  onto : Function.Surjective theta
  norm_kernel : theta.ker = (Units.map (Algebra.norm K (S := L))).range
  integer_layers : ∀ n : ℕ, (E.groups.upper n : Set (L ≃ₐ[K] L)) =
    theta '' principalUnits K n

/-- The extra arithmetic lifting statement is isolated. It is enough to
lift elements of Gᵢ at the endpoints of the lower intervals. -/
def Lift (R : E.Reciprocity) : Prop :=
  ∀ i (g : L ≃ₐ[K] L), g ∈ E.groups.lower i →
    ∃ u ∈ principalUnits K ⌈E.groups.tick i⌉₊, R.theta u = g

theorem hasseArf (R : E.Reciprocity) (lift : E.Lift R) : E.groups.HasseArf := by
  apply E.groups.hasseArf_iff_ceiling.mpr
  intro v _ g hg
  rw [E.groups.upper_index] at hg
  have mem : g ∈ E.groups.upper (⌈E.groups.tick (E.groups.index v)⌉₊ : ℚ) := by
    change g ∈ (E.groups.upper _ : Set (L ≃ₐ[K] L))
    rw [R.integer_layers]
    exact lift _ g hg
  exact E.groups.upper_anti (Nat.cast_le.mpr (Nat.ceil_mono (E.groups.le_tick v))) mem

theorem lift_iff (R : E.Reciprocity) : E.Lift R ↔ E.groups.HasseArf := by
  refine ⟨E.hasseArf R, fun h i g hg => ?_⟩
  change g ∈ R.theta '' principalUnits K _
  rw [← R.integer_layers]
  exact E.groups.hasseArf_iff_ceiling.mp h _ (E.groups.tick_nonneg i)
    (by rwa [E.groups.upper_tick])

end LocalExtension
end LanglandsGaloisGeo.HasseArfSatake
