
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.LubinTate
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Brauer


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

namespace Filtration

variable {G : Type*} [Group G] [Finite G] {F : Filtration G}

theorem HasseArf.conductor (h : F.HasseArf) (χ : G →* ℂˣ) (n : ℕ) :
    F.upper n ≤ χ.ker ↔ F.artin χ ≤ n := by
  by_cases h₀ : F.lower 0 ≤ χ.ker
  · rw [(F.unramified h₀).2]
    exact iff_of_true ((F.upper_index _).le.trans ((F.anti (Nat.zero_le _)).trans h₀))
      (Nat.cast_nonneg n)
  obtain ⟨i,hi,hj⟩ := F.last_active h₀
  obtain ⟨m,hm⟩ := h _ (F.last_jump hi hj)
  have hh := F.active_iff h₀ n
  rw [F.swan_at hi hj,hm] at hh
  rw [← not_iff_not, hh, F.artin_at hi hj, hm, not_le]
  norm_cast
  omega

theorem natural_cast {x : ℚ} (hx : 0 ≤ x) :
    Natural x ↔ ∃ m : ℤ, x = m := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,by simp⟩
  · rintro ⟨n,rfl⟩
    have hn : 0 ≤ n := by exact_mod_cast hx
    exact ⟨n.toNat,by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]⟩

theorem conductors_nonneg (χ : G →* ℂˣ) : 0 ≤ F.swan χ ∧ 0 ≤ F.artin χ := by
  by_cases hu : F.lower 0 ≤ χ.ker
  · obtain ⟨hs, ha⟩ := F.unramified hu
    simp [hs,ha]
  obtain ⟨i,hi,hj⟩ := F.last_active hu
  rw [F.swan_at hi hj, F.artin_at hi hj]
  exact ⟨F.tick_nonneg _, add_nonneg (F.tick_nonneg _) zero_le_one⟩

variable {A : Type*} [CommGroup A] [Finite A] (D : Filtration A)

theorem serre_integrality :
    (D.HasseArf ↔ ∀ χ : A →* ℂˣ, ∃ z : ℤ, D.swan χ = z) ∧
    (D.HasseArf ↔ ∀ χ : A →* ℂˣ, ∃ z : ℤ, D.artin χ = z) := by
  exact ⟨D.serre_swan.trans (forall_congr' fun _ =>
      natural_cast (conductors_nonneg _).1),
    D.serre_artin.trans (forall_congr' fun _ =>
      natural_cast (conductors_nonneg _).2)⟩

end Filtration

namespace LocalExtension
open Filtration
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional K L] [IsGalois K L] {E : LocalExtension K L}

/-- Equivalence of the conductor defined by the Artin sum and the
least unit depth killing the character under local reciprocity. -/
theorem unit_depth (R : E.Reciprocity) (h : E.groups.HasseArf)
    (χ : (L ≃ₐ[K] L) →* ℂˣ) (n : ℕ) :
    (∀ u ∈ principalUnits K n, χ (R.theta u) = 1) ↔ E.groups.artin χ ≤ n := by
  rw [← h.conductor]
  constructor
  · intro hu g hg
    obtain ⟨u,hm,rfl⟩ := (R.integer_layers n).le hg
    exact hu _ hm
  · intro he u hu
    exact he ((R.integer_layers n).ge ⟨u,hu,rfl⟩)

/-- Faithful cyclic characters detect the actual norm subgroup. -/
theorem norm_depth (R : E.Reciprocity) (h : E.groups.HasseArf)
    (χ : (L ≃ₐ[K] L) →* ℂˣ) (faithful : Function.Injective χ) (n : ℕ) :
    (∀ u ∈ principalUnits K n, ∃ x : Lˣ, Units.map (Algebra.norm K) x = u) ↔
      E.groups.artin χ ≤ n := by
  rw [← unit_depth R h]
  refine forall_congr' fun u => forall_congr' fun _ => ?_
  change u ∈ (Units.map (Algebra.norm K (S := L))).range ↔ _
  rw [← R.norm_kernel, MonoidHom.mem_ker]
  exact ⟨fun he => by rw [he, map_one], fun he => faithful (he.trans (map_one χ).symm)⟩

theorem abelian_cover {B : Type*} [Group B] [Finite B] {P : Filtration B}
    (R : E.Reciprocity) (D : P.LubinTate) (π : B →* (L ≃ₐ[K] L))
    (law : ∀ v : ℚ, 0 ≤ v → (P.upper v).map π = E.groups.upper v) :
    E.groups.HasseArf ∧ E.Lift R ∧
    ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, Natural (E.groups.swan χ) ∧ Natural (E.groups.artin χ) ∧
      ∀ n : ℕ, (∀ u ∈ principalUnits K n, χ (R.theta u) = 1) ↔ E.groups.artin χ ≤ n := by
  have h := hasseArf_of_cover D π law
  exact ⟨h, (E.lift_iff R).mpr h, fun χ =>
    ⟨(h.lines _ χ).1, (h.lines _ χ).2, unit_depth R h χ⟩⟩

end LocalExtension
end LanglandsGaloisGeo.HasseArfSatake
