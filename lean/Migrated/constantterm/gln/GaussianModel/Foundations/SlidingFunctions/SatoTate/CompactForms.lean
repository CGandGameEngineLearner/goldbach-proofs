-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.SlidingFunctions.SatoTate.MaximalCompact
import GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {n : ℕ} {G K : Submonoid (Mat n)} {H H' : Subgroup (GL (Fin n) ℂ)} {g : GL (Fin n) ℂ}

def mats (H : Subgroup (GL (Fin n) ℂ)) : Submonoid (Mat n) := H.toSubmonoid.map (Units.coeHom _)

@[simp] theorem val_mem_mats : g.1 ∈ mats H ↔ g ∈ H := Units.val_injective.mem_set_image

theorem isCompact_mats : IsCompact (mats H : Set (Mat n)) ↔ IsCompact (H : Set (GL (Fin n) ℂ)) :=
  open scoped Matrix.Norms.Operator in (Units.isOpenEmbedding_val (R := Mat n)).isCompact_iff.symm

def inner (g : GL (Fin n) ℂ) : Mat n ≃ₐ[ℂ] Mat n := MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct g)

theorem inner_apply (x) : inner g x = g.1 * x * g⁻¹.1 := rfl

def IsMaximal (G : Submonoid (Mat n)) : Subgroup (GL (Fin n) ℂ) → Prop :=
  Maximal fun H => IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G

namespace IsForm

theorem mem (f : IsForm G (mats H)) (h : H) : h.1.1 ∈ G := f.le (val_mem_mats.2 h.2)

theorem small (f : IsForm G (mats H)) : IsCompact (H : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H, g.1 ∈ G :=
  ⟨isCompact_mats.1 f.compact, fun g m => f.mem ⟨g, m⟩⟩

variable (f : IsForm G (mats H)) (a : Algebraic G)
include f a

theorem conj (m : g.1 ∈ G) : IsForm G (mats (H.map (MulAut.conj g))) := by
  convert f.map (inner g)
  · refine le_antisymm (fun x i => ⟨_, mul_mem (mul_mem (a.inv_mem m) i) m, by simp [inner_apply, mul_assoc]⟩) ?_
    rintro _ ⟨x, i, rfl⟩; exact mul_mem (mul_mem m i) (a.inv_mem m)
  · ext; simp [mats, inner_apply]

theorem exists_le (s : IsCompact (H' : Set (GL (Fin n) ℂ)) ∧ ∀ g ∈ H', g.1 ∈ G) : ∃ g : GL (Fin n) ℂ, g.1 ∈ G ∧ ∀ k ∈ H', g * k * g⁻¹ ∈ H := by
  obtain ⟨g, m, h⟩ := f.absorbs (K := mats H') (Submonoid.map_le_iff_le_comap.2 s.2) (isCompact_mats.2 s.1)
  obtain ⟨g, rfl⟩ := a.isUnit m
  refine ⟨g, m, fun k i => val_mem_mats.1 ?_⟩
  obtain ⟨h, j, e⟩ := h k (val_mem_mats.2 i)
  rwa [Units.val_mul, Units.val_mul, e, Units.mul_inv_cancel_right]

theorem maximal : IsMaximal G H := by
  refine ⟨f.small, fun K s l k i => ?_⟩
  obtain ⟨g, -, h⟩ := f.exists_le a s
  have : CompactSpace K := isCompact_iff_compactSpace.1 s.1
  have : Lie.IsLie K := open scoped Matrix.Norms.Operator in
    .of_rep ((Units.coeHom (Mat n)).comp K.subtype) (Units.continuous_val.comp continuous_subtype_val) (Units.val_injective.comp Subtype.val_injective)
  let c : K →* K := .mk' (fun k => ⟨_, l (h k k.2)⟩) (by simp)
  obtain ⟨x, -, ⟨⟩⟩ := (Lie.map_eq_of_le (S := ⊤) c (((continuous_const (y := g)).mul (continuous_subtype_val (p := fun k => k ∈ K))).mul_const g⁻¹ |>.subtype_mk (fun k => l (h k k.2))) (fun _ _ => by simp [c]) isClosed_univ le_top).ge (Subgroup.mem_top ⟨k, i⟩)
  exact h x x.2

end GaussianFoundations.SlidingFunctions.SatoTate.IsForm
