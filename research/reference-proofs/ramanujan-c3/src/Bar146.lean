import Diag146
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)
local notation "d2" => Integration.diagonal
local notation "P1" => SplitPoints 1 ℂ
local notation "S1" => modes ℂ 1

theorem bar_regular {g : P1 → ℂ} (hg : g ∈ weightSpan ℂ 1) :
    (fun t => star (g (barT t))) ∈ weightSpan ℂ 1 := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have e : (fun t => star (g (barT t))) =
      ∑ a ∈ c.support, star (c a) • ⇑(weightCharacter ℂ a) := by
    funext t
    rw [← hc]
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weightCharacter,
      MonoidHom.coe_mk,OneHom.coe_mk,bar_weight,Units.coe_map,star_sum,star_mul']
    simp
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

theorem dagger_diag (t : P1) : dagger (d2 (barT t 0)) = d2 (t 0) := by
  apply Subtype.ext
  change (Matrix.SpecialLinearGroup.diag2 _ (barT t 0).ne_zero).valᴴ = (Matrix.SpecialLinearGroup.diag2 _ (t 0).ne_zero).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.diag2_coe,barT]

theorem rotated_adj (H : Square m) (s : RankOne) (hs : s ∈ compactRank)
    (h : φ s ∈ isometries H) : adjointAt φ H s := by
  unfold adjointAt
  rw [dagger_inv s (Matrix.mem_unitaryGroup_iff'.mpr hs),map_inv]
  have he : star (φ s).val * H * (φ s).val = H := h
  calc
    _ = (star (φ s).val * H * (φ s).val) * ((φ s)⁻¹).val := by rw [Matrix.mul_assoc _ (φ s).val,Units.mul_inv,Matrix.mul_one]
    _ = _ := by rw [he]

#print axioms bar_regular
#print axioms dagger_diag
#print axioms rotated_adj
