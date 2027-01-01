import Cell146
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

theorem bound_rank (hp : polynomialRoots φ) : Uniform (compactSL.map φ) := by
  have h (i j : Fin m) : ∃ b, ∀ x ∈ compactSL, ‖(φ x).val i j‖ ≤ b := by
    have hc : Continuous (fun x => (φ x).val i j) := by
      have := rank_cont φ hp
      exact (continuous_apply j).comp ((continuous_apply i).comp this)
    exact compact_rank.exists_bound_of_continuousOn hc.continuousOn
  choose b hb using h
  refine ⟨∑ i, ∑ j, |b i j|,?_⟩
  rintro _ ⟨x,hx,rfl⟩ i j
  refine ((hb i j x hx).trans (le_abs_self _)).trans ?_
  apply le_trans (Finset.single_le_sum (f := fun k => |b i k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun k => ∑ l, |b k l|)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)

theorem individual (i : SimpleIndex D) :
    ∃ H : Square m, H.PosDef ∧ (velocity (C.pin i.val))ᴴ * H =
      H * velocity ((lines C).v i) := by
  obtain ⟨H,hp,he⟩ := bounded_gram _ (bound_rank _ (rank_poly C i))
  have ha := three_adj _ H (rank_poly C i)
    (fun s hs => he ⟨s,three_ok s hs,rfl⟩)
  have h (z : ℂ) := adjoint_one _ (rank_poly C i) ha (star z)
  obtain ⟨P,hP⟩ := hp.isUnit
  have e : adjRoot P (C.pin i.val) = (lines C).v i := by
    funext z
    change dag P _ = _
    apply dag_eq
    have hz := h z
    unfold adjointAt at hz
    rw [rank_upper,rank_lower] at hz
    rw [hP]
    exact hz
  have heq := adjRoot_pair P (pinned_positive (C := C) i)
    (by rw [e];exact (lines C).root i)
  rw [e,hP] at heq
  exact ⟨H,hp,heq⟩

#print axioms individual
#print axioms bound_rank
