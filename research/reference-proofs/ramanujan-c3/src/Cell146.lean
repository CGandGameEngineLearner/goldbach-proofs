import RotationGroup146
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

open Matrix.SpecialLinearGroup
theorem explicit_cell (s : SL) (h : s.val 1 0 ≠ 0) :
    s = Integration.upper ((s.val 0 0 - 1) / s.val 1 0) * lower (s.val 1 0) * Integration.upper ((s.val 1 1 - 1) / s.val 1 0) := by
  have hd := s.property
  rw [Matrix.det_fin_two] at hd
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Integration.upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply] <;>
    field_simp <;> ring_nf
  linear_combination -hd


theorem cell_cont (hp : polynomialRoots φ) (s : SL) (h : s.val 1 0 ≠ 0) :
    ContinuousAt (fun x => (φ x).val) s := by
  have hu : Continuous (fun z => (φ (Integration.upper z)).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,he⟩ := hp.1 i j
    change Continuous (fun z => (φ (elementary z)).val i j)
    simp_rw [he]
    exact p.continuous
  have hl : Continuous (fun z => (φ (lower z)).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,he⟩ := hp.2 i j
    simp only [dagger_elementary] at he
    change Continuous (fun z => (φ (negative z)).val i j)
    change ∀ z, (φ (negative z)).val i j = p.eval z at he
    simp_rw [he]
    exact p.continuous
  have hc (i j : Fin 2) : Continuous (fun x : SL => x.val i j) := by fun_prop
  have ha := ((hc 0 0).continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div (hc 1 0).continuousAt h
  have hb := ((hc 1 1).continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div (hc 1 0).continuousAt h
  refine ((hu.continuousAt.comp ha).mul (hl.continuousAt.comp (hc 1 0).continuousAt) |>.mul
    (hu.continuousAt.comp hb)).congr ?_
  filter_upwards [(hc 1 0).continuousAt.eventually_ne h] with x hx
  conv => rhs;rw [explicit_cell x hx,map_mul,map_mul,Units.val_mul,Units.val_mul]
  rfl

#print axioms cell_cont

theorem rank_cont (hp : polynomialRoots φ) : Continuous (fun x => (φ x).val) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := lower 1 * x⁻¹
  have he : (a*x).val 1 0 ≠ 0 := by
    simp [a,lower,transvection_coe]
  have h := cell_cont φ hp _ he
  have hc : ContinuousAt (fun y => a*y) x := continuousAt_const.mul continuousAt_id
  have h' : ContinuousAt (fun y => (φ a⁻¹).val * (φ (a*y)).val) x :=
    continuousAt_const.mul (h.comp hc)
  simpa only [map_inv,map_mul,Units.val_mul,Units.inv_mul_cancel_left] using h'

theorem compact_rank : IsCompact (compactSL : Set SL) := by
  let A : Set (Matrix (Fin 2) (Fin 2) ℂ) := {M | ∀ i j, M i j ∈ Metric.closedBall 0 1}
  have hk : IsCompact A := isCompact_pi_infinite (fun _ =>
    isCompact_pi_infinite (fun _ => isCompact_closedBall (0 : ℂ) 1))
  have hc : IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hs : Topology.IsClosedEmbedding (fun u : SL => u.val) := hc.isClosedEmbedding_subtypeVal
  apply (hs.isCompact_preimage hk).of_isClosed_subset
  · exact isClosed_eq (continuous_subtype_val.matrix_conjTranspose.mul continuous_subtype_val)
      continuous_const
  intro x hx i j
  simpa using su_bound ⟨x,hx⟩ i j

#print axioms rank_cont
#print axioms compact_rank
