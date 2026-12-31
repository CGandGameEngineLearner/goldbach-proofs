
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierTile
import Mathlib.Topology.LocallyConstant.Basic


/-! # The lattice span is exactly the space of compactly supported locally constant functions -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def coset (A : Mat F n) (k : ℤ) : Set (Mat F n) := {X | X - A ∈ D.lattice k}

theorem π_lt : ‖D.π‖ < 1 := by
  rw [D.norm_π]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast D.q_gt)

theorem coset_basis {U : Set (Mat F n)} (hU : IsOpen U) {A : Mat F n} (h : A ∈ U) :
    ∃ k, D.coset A k ⊆ U := by
  let V : Set (Fin n → Fin n → F) := U
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp (show IsOpen V from hU) A h
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he D.π_lt
  refine ⟨k, fun X hX => hs <| Metric.closedBall_subset_ball hk ?_⟩
  have h₀ : 0 ≤ ‖D.π‖ ^ k := by positivity
  refine (dist_pi_le_iff h₀).mpr fun i => (dist_pi_le_iff h₀).mpr fun j => ?_
  rw [dist_eq_norm]
  simpa using hX i j

variable [IsUltrametricDist F]

theorem open_coset (A : Mat F n) (k : ℤ) : IsOpen (D.coset A k) :=
  (D.open_box (fun _ _ => k)).preimage (continuous_id.sub continuous_const)

theorem coset_le {A B C : Mat F n} {j k : ℤ} (h : ‖D.π‖ ^ j ≤ ‖D.π‖ ^ k)
    (hA : C ∈ D.coset A j) (hB : C ∈ D.coset B k) : D.coset A j ⊆ D.coset B k := by
  intro X hX
  have h₁ : X - C ∈ D.lattice j := by
    simpa [lattice, sub_eq_add_neg, add_assoc] using D.add_mem_box hX (D.neg_mem_box hA)
  have h₂ : X - C ∈ D.lattice k := fun i l => le_trans (h₁ i l) h
  show X - B ∈ D.lattice k
  simpa [lattice] using D.add_mem_box h₂ hB

theorem cell_mul_cell_mem (A B : Mat F n) (j k : ℤ) :
    D.cell A j * D.cell B k ∈ D.schwartz := by
  have he : D.cell A j * D.cell B k = (D.coset A j ∩ D.coset B k).indicator 1 := by
    funext X
    change (D.coset A j).indicator (1 : Mat F n → ℂ) X * (D.coset B k).indicator 1 X = _
    by_cases ha : X ∈ D.coset A j <;> by_cases hb : X ∈ D.coset B k <;>
      simp [ha, hb, Set.indicator]
  rw [he]
  rcases (D.coset A j ∩ D.coset B k).eq_empty_or_nonempty with h|⟨C, ha, hb⟩
  · rw [h, Set.indicator_empty]
    exact D.schwartz.zero_mem
  rcases le_total (‖D.π‖ ^ j) (‖D.π‖ ^ k) with h|h
  · rw [Set.inter_eq_self_of_subset_left (D.coset_le h ha hb)]
    exact D.cell_mem A j
  · rw [Set.inter_eq_self_of_subset_right (D.coset_le h hb ha)]
    exact D.cell_mem B k

theorem cell_mul_mem (A : Mat F n) (j : ℤ) {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.cell A j * f ∈ D.schwartz := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨B, k⟩, rfl⟩ := h
    exact D.cell_mul_cell_mem A B j k
  | zero => rw [mul_zero]; exact D.schwartz.zero_mem
  | add _ _ _ _ p q => rw [mul_add]; exact D.schwartz.add_mem p q
  | smul a _ _ p => rw [mul_smul_comm]; exact D.schwartz.smul_mem a p

theorem mem_of_locallyConstant {f : Mat F n → ℂ} (hl : IsLocallyConstant f)
    (hc : HasCompactSupport f) : f ∈ D.schwartz := by
  classical
  choose k hk using fun X => D.coset_basis (hl.isOpen_fiber (f X))
    (show X ∈ {Y | f Y = f X} from rfl)
  let U := fun X => D.coset X (k X)
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hc U (fun X => D.open_coset X (k X))
    (fun X _ => Set.mem_iUnion.mpr ⟨X, show X - X ∈ D.lattice (k X) by
      rw [sub_self]; exact D.mem_box_zero _⟩)
  suffices ∀ s : Finset (Mat F n), (⋃ X ∈ s, U X).indicator f ∈ D.schwartz by
    simpa only [Set.indicator_eq_self.mpr ((subset_tsupport f).trans ht)] using this t
  intro s
  induction s using Finset.induction_on with
  | empty => simp; exact D.schwartz.zero_mem
  | @insert X s _ ih =>
    let V := ⋃ Y ∈ s, U Y
    have hs : (U X).indicator f = f X • D.cell X (k X) := by
      funext Y
      change (U X).indicator f Y = f X * (U X).indicator 1 Y
      by_cases h : Y ∈ U X
      · simp [h, show f Y = f X from hk X h]
      · simp [h]
    have hi : (U X ∩ V).indicator f = D.cell X (k X) * V.indicator f := by
      funext Y
      change _ = (U X).indicator 1 Y * V.indicator f Y
      by_cases h : Y ∈ U X <;> by_cases g : Y ∈ V <;> simp [h, g, Set.indicator]
    rw [Finset.set_biUnion_insert]
    rw [show (U X ∪ V).indicator f =
        (U X).indicator f + V.indicator f - (U X ∩ V).indicator f from
          eq_sub_of_add_eq (Set.indicator_union_add_inter f _ _), hs, hi]
    exact D.schwartz.sub_mem
      (D.schwartz.add_mem (D.schwartz.smul_mem _ (D.cell_mem _ _)) ih) (D.cell_mul_mem _ _ ih)


omit [IsUltrametricDist F] in
theorem locallyConstant_ψ : IsLocallyConstant D.ψ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
  have ht := D.trivial (b - a) (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hb).le)
  exact calc
    D.ψ b = D.ψ ((b - a) + a) := by rw [sub_add_cancel]
    _ = D.ψ a := by rw [D.add, ht, one_mul]

variable [ProperSpace F]

omit [IsUltrametricDist F] in
theorem tile_support (A : Mat F n) (m : Shape n) : HasCompactSupport (D.tile A m) := by
  have hc : HasCompactSupport (D.tile 0 m) := by
    rw [D.tile_zero]
    exact HasCompactSupport.intro (D.compact_box m) fun _ h => Set.indicator_of_notMem h _
  have eq : D.tile A m = D.tile 0 m ∘ Homeomorph.subRight A := by
    classical
    funext X
    change D.tile A m X = D.tile 0 m (X - A)
    rw [D.tile_eq, D.tile_eq, sub_zero]
  rw [eq]
  exact hc.comp_homeomorph _

theorem tile_lc (A : Mat F n) (m : Shape n) : IsLocallyConstant (D.tile A m) := by
  classical
  let U := {X | X - A ∈ D.box m}
  have ho : IsOpen U := (D.open_box m).preimage (continuous_id.sub continuous_const)
  have hc : IsClosed U := (D.compact_box m).isClosed.preimage (continuous_id.sub continuous_const)
  change IsLocallyConstant (U.indicator (1 : Mat F n → ℂ))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro X
  by_cases h : X ∈ U
  · filter_upwards [ho.mem_nhds h] with Y hy
    simp [h, hy]
  · filter_upwards [hc.isOpen_compl.mem_nhds h] with Y hy
    simp [h, show Y ∉ U from hy]

theorem tile_mem (A : Mat F n) (m : Shape n) : D.tile A m ∈ D.schwartz :=
  D.mem_of_locallyConstant (D.tile_lc A m) (D.tile_support A m)

theorem mem_iff {f : Mat F n → ℂ} :
    f ∈ D.schwartz ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  refine ⟨fun hf => ?_, fun h => D.mem_of_locallyConstant h.1 h.2⟩
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    exact ⟨D.tile_lc A _, D.tile_support A _⟩
  | zero => exact ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
  | add _ _ _ _ p q => exact ⟨p.1.add q.1, p.2.add q.2⟩
  | smul a _ _ p =>
    exact ⟨p.1.comp (fun x => a * x), HasCompactSupport.mul_left (f := fun _ => a) p.2⟩

theorem modulate_mem (A : Mat F n) {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    (fun Y => D.ψ (A * Y).trace * f Y) ∈ D.schwartz := by
  obtain ⟨hl, hc⟩ := D.mem_iff.mp hf
  have hp : IsLocallyConstant fun Y => D.ψ (A * Y).trace :=
    D.locallyConstant_ψ.comp_continuous (continuous_const.mul continuous_id).matrix_trace
  exact D.mem_of_locallyConstant (hp.mul hl) hc.mul_left

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
