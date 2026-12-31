-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal Topology
open Function Set Filter IsUltrametricDist

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {x y z : P} {r s : ℝ≥0} {R : ℕ}

@[simp] theorem mem_disc_self : z ∈ disc z r := by simp [disc]
theorem disc_mono (h : r ≤ s) : disc z r ⊆ disc z s := fun _ m i => (m i).trans h
theorem IsWall.nnnorm_sub_le {σ : Type} [Fintype σ] {a : (σ → Cl) → Cl} (h : IsWall a) {x y : σ → Cl} (l : ∀ i, ‖x i - y i‖₊ ≤ r) :
    ‖a x - a y‖₊ ≤ r := by
  obtain ⟨c, n, e⟩ := h
  simp only [e, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
  exact nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le
    (mul_le_of_le_one_of_le (show ‖c.2 i‖ ≤ 1 from (norm_le_pi_norm _ i).trans (n ▸ norm_snd_le c)) (l i))

theorem one_le_wall_mul_height {a} (k : a ∈ walls (P := P)) (z : P) : 1 ≤ ‖a (coord z)‖₊ * height z := by
  rw [← inv_le_iff_one_le_mul₀' (nnnorm_pos.2 (wall_ne_zero k z)), ← nnnorm_inv]
  exact le_height (g := fun z => (a (coord z))⁻¹) (.inr ⟨a, k, rfl⟩) z

theorem nnnorm_wall_eq' {x : Var P → Cl} (h : r * height z < 1) (m : ∀ i, ‖x i - coord z i‖₊ ≤ r) {a} (k : a ∈ walls (P := P)) :
    ‖a x‖₊ = ‖a (coord z)‖₊ :=
  nnnorm_eq_of_sub_lt (((Leaf.isWall a k).nnnorm_sub_le m).trans_lt (lt_of_mul_lt_mul_right' (h.trans_le (one_le_wall_mul_height k z))))

theorem exists_mem_disc (h : r * height z < 1) {x : Var P → Cl} (m : ∀ i, ‖x i‖₊ ≤ r) : ∃ y ∈ disc z r, ∀ i, coord y i - coord z i = x i := by
  obtain ⟨y, e⟩ := (exists_coord (coord z + x)).2 fun a k => by
    rw [← nnnorm_ne_zero_iff, nnnorm_wall_eq' h (by simpa) k]; simpa using wall_ne_zero k z
  exact ⟨y, by simpa [disc, e]⟩

theorem exists_coord_eq {x : Var P → Cl} (h : ∀ i, ‖x i - coord z i‖₊ * height z < 1) : ∃ y : P, coord y = x := by
  simp only [← lt_div_iff₀ (height_pos z)] at h
  obtain ⟨y, -, e⟩ := exists_mem_disc ((lt_div_iff₀ (height_pos z)).1 ((pi_nnnorm_lt_iff (by simp)).2 h)) (nnnorm_le_pi_nnnorm (x - coord z))
  exact ⟨y, funext (by simpa using e)⟩

theorem exists_radius (z : P) : ∃ r > 0, r * height z < 1 := by simpa only [mul_comm] using exists_pos_mul_lt one_pos (height z)

theorem poly_ext (z : P) (h : 0 < r) {p q : MvPolynomial (Var P) Cl} (e : ∀ y ∈ disc z r, p.eval (coord y) = q.eval (coord y)) : p = q := by
  obtain ⟨s, k, l⟩ := exists_radius z
  refine MvPolynomial.funext_set (fun i => Metric.closedBall (coord z i) ↑(r ⊓ s))
    (fun i => infinite_of_mem_nhds _ (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 (lt_min h k)))) fun x m => ?_
  have m (i) : ‖x i - coord z i‖₊ ≤ r ⊓ s := mem_closedBall_iff_norm.1 (m i trivial)
  obtain ⟨y, rfl⟩ := exists_coord_eq fun i => (mul_le_mul_left ((m i).trans inf_le_right) _).trans_lt l
  exact e y fun i => (m i).trans inf_le_left

end SteinbergRankThree.Half
