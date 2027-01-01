import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Two
open Filter Matrix Axis Equiv Finset
open scoped Topology Classical
variable {l : ℕ} {m : ℝ}

def pol (B : Finset (X l)) (m : ℝ) (q : ℕ) : SpinOp (X l) :=
  if m = 0 then 1 else az B ^ (2*q) * (az B + m • (1 : SpinOp (X l)))^2

def fee (m : ℝ) (q : ℕ) : ℝ :=
  if m = 0 then 1 else m^(2*q+2)/(2*(q:ℝ)+3) + m^2*(m^(2*q)/(2*(q:ℝ)+1))

def picked (m : ℝ) (q : ℕ) : ℝ := m*(2*(q:ℝ)+1)/(2*(q:ℝ)+2)

private def level (B : Finset (X l)) (u : X l → Bool) :=
  meanSpin B (1,u)

private theorem az_diag (B : Finset (X l)) : az B = diagonal (level B) := by
  rw [az,blockZ_diag, ← diagonal_smul]
  congr 1
  funext u
  rw [Pi.smul_apply,smul_eq_mul,level,meanSpin,div_eq_inv_mul]

private theorem pol_diag (B : Finset (X l)) (hm : m ≠ 0) (q : ℕ) :
    pol B m q = diagonal (fun u => (level B u)^(2*q)*(level B u+m)^2) := by
  rw [pol,ite_eq_right hm,az_diag,← diagonal_one,← diagonal_smul,diagonal_add,
    diagonal_pow,diagonal_pow,diagonal_mul_diagonal]
  congr 1
  funext u
  simp

theorem pol_pos (B : Finset (X l)) (m : ℝ) (q : ℕ) : (pol B m q).PosSemidef := by
  by_cases h : m = 0
  · rw [pol,ite_eq_left h]
    exact PosSemidef.one
  rw [pol_diag B h]
  exact PosSemidef.diagonal fun u => mul_nonneg ((even_two_mul q).pow_nonneg _) (sq_nonneg _)

theorem pol_le (B : Finset (X l)) (hm : 0 ≤ m) (hu : m ≤ 1/2) (q : ℕ) :
    (1 - pol B m q).PosSemidef := by
  by_cases h : m = 0
  · rw [pol,ite_eq_left h,sub_self]
    exact PosSemidef.zero
  rw [pol_diag B h,← diagonal_one, diagonal_sub]
  apply PosSemidef.diagonal
  intro u
  have hz : |level B u| ≤ 1/2 := meanSpin_bound B (1,u)
  have hy : |level B u + m| ≤ 1 := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg hm]; linarith)
  change 0 ≤ 1-(level B u)^(2*q)*(level B u + m)^2
  refine sub_nonneg.mpr ?_
  rw [← (even_two_mul q).pow_abs, ← sq_abs]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (abs_nonneg _) (hz.trans (by norm_num)) (n:=2*q)) (sq_nonneg _)).trans
    (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg _) hy)

theorem pol_symm (B : Finset (X l)) (m : ℝ) (q : ℕ) : (pol B m q)ᵀ = pol B m q := by
  by_cases h : m = 0
  · rw [pol,ite_eq_left h,transpose_one]
  rw [pol_diag B h,diagonal_transpose]

theorem pol_comm {B : Finset (X l)} {D : SpinOp (X l)} (h : Commute (blockZ B) D)
    (m : ℝ) (q : ℕ) : Commute (pol B m q) D := by
  have ha : Commute (az B) D := h.smul_left _
  unfold pol
  split
  · exact Commute.one_left _
  exact (ha.pow_left _).mul_left ((ha.add_left ((Commute.one_left _).smul_left _)).pow_left _)

theorem pol_swap {B : Finset (X l)} {i j : X l} (hi : i ∈ B) (hj : j ∈ B)
    (m : ℝ) (q : ℕ) : Commute (pol B m q) (FSM.T (swap i j)) := by
  have he : B.map (swap i j).toEmbedding = B := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [coe_toEmbedding,swap_apply_def]
    split_ifs <;> assumption
  have hh := blockZ_covariant (swap i j) B
  rw [he] at hh
  exact pol_comm (Commute.symm hh) m q

theorem fee_pos (hm : 0 ≤ m) (q : ℕ) : 0 < fee m q := by
  unfold fee
  split
  · norm_num
  · rename_i h
    have : 0 < m := lt_of_le_of_ne hm (Ne.symm h)
    positivity

theorem picked_limit (m : ℝ) : Tendsto (picked m) atTop (𝓝 m) := by
  have h : Tendsto (fun q : ℕ => m / (2*(q:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.const_mul_atTop
        (by norm_num : (0:ℝ) < 2)))
  have hh := h.const_sub m
  rw [sub_zero] at hh
  refine hh.congr fun q => ?_
  unfold picked
  field_simp
  ring

end FTOD.Two
