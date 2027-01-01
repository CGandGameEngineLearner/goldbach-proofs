import Conjectures.EdgePublic.FerroDisjointBlockDeficit.UpperScalar

/- Adapt the joint eigenspace argument of FTOD.Pack.decompose_vec to the
powerset polynomial. Keep the eigenvectors until both norms are computed. -/
noncomputable section
namespace FTOD.EndWindow.Upper
open Matrix Finset NormedSpace Pack Patch Axis
open scoped Classical Matrix.Norms.L2Operator RealInnerProductSpace

variable {l : ℕ}

abbrev Space (l : ℕ) := Vec (X l → Bool)

def cell (B G : Finset (X l)) (i : G) := casimir (slide B i.val)

def packetSum (B G : Finset (X l)) (q : ℕ) (s : ℝ) (A : Finset ↥G) : M l :=
  ∑ I : Finset ↥G, if A ⊆ I then packet B G q s I else 0

def ideal (B G : Finset (X l)) (q : ℕ) (s m : ℝ) :=
  exp ((-tilt q s m) • ∑ i : G, cell B G i)

variable {B G : Finset (X l)}

theorem cell_comm (hG : Tiling B G) (i j : G) :
    Commute (cell B G i) (cell B G j) := by
  by_cases he : i = j
  · subst j
    exact Commute.refl _
  have hd : Disjoint (slide B i) (slide B j) :=
    hG.separate i.property j.property (fun h => he (Subtype.ext h))
  exact ((commute_disjoint hd).smul_left _).smul_right _

theorem cell_norm (B G : Finset (X l)) (i : G) : ‖cell B G i‖ ≤ 1 := by
  rw [cell,casimir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (spinK_norm _) (by positivity)).trans inv_mul_le_one

theorem cell_range {x : Space l} (hx : x ≠ 0) {r : ℝ} (i : G)
    (he : op (cell B G i) x = r • x) : 0 ≤ r ∧ r ≤ 1 := by
  have hh := (casimir_pos (slide B i)).dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial,← inner_toEuclideanCLM] at hh
  change 0 ≤ ⟪x,op (cell B G i) x⟫ at hh
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  exact ⟨nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hx) 2),
    (le_abs_self _).trans ((op_norm_eigen hx he).trans (cell_norm _ _ _))⟩

variable {x : Space l} {χ : ↥G → ℝ}

theorem packet_action (he : ∀ i, op (cell B G i) x = χ i • x)
    (s : ℝ) (q : ℕ) (I : Finset ↥G) :
    op (packet B G q s I) x = (∏ i ∈ I, (-s)*(χ i)^q) • x := by
  have hp (i : G) (k : ℕ) : op (cell B G i ^ k) x = (χ i)^k • x := by
    induction k with
    | zero => rw [pow_zero,pow_zero,map_one,one_smul]; rfl
    | succ k ih =>
      rw [pow_succ',pow_succ,map_mul,mul_apply_eq_comp,ih,map_smul,he,smul_smul]
  have hf (L : List ↥G) :
      op (L.map (fun i => (-s) • (cell B G i ^ q))).prod x =
      (L.map (fun i => (-s)*(χ i)^q)).prod • x := by
    induction L with
    | nil => rw [List.map_nil,List.map_nil,List.prod_nil,List.prod_nil,map_one,one_smul]; rfl
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,
        mul_apply_eq_comp,ih,map_smul,map_smul,smul_apply,hp,smul_smul,smul_smul]
      congr 1
      ring
  have ht := hf I.toList
  rw [← List.prod_toFinset _ I.nodup_toList,toList_toFinset] at ht
  exact ht

theorem sum_action (he : ∀ i, op (cell B G i) x = χ i • x)
    (s : ℝ) (q : ℕ) (A : Finset ↥G) :
    op (packetSum B G q s A) x = coeff A χ q s • x := by
  rw [packetSum,map_sum,sum_apply,coeff,Finset.sum_smul]
  refine sum_congr rfl fun I _ => ?_
  split
  · exact packet_action he s q I
  · rw [map_zero,zero_apply,zero_smul]

theorem vector_bound (hG : Tiling B G) (z : Space l)
    {s : ℝ} {q : ℕ} (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (hq : 1 ≤ q) (m : ℝ) (A : Finset ↥G) :
    ‖op (packetSum B G q s A) z‖^2 ≤
      ((2*s)^A.card * Real.exp (G.card * liftCost q s m))^2 * ‖op (ideal B G q s m) z‖^2 := by
  let U : ↥G → Module.End ℝ (Space l) := fun i => (op (cell B G i)).toLinearMap
  have ha (i : G) : (U i).IsSymmetric := by
    dsimp only [U,op]
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    exact (conjTranspose_eq_transpose_of_trivial _).trans (casimir_transpose _)
  have ht := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ha (by
    intro i j _
    have he := congrArg (fun P : M l => op P) (cell_comm hG i j).eq
    simp only [map_mul] at he
    exact congrArg ContinuousLinearMap.toLinearMap he)
  have hz : z ∈ ⨆ χ : ↥G → ℝ, ⨅ i, (U i).eigenspace (χ i) := by rw [ht]; trivial
  obtain ⟨f,hf,hz'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hz
  have he (χ : ↥G → ℝ) (i : G) : op (cell B G i) (f χ) = χ i • f χ :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hf χ) i)
  have ho (χ ψ : ↥G → ℝ) (hne : χ ≠ ψ) : ⟪f χ,f ψ⟫ = 0 :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ha hne ⟨_,hf χ⟩ ⟨_,hf ψ⟩
  rw [← hz',Finsupp.sum,map_sum,map_sum,ideal]
  simp_rw [fun χ => sum_action (he χ) s q A,
    fun χ => op_exp_sum (he χ) univ (-tilt q s m)]
  rw [square_orthogonal f.support f _ ho,square_orthogonal f.support f _ ho,Finset.mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  have hc := coeff_bound hq hs hs' m A χ (fun i =>
    cell_range (Finsupp.mem_support_iff.mp hχ) i (he χ i))
  rw [Fintype.card_coe] at hc
  have hh := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)

end FTOD.EndWindow.Upper
