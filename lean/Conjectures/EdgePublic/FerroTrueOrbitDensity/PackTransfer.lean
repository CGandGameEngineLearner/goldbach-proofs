import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackEnergy
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackProduct
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SparseTilt

noncomputable section
namespace FTOD.Pack
open Matrix NormedSpace Finset
open scoped Classical Matrix.Norms.L2Operator RealInnerProductSpace

variable {J n : Type} [Fintype n] [DecidableEq n]

abbrev Vec (n : Type) := EuclideanSpace ℝ n

abbrev op : Mat n ≃⋆ₐ[ℝ] (Vec n →L[ℝ] Vec n) :=
  Matrix.toEuclideanCLM

theorem op_col (A X : Mat n) (i : n) :
    op A ((EuclideanSpace.equiv n ℝ).symm (X.col i)) =
      (EuclideanSpace.equiv n ℝ).symm ((A*X).col i) := by
  rfl

theorem op_exp (A : Mat n) (x : Vec n) (r : ℝ) (he : op A x = r • x) :
    op (exp A) x = Real.exp r • x := by
  let ψ : Mat n →ₗ[ℝ] Vec n :=
    (LinearMap.applyₗ x).comp (Matrix.toEuclideanLin (𝕜:=ℝ) (m:=n)).toLinearMap
  have hp (k : ℕ) : ψ (A^k) = (r^k) • x := by
    change Matrix.toEuclideanLin (A^k) x = _
    rw [← coe_toEuclideanCLM_eq_toEuclideanLin]
    change op (A^k) x = _
    induction k with
    | zero => rw [pow_zero,pow_zero,map_one,one_smul]; rfl
    | succ k ih =>
      rw [pow_succ',pow_succ,map_mul,mul_apply_eq_comp,ih,map_smul,he,smul_smul]
  have ht := (exp_series_hasSum_exp' (𝕂:=ℝ) A).map ψ ψ.continuous_of_finiteDimensional
  have hr := (exp_series_hasSum_exp' (𝕂:=ℝ) r).smul_const x
  simp only [Function.comp_def,map_smul,hp,smul_smul] at ht
  simp only [smul_eq_mul,← Real.exp_eq_exp_ℝ] at hr
  exact ht.unique hr

theorem op_norm_eigen {x : Vec n} (hx : x ≠ 0) {A : Mat n} {r : ℝ}
    (he : op A x = r • x) : |r| ≤ ‖A‖ := by
  have hh := (op A).le_opNorm x
  rw [he,norm_smul,Real.norm_eq_abs,Matrix.l2_opNorm_toEuclideanCLM] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx)

theorem op_exp_sum {Q : J → Mat n} {χ : J → ℝ} {x : Vec n}
    (he : ∀ i, op (Q i) x = χ i • x) (S : Finset J) (p : ℝ) :
    op (exp (p • ∑ i ∈ S, Q i)) x = Real.exp (p * ∑ i ∈ S, χ i) • x := by
  apply op_exp
  rw [map_smul,map_sum,smul_apply,sum_apply,
    ← smul_smul,Finset.sum_smul]
  simp_rw [he]

omit [DecidableEq n] in
theorem square_orthogonal {I : Type} (T : Finset I) (v : I → Vec n) (a : I → ℝ)
    (h : ∀ i j, i ≠ j → ⟪v i,v j⟫ = 0) :
    ‖∑ i ∈ T, a i • v i‖^2 = ∑ i ∈ T, ‖v i‖^2 * (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum,sum_eq_single_of_mem i hi,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  · ring
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,h i j hj.symm]
    ring

theorem decompose_vec (Q : J → Mat n) (hs : ∀ i, (Q i)ᵀ = Q i)
    (hc : ∀ i j, Commute (Q i) (Q j)) {u : ℝ} (hu : ∀ i, ‖Q i‖ ≤ u) (z : Vec n) :
    ∃ (T : Finset (J → ℝ)) (w : (J → ℝ) → ℝ), (∀ χ, 0 ≤ w χ) ∧
      (∀ χ ∈ T, ∀ j, |χ j| ≤ u) ∧
      ∀ (S : Finset J) (p : ℝ),
      ‖op (exp (p • ∑ i ∈ S, Q i)) z‖^2 =
        ∑ χ ∈ T, w χ * Real.exp (p * ∑ i ∈ S, 2*χ i) := by
  let A : J → Module.End ℝ (Vec n) := fun i => (op (Q i)).toLinearMap
  have ha (i : J) : (A i).IsSymmetric := by
    dsimp only [A,op]
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    exact (conjTranspose_eq_transpose_of_trivial _).trans (hs i)
  have ht := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ha (by
    intro i j _
    have he := congrArg (fun P : Mat n => op P) (hc i j).eq
    simp only [map_mul] at he
    exact congrArg ContinuousLinearMap.toLinearMap he)
  have hz : z ∈ ⨆ χ : J → ℝ, ⨅ i, (A i).eigenspace (χ i) := by rw [ht]; trivial
  obtain ⟨f,hf,hz'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hz
  have he (χ : J → ℝ) (i : J) : op (Q i) (f χ) = χ i • f χ :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hf χ) i)
  have ho (χ ψ : J → ℝ) (hne : χ ≠ ψ) : ⟪f χ,f ψ⟫ = 0 :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ha hne ⟨_,hf χ⟩ ⟨_,hf ψ⟩
  refine ⟨f.support,fun χ => ‖f χ‖^2,fun _ => sq_nonneg _,?_,?_⟩
  · exact fun χ hχ i => (op_norm_eigen (Finsupp.mem_support_iff.mp hχ) (he χ i)).trans (hu i)
  · intro S p
    rw [← hz',Finsupp.sum,map_sum]
    simp_rw [fun χ => op_exp_sum (he χ) S p]
    rw [square_orthogonal f.support f _ ho]
    refine sum_congr rfl fun χ _ => ?_
    rw [← Real.exp_nat_mul,← Finset.mul_sum]
    push_cast
    ring_nf

theorem energy_spectrum (Q : J → Mat n) (hs : ∀ i, (Q i)ᵀ = Q i)
    (hc : ∀ i j, Commute (Q i) (Q j)) {u : ℝ} (hu : ∀ i, ‖Q i‖ ≤ u) (X : Mat n) :
    ∃ (L : Type) (_ : Fintype L) (w : L → ℝ) (v : L → J → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i j, |v i j| ≤ 2*u) ∧ ∀ (S : Finset J) (p : ℝ),
      energy (exp (p • ∑ i ∈ S, Q i) * X) =
        ∑ i, w i * Real.exp (p * ∑ j ∈ S, v i j) := by
  choose T w hw hv he using fun j => decompose_vec Q hs hc hu
    ((EuclideanSpace.equiv n ℝ).symm (X.col j))
  let L := Σ j, ↥(T j)
  refine ⟨L,inferInstance,fun i => w i.1 i.2,fun i j => 2*i.2.val j,
    fun i => hw i.1 _,?_,?_⟩
  · intro i j
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (hv i.1 _ i.2.property j) (by norm_num)
  · intro S p
    rw [energy_cols,Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [← op_col,he]
    exact (sum_coe_sort _ (fun χ => w j χ * Real.exp (p * ∑ i ∈ S, 2*χ i))).symm

theorem pair_spectrum (Q : J → Mat n) (hs : ∀ i, (Q i)ᵀ = Q i)
    (hc : ∀ i j, Commute (Q i) (Q j)) {u : ℝ} (hu : ∀ i, ‖Q i‖ ≤ u) (X Y : Mat n) :
    ∃ (L : Type) (_ : Fintype L) (w : L → ℝ) (v : L → J → ℝ), (∀ i, 0 ≤ w i) ∧
      (∀ i j, |v i j| ≤ 4*u) ∧ ∀ (S : Finset J) (p : ℝ),
      pair (exp (p • ∑ i ∈ S, Q i)) X Y =
        ∑ i, w i * Real.exp (p * ∑ j ∈ S, v i j) := by
  obtain ⟨I,instI,c,v,hc',hv,hX⟩ := energy_spectrum Q hs hc hu X
  obtain ⟨L,instL,d,a,hd,ha,hY⟩ := energy_spectrum Q hs hc hu Y
  refine ⟨I × L,inferInstance,fun i => c i.1*d i.2,fun i j => v i.1 j+a i.2 j,
    fun i => mul_nonneg (hc' _) (hd _),?_,?_⟩
  · intro i j
    exact (abs_add_le _ _).trans ((add_le_add (hv i.1 j) (ha i.2 j)).trans_eq (by ring))
  · intro S p
    rw [pair,hX,hY,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [sum_add_distrib,mul_add,Real.exp_add]
    ring

end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset NormedSpace
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {J Ω n : Type} [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype n] [DecidableEq n]

/-- The full control and the truncated one use the very same choices.
The two left multipliers compare their terminal values in both directions. -/
structure Network (J Ω n : Type) [Fintype Ω] where
  graph : Conflicts J
  draw : Draw Ω
  Q : J → Mat n
  D : J → Ω → Mat n
  actual : Finset J → (J → Ω) → Mat n
  ρ : ℝ
  u : ℝ
  v : ℝ

namespace Network
variable (b : Network J Ω n)

def cost : ℝ := rate b.ρ b.u + 4*b.v

structure Valid : Prop where
  ρ_nn : 0 ≤ b.ρ
  u_nn : 0 ≤ b.u
  v_nn : 0 ≤ b.v
  small : b.u ≤ 1/12
  tol : b.cost + 4*b.u ≤ 1
  budget : ∀ i, Budget b.draw (b.D i) (b.Q i) b.ρ b.u
  sym : ∀ i, (b.Q i)ᵀ = b.Q i
  commute : ∀ i j, Commute (b.Q i) (b.Q j)
  separate : ∀ i j, i ≠ j → j ∉ b.graph.nbr i → ∀ a, Commute (b.Q i) (b.D j a)
  compare : ∀ A, b.graph.Independent A → ∀ σ,
    ∃ M N : Mat n, b.actual A σ = M * factors b.D A.toList σ ∧
      factors b.D A.toList σ = N * b.actual A σ ∧
      ‖M‖ ≤ Real.exp (A.card * b.v) ∧ ‖N‖ ≤ Real.exp (A.card * b.v)

def joint (S : Finset J) (p : ℝ) (X Y : Mat n) :=
  b.graph.activation S p (fun A => b.draw.mean (fun σ => pair (b.actual A σ) X Y))

def target (S : Finset J) (p : ℝ) := exp (p • ∑ i ∈ S, b.Q i)

def loss (S : Finset J) (d : ℕ) (p : ℝ) := Conflicts.err S.card d p b.cost (4*b.u)

omit [Fintype J] [DecidableEq J] in
theorem cost_nn (h : b.Valid) : 0 ≤ b.cost := by
  have hr := h.ρ_nn
  have hv := h.v_nn
  unfold cost rate
  positivity

private theorem move_pair (M U X Y : Mat n) {a : ℝ} (hm : ‖M‖ ≤ Real.exp a) :
    pair (M*U) X Y ≤ Real.exp (4*a)*pair U X Y := by
  rw [pair,Matrix.mul_assoc,Matrix.mul_assoc]
  refine (mul_le_mul (energy_le _ M) (energy_le _ M) (energy_nn _)
    (mul_nonneg (sq_nonneg _) (energy_nn _))).trans ?_
  rw [show 4*a=(4:ℕ)*a by norm_num,Real.exp_nat_mul,pair]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg M) hm 4)
    (mul_nonneg (energy_nn _) (energy_nn _)))
  exact le_of_eq (by ring)

theorem conditional (h : b.Valid) {A : Finset J} (ha : b.graph.Independent A) (X Y : Mat n) :
    let Z := b.draw.mean (fun σ => pair (b.actual A σ) X Y)
    let P := pair (exp (∑ i ∈ A, b.Q i)) X Y
    Real.exp (A.card * (-b.cost)) * P ≤ Z ∧ Z ≤ Real.exp (A.card * b.cost) * P := by
  have ht : rate b.ρ b.u ≤ 1 := by
    have hn := h.tol
    unfold cost at hn
    linarith [h.u_nn,h.v_nn]
  have hh := independent_product b.draw b.D b.Q h.budget h.small ht h.commute A.toList
    A.nodup_toList (fun i hi j hj hij => h.separate i j hij
      (b.graph.independent_iff.mp ha i (mem_toList.mp hi) j (mem_toList.mp hj))) X Y
  simp only [toList_toFinset,length_toList] at hh
  have h1 : b.draw.mean (fun σ => pair (b.actual A σ) X Y) ≤
      Real.exp (4*(A.card*b.v))*moment b.draw b.D A.toList X Y := by
    rw [moment,← Draw.mean_mul]
    refine b.draw.mean_mono fun σ => ?_
    obtain ⟨M,_,he,_,hm,_⟩ := h.compare A ha σ
    rw [he]
    exact move_pair M _ _ _ hm
  have h2 : moment b.draw b.D A.toList X Y ≤
      Real.exp (4*(A.card*b.v))*b.draw.mean (fun σ => pair (b.actual A σ) X Y) := by
    rw [moment,← Draw.mean_mul]
    refine b.draw.mean_mono fun σ => ?_
    obtain ⟨_,N,_,he,_,hn⟩ := h.compare A ha σ
    rw [he]
    exact move_pair N _ _ _ hn
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ (Real.exp_pos (4*(A.card*b.v)))
    refine le_trans ?_ (hh.1.trans h2)
    rw [← mul_assoc,← Real.exp_add,show 4*(A.card*b.v)+A.card*(-b.cost) =
      (A.card:ℝ)*(-rate b.ρ b.u) by unfold cost; ring]
  · refine h1.trans ((mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc,← Real.exp_add,show 4*(A.card*b.v)+A.card*rate b.ρ b.u =
      (A.card:ℝ)*b.cost by unfold cost; ring]

theorem joint_bound (h : b.Valid) (S : Finset J) {d : ℕ} (hd : b.graph.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hdp : 12*(d:ℝ)*p ≤ 1) (X Y : Mat n) :
    Real.exp (-b.loss S d p)*pair (b.target S p) X Y ≤ b.joint S p X Y ∧
    b.joint S p X Y ≤ Real.exp (b.loss S d p)*pair (b.target S p) X Y := by
  obtain ⟨L,inst,w,v,hw,hv,he⟩ := pair_spectrum b.Q h.sym h.commute
    (fun i => (h.budget i).small) X Y
  have hs (A : Finset J) (a : ℝ) :
      Conflicts.shifted w v a A = Real.exp (A.card*a)*pair (exp (∑ i ∈ A, b.Q i)) X Y := by
    have ht := he A 1
    simp only [one_smul,one_mul] at ht
    rw [ht,Conflicts.shifted,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Real.exp_add]
    ring
  rw [target,he]
  refine b.graph.transfer hd hp hp' hdp (b.cost_nn h)
    (mul_nonneg (by norm_num) h.u_nn) h.tol v hv w hw _ ?_
  intro A _ ha
  rw [hs,hs]
  exact b.conditional h ha X Y

theorem log_joint (h : b.Valid) (S : Finset J) {d : ℕ} (hd : b.graph.Degree d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hdp : 12*(d:ℝ)*p ≤ 1) (X Y : Mat n)
    (hX : 0 < energy (b.target S p * X)) (hY : 0 < energy (b.target S p * Y)) :
    |Real.log (b.joint S p X Y) -
      (Real.log (energy (b.target S p * X)) + Real.log (energy (b.target S p * Y)))| ≤
      b.loss S d p := by
  obtain ⟨hl,hu⟩ := b.joint_bound h S hd hp hp' hdp X Y
  have hn : 0 < pair (b.target S p) X Y := mul_pos hX hY
  have hp0 := mul_pos (Real.exp_pos (-b.loss S d p)) hn
  have h1 := Real.log_le_log hp0 hl
  have h2 := Real.log_le_log (hp0.trans_le hl) hu
  rw [Real.log_mul (Real.exp_pos _).ne' hn.ne',Real.log_exp,pair,
    Real.log_mul hX.ne' hY.ne'] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end Network
end FTOD.Pack

end
