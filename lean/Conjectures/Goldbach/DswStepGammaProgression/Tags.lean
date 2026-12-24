import Conjectures.Goldbach.DswStepGammaProgression.Arrive

/- Jets -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

def raw : ℕ → Option B × ℕ → ℂ_[p]
  | n,(none,i) => if n=i then 1 else 0
  | 0,(some _,_) => 0
  | n+1,(some b,i) => (-1:ℂ_[p])^(i+1) * ((n+i).choose i:ℂ_[p]) * (W.z b)⁻¹^(n+1)

lemma raw_le (n : ℕ) (k : Option B × ℕ) : ‖W.raw n k‖ ≤ 1 := by
  rcases k with ⟨_|b,i⟩
  · rw [raw]; split <;> simp
  cases n with
  | zero => rw [raw,norm_zero];norm_num
  | succ n =>
    rw [raw,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow,
      norm_inv,W.unit,inv_one,one_pow,mul_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _

lemma raw_bound (n : ℕ) (k) : ‖W.raw n k‖ ≤ 1 * (W.w k).1 :=
  (W.raw_le _ _).trans (by rw [one_mul];exact one_le_pow₀ W.large.le)

def coeff (n : ℕ) : Dual p W.w := Joint.lift zero_le_one (W.raw_bound n)

lemma coeff_point (n : ℕ) (b : Option B) (i : ℕ) :
    W.coeff n (W.point b i) = W.raw n (b,i) :=
  lift_atom _ _ _

lemma coeff_small (n : ℕ) (x : W.Space) : ‖W.coeff n x‖ ≤ ‖x‖ := by
  change ‖∑' k, x k * W.raw n k‖ ≤ _
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((W.raw_le _ _).trans
    (one_le_pow₀ W.large.le (n:=k.2))) (norm_nonneg _)).trans (x.term_le_norm _)

lemma scale_raw (n i : ℕ) (b : B) :
    W.z b * (W.raw (n+1) (some b,i+1)+W.raw (n+1) (some b,i)) =
      W.raw n (some b,i+1) := by
  have hu := norm_ne_zero_iff.mp (show ‖W.z b‖ ≠ 0 by rw [W.unit];norm_num)
  cases n with
  | zero =>
    simp only [raw,zero_add,Nat.choose_self,Nat.cast_one,pow_succ]
    ring
  | succ n =>
    rw [raw,raw,raw,Nat.succ_add n i,show n+1+(i+1) = n+i+1+1 by omega,
      Nat.choose_succ_succ' (n+i+1) i,Nat.cast_add,show n+(i+1) = n+i+1 by omega]
    rw [pow_succ _ (i+1),pow_succ _ (n+1)]
    field_simp
    ring

lemma origin_shift : (W.coeff 0).comp W.shift = 0 := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff 0 (W.shift (W.point a i)) = 0
  rw [shift_point]
  cases a <;> cases i <;> simp [step,coeff_point,raw]

lemma raised (n : ℕ) : (W.coeff (n+1)).comp W.shift = W.coeff n := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff (n+1) (W.shift (W.point a i)) = W.coeff n (W.point a i)
  rw [shift_point,coeff_point]
  rcases a with _|b
  · simp [step,coeff_point,raw]
  cases i with
  | zero =>
    have hu := norm_ne_zero_iff.mp (show ‖W.z b‖ ≠ 0 by rw [W.unit];norm_num)
    cases n with
    | zero => simp [step,coeff_point,raw,hu]
    | succ n =>
      simp only [step,map_add,map_smul,smul_eq_mul,coeff_point,raw,Nat.choose_zero_right,
        Nat.cast_one,pow_one,zero_add,show ¬n+1+1=1 by omega,ite_false,add_zero]
      rw [pow_succ]
      field_simp
  | succ i =>
    rw [step,map_smul,map_add,coeff_point,coeff_point,smul_eq_mul,scale_raw]

lemma raw_deriv (n i : ℕ) (b : B) :
    -((i:ℂ_[p])*W.raw n (some b,i)+((i+1:ℕ):ℂ_[p])*W.raw n (some b,i+1)) =
      n * W.raw n (some b,i) := by
  cases n with
  | zero => simp [raw]
  | succ n =>
    have he : ((n+i+1).choose (i+1):ℂ_[p]) * ((i:ℂ_[p])+1) =
        ((n+i).choose i:ℂ_[p])*((n:ℂ_[p])+i+1) := by
      rw [mul_comm _ ((n:ℂ_[p])+i+1)]
      exact_mod_cast (Nat.add_one_mul_choose_eq (n+i) i).symm
    rw [raw,raw,Nat.add_assoc n i 1 |>.symm,pow_succ _ (i+1)]
    push_cast
    linear_combination ((-1:ℂ_[p])^(i+1) * (W.z b)⁻¹^(n+1)) * he

lemma deriv (n : ℕ) : (W.coeff n).comp W.H = (n:ℂ_[p]) • W.coeff n := by
  apply by_atoms
  rintro ⟨a,i⟩
  change W.coeff n (W.H (W.point a i)) = n * W.coeff n (W.point a i)
  rw [H_point,coeff_point]
  cases a with
  | none =>
    rw [tangent,map_smul,smul_eq_mul,coeff_point,raw]
    split
    · next h => rw [h]
    simp
  | some b =>
    rw [tangent,map_neg,map_add,map_smul,map_smul,coeff_point,coeff_point,smul_eq_mul,smul_eq_mul,
      raw_deriv]

section
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

lemma column_le (n : ℕ) (w : I → PosReal) (k : (Option B × ℕ) × I) :
    ‖W.raw n k.1 • atom p w k.2‖ ≤ 1 * (cross W.w w k).1 := by
  rw [norm_smul,atom,WeightedC0.norm_single,norm_one,one_mul,one_mul,cross,PosReal.mul_val]
  have h := W.raw_bound n k.1
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_right h (w _).2.le

def read (w : I → PosReal) (n : ℕ) : Arrow p (cross W.w w) w :=
  WeightedC0.mkCLM _ _ zero_le_one (W.column_le n w)

lemma read_small (n : ℕ) (x : Sp p (cross W.w w)) : ‖W.read w n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using
    (W.read w n).le_of_opNorm_le (WeightedC0.norm_mkCLM_le _ _ _ _) x

lemma read_atom (n : ℕ) (a : Option B × ℕ) (i : I) :
    W.read w n (atom p (cross W.w w) (a,i)) = W.raw n a • atom p w i := by
  rw [read,atom,WeightedC0.mkCLM_single,one_smul]

lemma read_point (n : ℕ) (a : Option B × ℕ) (x : Sp p w) :
    W.read w n (pair (atom p W.w a) x) = W.raw n a • x := by
  have h : (W.read w n).comp (right (atom p W.w a)) = W.raw n a • (1:Joint.Endo p w) := by
    apply by_atoms
    intro i
    rw [ContinuousLinearMap.comp_apply,right_apply,pair_atom,read_atom,smul_apply,one_apply_eq_self]
  exact DFunLike.congr_fun h x

def singleMap (x : Sp p w) : ℂ_[p] →L[ℂ_[p]] Sp p w :=
  (1:ℂ_[p] →L[ℂ_[p]] ℂ_[p]).smulRight x

lemma read_pair (n : ℕ) (f : W.Space) (x : Sp p w) :
    W.read w n (pair f x) = W.coeff n f • x := by
  have h : (W.read w n).comp (left x) = (singleMap x).comp (W.coeff n) := by
    apply by_atoms
    rintro ⟨a,i⟩
    rw [ContinuousLinearMap.comp_apply,left_apply,read_point,ContinuousLinearMap.comp_apply]
    change _ = W.coeff n (W.point a i) • x
    rw [coeff_point]
  exact DFunLike.congr_fun h f

lemma same (n : ℕ) (T : Arrow p w v) :
    (W.read v n).comp (kron (1:W.Endo) T) = T.comp (W.read w n) := by
  apply by_pairs
  intro f x
  rw [ContinuousLinearMap.comp_apply,act,one_apply_eq_self,read_pair,
    ContinuousLinearMap.comp_apply,read_pair,map_smul]

lemma start (T : Arrow p w v) :
    (W.read v 0).comp (kron W.shift T) = 0 := by
  apply by_pairs
  intro f x
  have he : W.coeff 0 (W.shift f) = 0 := DFunLike.congr_fun W.origin_shift f
  rw [ContinuousLinearMap.comp_apply,act,read_pair,he,zero_smul,zero_apply]

lemma next (n : ℕ) (T : Arrow p w v) :
    (W.read v (n+1)).comp (kron W.shift T) = T.comp (W.read w n) := by
  apply by_pairs
  intro f x
  have he : W.coeff (n+1) (W.shift f) = W.coeff n f := DFunLike.congr_fun (W.raised n) f
  rw [ContinuousLinearMap.comp_apply,act,read_pair,he,
    ContinuousLinearMap.comp_apply,read_pair,map_smul]

lemma weight_step (n : ℕ) (D : Joint.Endo p w) :
    (W.read w n).comp (joint W.H D) = ((n:ℂ_[p]) • (1:Joint.Endo p w)+D).comp (W.read w n) := by
  apply by_pairs
  intro f x
  have he : W.coeff n (W.H f) = (n:ℂ_[p]) * W.coeff n f := DFunLike.congr_fun (W.deriv n) f
  rw [ContinuousLinearMap.comp_apply,joint_apply,map_add,read_pair,he,read_pair,
    ContinuousLinearMap.comp_apply,read_pair,add_apply,smul_apply,one_apply_eq_self,
    map_smul,smul_smul]
end
end Window
end GammaProg.Poles
end
end

/- Resolve -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

def Separated := ∀ b d, b ≠ d → ‖W.z b - W.z d‖ = 1

def undo (d : B) : Option B → ℕ → W.Space
  | none,0 => (W.z d)⁻¹ • (W.point (some d) 0 - W.point none 0)
  | none,i+1 => W.point none i + W.z d • undo d none i
  | some b,0 =>
      if b = d then (W.z d)⁻¹ • W.point (some d) 1
      else (W.z b-W.z d)⁻¹ • (W.point (some b) 0 - W.point (some d) 0)
  | some b,i+1 =>
      if b = d then (W.z d)⁻¹ • W.point (some d) (i+2)
      else (W.z b-W.z d)⁻¹ • (W.point (some b) (i+1) - W.z b • undo d (some b) i)

lemma undo_same (d : B) (i : ℕ) :
    W.undo d (some d) i = (W.z d)⁻¹ • W.point (some d) (i+1) := by
  cases i <;> simp [undo]

lemma separated_unit (h : W.Separated) {b d : B} (he : b ≠ d) : W.z b - W.z d ≠ 0 :=
  norm_ne_zero_iff.mp ((h b d he).trans_ne one_ne_zero)

lemma tag_ne (b : B) : W.z b ≠ 0 := norm_ne_zero_iff.mp ((W.unit b).trans_ne one_ne_zero)

lemma close (h : W.Separated) (d : B) (k : Option B × ℕ) :
    ‖W.undo d k.1 k.2‖ ≤ W.r * (W.w k).1 := by
  rcases k with ⟨a,i⟩
  change ‖W.undo d a i‖ ≤ W.r * W.r^i
  rw [← pow_succ']
  cases a with
  | none =>
    induction i with
    | zero =>
      rw [undo,norm_smul,norm_inv,W.unit,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,point_norm,pow_zero,max_self,pow_one]
      exact W.large.le
    | succ i ih =>
      rw [undo]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [point_norm,norm_smul,W.unit,one_mul]
      exact max_le (pow_le_pow_right₀ W.large.le (by omega))
        (ih.trans (pow_le_pow_right₀ W.large.le (by omega)))
  | some b =>
    by_cases he : b=d
    · rw [he,undo_same,norm_smul,norm_inv,W.unit,inv_one,one_mul,point_norm]
    induction i with
    | zero =>
      rw [undo,ite_eq_right he,norm_smul,norm_inv,h b d he,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,point_norm,pow_zero,max_self,pow_one]
      exact W.large.le
    | succ i ih =>
      rw [undo,ite_eq_right he,norm_smul,norm_inv,h b d he,inv_one,one_mul,sub_eq_add_neg]
      refine (WeightedC0.norm_add_le_max _ _).trans ?_
      rw [norm_neg,point_norm,norm_smul,W.unit,one_mul]
      exact (max_le le_rfl ih).trans (pow_le_pow_right₀ W.large.le (by omega))

def resolve (h : W.Separated) (d : B) : W.Endo :=
  WeightedC0.mkCLM _ W.r W.pos.le (W.close h d)

lemma resolve_bound (h : W.Separated) (d : B) : ‖W.resolve h d‖ ≤ W.r :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma resolve_point (h : W.Separated) (d : B) (a : Option B) (i : ℕ) :
    W.resolve h d (W.point a i) = W.undo d a i := by
  rw [resolve,point,WeightedC0.mkCLM_single,one_smul]

def difOp (u : ℂ_[p]) : W.Endo := W.shift - u • 1

lemma dif_apply (u : ℂ_[p]) (x : W.Space) : W.difOp u x = W.shift x - u • x := by
  rw [difOp,sub_apply,smul_apply,one_apply_eq_self]

lemma dif_same (d : B) (i : ℕ) :
    W.difOp (W.z d) (W.point (some d) (i+1)) = W.z d • W.point (some d) i := by
  rw [dif_apply,shift_point,step,smul_add,add_sub_cancel_left]

lemma undo_right (h : W.Separated) (d : B) (a : Option B) (i : ℕ) :
    W.difOp (W.z d) (W.undo d a i) = W.point a i := by
  cases a with
  | none =>
    induction i with
    | zero =>
      rw [undo,map_smul,map_sub,dif_apply,dif_apply,shift_point,shift_point,step,step]
      apply (inv_smul_eq_iff₀ (W.tag_ne d)).mpr
      abel
    | succ i ih =>
      rw [undo,map_add,map_smul,ih,dif_apply,shift_point,step,sub_add_cancel]
  | some b =>
    by_cases he : b=d
    · rw [he,undo_same,map_smul,dif_same,inv_smul_smul₀ (W.tag_ne _)]
    have hn := W.separated_unit h he
    induction i with
    | zero =>
      rw [undo,ite_eq_right he,map_smul,map_sub,dif_apply,dif_apply,shift_point,shift_point,step,step]
      apply (inv_smul_eq_iff₀ hn).mpr
      rw [sub_smul]
      abel
    | succ i ih =>
      rw [undo,ite_eq_right he,map_smul,map_sub,map_smul,ih,dif_apply,shift_point,step]
      apply (inv_smul_eq_iff₀ hn).mpr
      rw [sub_smul,smul_add]
      abel

lemma advance_resolve (h : W.Separated) (d : B) :
    W.resolve h d (W.point none 1) = W.point (some d) 0 := by
  rw [resolve_point,undo,undo,smul_inv_smul₀ (W.tag_ne _)]
  abel

lemma inverse_left (h : W.Separated) (d : B) :
    W.resolve h d * W.difOp (W.z d) = 1 := by
  apply W.check
  rintro (_|b) i
  · rw [mul_apply_eq_comp,dif_apply,shift_point,step,map_sub,map_smul,resolve_point,
      resolve_point,undo,one_apply_eq_self,add_sub_cancel_right]
  by_cases he : b = d
  · subst b
    cases i with
    | zero =>
      rw [mul_apply_eq_comp,dif_apply,shift_point,step,add_sub_cancel_left,
        advance_resolve,one_apply_eq_self]
    | succ i =>
      rw [mul_apply_eq_comp,dif_same,map_smul,resolve_point,undo_same,smul_inv_smul₀ (W.tag_ne _),
        one_apply_eq_self]
  have hn := W.separated_unit h he
  rw [mul_apply_eq_comp,dif_apply,map_sub,map_smul,shift_point,one_apply_eq_self]
  cases i with
  | zero =>
    rw [step,map_add,map_smul,advance_resolve,add_sub_right_comm,
      ← sub_smul,resolve_point,undo,ite_eq_right he,smul_inv_smul₀ hn,sub_add_cancel]
  | succ i =>
    rw [step,map_smul,map_add,smul_add,add_sub_right_comm,← sub_smul,
      resolve_point,resolve_point,undo,ite_eq_right he,smul_inv_smul₀ hn,sub_add_cancel]

lemma inverse_right (h : W.Separated) (d : B) :
    W.difOp (W.z d) * W.resolve h d = 1 := by
  apply W.check
  intro b i
  rw [mul_apply_eq_comp,resolve_point,undo_right W h,one_apply_eq_self]

lemma dif_unit (h : W.Separated) (d : B) : IsUnit (W.difOp (W.z d)) :=
  ⟨⟨_,W.resolve h d,W.inverse_right h d,W.inverse_left h d⟩,rfl⟩

lemma shift_bound : ‖W.shift‖ ≤ W.r := WeightedC0.norm_mkCLM_le _ _ _ _

lemma shift_lower (h : W.Separated) (d : B) (x : W.Space) :
    ‖x‖ ≤ W.r * ‖W.difOp (W.z d) x‖ := by
  have he := (W.resolve h d).le_of_opNorm_le (W.resolve_bound h d) (W.difOp (W.z d) x)
  rwa [← mul_apply_eq_comp,inverse_left,one_apply_eq_self] at he

def Fits (a : ℂ_[p]) := ‖a‖ * W.r < 1 ∨ ∃ d : B, ‖a‖ = 1 ∧ ‖1-a*W.z d‖ * W.r < 1

def BoundedInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (U : E →L[ℂ_[p]] E) (C : ℝ) :=
  ∃ V : E →L[ℂ_[p]] E, ‖V‖ ≤ C ∧ V*U = 1 ∧ U*V = 1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [CompleteSpace E]
  [IsUltrametricDist E] {U V : E →L[ℂ_[p]] E} {c d : ℝ}

lemma BoundedInv.near (h : ‖U‖ < 1) : BoundedInv (1+U) 1 := by
  obtain ⟨S,hS,_,_,hn⟩ := neumann_isUnit_ultra U h (IsUltrametricDist.norm_add_le_max)
  refine ⟨S.symm.toContinuousLinearMap,hn,?_,?_⟩
  · change _ * (ContinuousLinearMap.id ℂ_[p] E + U) = _
    rw [← hS]
    exact ContinuousLinearMap.ext S.symm_apply_apply
  change (ContinuousLinearMap.id ℂ_[p] E + U) * _ = _
  rw [← hS]
  exact ContinuousLinearMap.ext S.apply_symm_apply

omit [CompleteSpace E] [IsUltrametricDist E] in
lemma BoundedInv.prod (h : BoundedInv U c) (k : BoundedInv V d) : BoundedInv (U*V) (c*d) := by
  obtain ⟨A,ha,h₁,h₂⟩ := h
  obtain ⟨B,hb,h₃,h₄⟩ := k
  refine ⟨B*A,?_,?_,?_⟩
  · rw [mul_comm c];exact (norm_mul_le _ _).trans
      (mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb))
  · rw [mul_assoc,← mul_assoc A,h₁,one_mul,h₃]
  rw [mul_assoc,← mul_assoc V,h₄,one_mul,h₂]

lemma BoundedInv.change (h : BoundedInv U c) (hv : ‖V‖ * c < 1) : BoundedInv (U+V) c := by
  obtain ⟨A,ha,h₁,h₂⟩ := h
  have hk : ‖V*A‖ < 1 := (norm_mul_le _ _).trans_lt
    ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_lt hv)
  have he : BoundedInv U c := ⟨A,ha,h₁,h₂⟩
  have hh := (BoundedInv.near hk).prod he
  rwa [add_mul,one_mul,mul_assoc,h₁,mul_one,one_mul] at hh
end

lemma fit_bound (a : ℂ_[p]) (h : W.Fits a) : ‖a‖ ≤ 1 := by
  rcases h with h|⟨_,ha,_⟩
  · exact (le_mul_of_one_le_right (norm_nonneg _) W.large.le).trans h.le
  exact ha.le

lemma rescale (h : W.Separated) (d : B) (a : ℂ_[p]) (ha : ‖a‖ = 1) :
    BoundedInv (a • W.difOp (W.z d)) W.r := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  refine ⟨a⁻¹ • W.resolve h d,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,ha,inv_one,one_mul];exact W.resolve_bound h d
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hn,one_smul,inverse_left]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hn,one_smul,inverse_right]

lemma invert (h : W.Separated) {a : ℂ_[p]} (ha : W.Fits a) :
    BoundedInv (1 - a • W.shift) W.r := by
  rcases ha with ha | ⟨b,hu,hb⟩
  · have he : ‖-(a • W.shift)‖ < 1 := by
      rw [norm_neg,norm_smul]
      exact (mul_le_mul_of_nonneg_left W.shift_bound (norm_nonneg _)).trans_lt ha
    obtain ⟨V,hV,h₁,h₂⟩ := BoundedInv.near he
    rw [sub_eq_add_neg]
    exact ⟨V,hV.trans W.large.le,h₁,h₂⟩
  have he : ‖(1-a*W.z b) • (1:W.Endo)‖ * W.r < 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le) W.pos.le).trans_lt hb
  have hh := (W.rescale h b (-a) (by rw [norm_neg,hu])).change he
  have eq : -a • W.difOp (W.z b) + (1-a*W.z b) • (1:W.Endo) = 1-a • W.shift := by
    rw [difOp]
    module
  rwa [eq] at hh
end Window
end GammaProg.Poles
end
end

/- Roll -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Roll
variable {p : ℕ} [Fact p.Prime] {I J K L D E : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : E → PosReal}
open GammaProg.Joint GammaProg.Poles GammaProg.Poles.Window

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V]

abbrev Op (p : ℕ) [Fact p.Prime] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] :=
  V →L[ℂ_[p]] V

def vanish (A : Op p V) : List ℂ_[p] → Op p V
  | [] => 1
  | a::l => vanish A l * (A - a • 1)

variable {A T U : Op p V} {r : ℝ}

lemma shifted_short (hA : ‖A‖ ≤ 1) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) :
    ‖A - a • 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (Mahler.op_ultra _ _).trans (max_le hA ?_)
  rw [norm_neg,norm_smul]
  exact one_bound ha (norm_nonneg _) ContinuousLinearMap.norm_id_le

lemma next_norm (hA : ‖A‖ ≤ 1) {a : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hr : 1 ≤ r)
    (hT : ‖T‖ ≤ r) (hU : ‖U‖ ≤ r) {Y : Op p V} (n : ℕ) (hY : ‖Y‖ ≤ r^(2*n)) :
    ‖U*(1+T*Y*(A-a • 1))‖ ≤ r^(2*(n+1)) := by
  have hr₀ := zero_le_one.trans hr
  rw [Nat.mul_succ,add_comm _ 2,pow_add,pow_two,mul_assoc r r]
  apply (norm_mul_le _ _).trans
  refine mul_le_mul hU ((Mahler.op_ultra _ _).trans (max_le ?_ ?_)) (norm_nonneg _) hr₀
  · exact ContinuousLinearMap.norm_id_le.trans (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hr))
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (shifted_short hA ha)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul hT hY (norm_nonneg _) hr₀)

lemma reverse_commute {R S X : Op p V} (he : Commute R X) (hl : S*R=1) (hr : R*S=1) :
    Commute S X := by
  show S*X=X*S
  calc
    S*X = S*X*(R*S) := by rw [hr,mul_one]
    _ = X*S := by rw [← mul_assoc,mul_assoc S,← he.eq,← mul_assoc S,hl,one_mul]

lemma comm {a : ℂ_[p]} (h : Commute T A) (hl : U*(1-a • T) = 1) (hr : (1-a • T)*U = 1) :
    Commute (1-T*A) U := by
  apply Commute.symm
  refine reverse_commute ?_ hl hr
  have hc : Commute T (1-T*A) := (Commute.one_right _).sub_right ((Commute.refl _).mul_right h)
  exact (Commute.one_left _).sub_left (hc.smul_left a)

lemma resolve_recurrence (h : Commute T A) (a : ℂ_[p]) (hl : U*(1-a • T) = 1)
    (hr : (1-a • T)*U = 1) {Y : Op p V} (hc : Commute (1-T*A) Y) :
    Commute (1-T*A) (U*(1+T*Y*(A-a • 1))) := by
  have ht : Commute (1-T*A) T := (Commute.one_left _).sub_left ((Commute.refl _).mul_left h.symm)
  have ha : Commute (1-T*A) A := (Commute.one_left _).sub_left (h.mul_left (Commute.refl _))
  exact (comm h hl hr).mul_right ((Commute.one_right _).add_right
    ((ht.mul_right hc).mul_right (ha.sub_right ((Commute.one_right _).smul_right a))))

lemma recursion (h : Commute T A) (a : ℂ_[p]) (hl : U*(1-a • T) = 1)
    (hr : (1-a • T)*U = 1) {Y : Op p V} (x : V)
    (hx : (1-T*A) (Y ((A-a • 1) x)) = (A-a • 1) x) :
    (1-T*A) ((U*(1+T*Y*(A-a • 1))) x) = x := by
  have ht : Commute (1-T*A) T := (Commute.one_left _).sub_left ((Commute.refl _).mul_left h.symm)
  rw [← mul_apply_eq_comp,← mul_assoc,(comm h hl hr).eq,mul_assoc,mul_add,mul_one,
    ← mul_assoc,← mul_assoc,ht.eq,mul_assoc T,mul_apply_eq_comp,add_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,hx]
  have hh : (1-T*A) x + T ((A-a • 1) x) = (1-a • T) x := by
    simp only [sub_apply,smul_apply,one_apply_eq_self,mul_apply_eq_comp,map_sub,map_smul]
    abel
  rw [hh,← mul_apply_eq_comp,hl,one_apply_eq_self]

theorem inverse_on (h : Commute T A) (hr : 1 ≤ r) (hT : ‖T‖ ≤ r) (hA : ‖A‖ ≤ 1)
    (l : List ℂ_[p]) (hl : ∀ a ∈ l, ‖a‖ ≤ 1 ∧ BoundedInv (1-a • T) r) :
    ∃ Y : Op p V, ‖Y‖ ≤ r^(2*l.length) ∧ Commute (1-T*A) Y ∧
      ∀ x, vanish A l x = 0 → (1-T*A) (Y x) = x := by
  induction l with
  | nil =>
    refine ⟨0,by simp,Commute.zero_right _,fun x hx => ?_⟩
    rw [vanish,one_apply_eq_self] at hx
    rw [hx,map_zero,map_zero]
  | cons a l ih =>
    obtain ⟨ha,U,hU,h1,h2⟩ := hl a (by simp)
    obtain ⟨Y,hY,hc,hy⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    refine ⟨_,next_norm hA ha hr hT hU _ hY,resolve_recurrence h a h1 h2 hc,fun x hx => ?_⟩
    rw [vanish,mul_apply_eq_comp] at hx
    exact recursion h a h1 h2 _ (hy _ hx)

open Polynomial Module
variable {L : Type} [AddCommGroup L] [Module ℂ_[p] L]

def splitPoly (l : List ℂ_[p]) : ℂ_[p][X] :=
  ((l:Multiset ℂ_[p]).map (fun a => X-C a)).prod

lemma split_apply (B : Module.End ℂ_[p] L) (f : L →ₗ[ℂ_[p]] V)
    (h : ∀ x, A (f x) = f (B x)) (l : List ℂ_[p]) (x : L) :
    vanish A l (f x) = f (aeval B (splitPoly l) x) := by
  induction l generalizing x with
  | nil => simp [vanish,splitPoly]
  | cons a l ih =>
    have he : splitPoly (a::l) = splitPoly l * (X-C a) := by
      simp [splitPoly,mul_comm]
    rw [he,map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,vanish,
      mul_apply_eq_comp,sub_apply,smul_apply,one_apply_eq_self,h,← map_smul,← map_sub,ih]
    rfl

lemma kill (hA : ‖A‖ ≤ 1) (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    ∃ l : List ℂ_[p], (∀ a ∈ l, ‖a‖ ≤ 1) ∧ vanish A l = 0 := by
  let B := A.toLinearMap.rangeRestrict.comp (LinearMap.range A.toLinearMap).subtype
  let f := A.toLinearMap.range.subtype
  have h (x : A.toLinearMap.range) : A (f x) = f (B x) := rfl
  let l := B.charpoly.roots.toList
  have he : splitPoly l = B.charpoly := by
    rw [splitPoly,Multiset.coe_toList]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic B)).symm
  refine ⟨0::l,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · simp
    have hr : a ∈ B.charpoly.roots := Multiset.mem_toList.mp hm
    have hm' := (Module.End.hasEigenvalue_iff_isRoot_charpoly B a).mpr
      ((mem_roots (LinearMap.charpoly_monic B).ne_zero).mp hr)
    obtain ⟨x,hx,hne⟩ := hm'.exists_hasEigenvector
    have hx' : A (f x) = a • f x := by rw [h,Module.End.mem_eigenspace_iff.mp hx,map_smul]
    have hn : f x ≠ 0 := fun he => hne (Subtype.ext he)
    have hb := A.le_of_opNorm_le hA (f x)
    rw [hx',norm_smul] at hb
    exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hn)
  apply ContinuousLinearMap.ext
  intro v
  rw [vanish,zero_smul,sub_zero,mul_apply_eq_comp]
  have ht := split_apply B f h l (A.toLinearMap.rangeRestrict v)
  rw [he,LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at ht
  exact ht

variable {B : Type} (W : Window p B)

lemma knorm (U : Joint.Endo p w) :
    ‖kron (1:W.Endo) U‖ ≤ ‖U‖ :=
  (Joint.bound _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma wnorm (w : I → PosReal) (U : W.Endo) :
    ‖kron U (1:Joint.Endo p w)‖ ≤ ‖U‖ :=
  (Joint.bound _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma kn_sub (U : W.Endo) (a : ℂ_[p]) (w : I → PosReal) :
    kron (1 - a • U) (1:Joint.Endo p w) = 1 - a • kron U (1:Joint.Endo p w) := by
  apply Joint.by_pairs
  intro x y
  rw [act,sub_apply,smul_apply,one_apply_eq_self,one_apply_eq_self,sub_apply,smul_apply,
    one_apply_eq_self,act,one_apply_eq_self,← left_apply,map_sub,map_smul,left_apply,left_apply]

lemma kn_diff (U : Joint.Endo p w) (a : ℂ_[p]) :
    kron (1:W.Endo) (U - a • 1) = kron (1:W.Endo) U - a • 1 := by
  apply Joint.by_pairs
  intro x y
  simp only [act,sub_apply,smul_apply,one_apply_eq_self]
  rw [← right_apply,map_sub,map_smul,right_apply,right_apply]

lemma vanish_kn (U : Joint.Endo p w) (l : List ℂ_[p]) :
    vanish (kron (1:W.Endo) U) l = kron (1:W.Endo) (vanish U l) := by
  induction l with
  | nil => rw [vanish,vanish,Joint.one]
  | cons a l ih =>
    rw [vanish,ih,← kn_diff,Joint.mul,one_mul,vanish]

lemma fit_kron (w : I → PosReal) (h : W.Separated) {a : ℂ_[p]} (ha : W.Fits a) :
    BoundedInv (1 - a • kron W.shift (1:Joint.Endo p w)) W.r := by
  obtain ⟨V,hv,h₁,h₂⟩ := W.invert h ha
  rw [← kn_sub]
  refine ⟨kron V 1,(wnorm _ _ _).trans hv,?_,?_⟩
  · rw [Joint.mul,h₁,mul_one,Joint.one]
  rw [Joint.mul,h₂,mul_one,Joint.one]

theorem resolvent {U : Joint.Endo p w} (hU : ‖U‖ ≤ 1)
    {l : List ℂ_[p]} (he : vanish U l = 0)
    (h : W.Separated) (hf : ∀ a ∈ l, W.Fits a) :
    BoundedInv (1 - kron W.shift U) (W.r^(2*l.length)) := by
  let T := kron W.shift (1:Joint.Endo p w)
  let Y := kron (1:W.Endo) U
  have hc : Commute T Y := by
    change kron _ _ * kron _ _ = kron _ _ * kron _ _
    rw [Joint.mul,Joint.mul,mul_one,one_mul,mul_one,one_mul]
  have hn : ‖T‖ ≤ W.r := (wnorm _ _ _).trans W.shift_bound
  have hm : ‖Y‖ ≤ 1 := (knorm W _).trans hU
  have hz : vanish Y l = 0 := by
    rw [show Y = kron (1:W.Endo) U from rfl,vanish_kn,he]
    apply by_pairs
    intro x y
    rw [act,zero_apply,zero_apply,← right_apply,map_zero]
  obtain ⟨X,hX,hc',hx⟩ := inverse_on hc W.large.le hn hm l (fun a ha =>
    ⟨W.fit_bound a (hf _ ha),fit_kron W w h (hf _ ha)⟩)
  have hh : T*Y = kron W.shift U := by unfold T Y;rw [Joint.mul,mul_one,one_mul]
  have ht : (1-T*Y)*X = 1 :=
    ContinuousLinearMap.ext fun x => hx x (by rw [hz,zero_apply])
  rw [← hh]
  exact ⟨X,hX,hc'.eq.symm.trans ht,ht⟩
end GammaProg.Roll
end
end

/- Tags -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH Filter Polynomial
open scoped Classical Topology
namespace GammaProg.Affinoid
variable {p : ℕ} [Fact p.Prime]

lemma compact {K : Type} [NormedField K] [ProperSpace K] (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ i j : ℕ, i < j ∧ ‖x^i - x^j‖ < 1 := by
  have hm (i : ℕ) : x^i ∈ Metric.closedBall (0:K) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  obtain ⟨a,_,φ,hφ,h⟩ := (isCompact_closedBall (0:K) 1).tendsto_subseq hm
  have ht := h.sub (h.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at ht
  obtain ⟨i,hi⟩ := (ht.norm.eventually
    (gt_mem_nhds (show ‖(0:K)‖ < 1 by rw [norm_zero];norm_num))).exists
  exact ⟨φ i,φ (i+1),hφ (Nat.lt_succ_self _),hi⟩

lemma approximate (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ y : PadicAlgCl p, ‖y‖ ≤ 1 ∧ ‖x - (y:ℂ_[p])‖ < 1 := by
  obtain ⟨y,hy⟩ := (UniformSpace.Completion.denseRange_coe (α:=PadicAlgCl p)).exists_dist_lt x
    (show (0:ℝ) < 1 by norm_num)
  change dist x (y:ℂ_[p]) < 1 at hy
  rw [dist_eq_norm] at hy
  refine ⟨y,?_,hy⟩
  rw [← PadicComplex.norm_extends]
  have hu := norm_sub_le_max_padicComplex x (x - (y:ℂ_[p]))
  rw [sub_sub_cancel] at hu
  exact hu.trans (max_le hx hy.le)

lemma recurs (x : padicValSubring p) :
    ∃ i j : ℕ, i < j ∧ (padicRed p x)^i = (padicRed p x)^j := by
  obtain ⟨y,hy,hh⟩ := approximate (x:ℂ_[p]) x.property
  let S := IntermediateField.adjoin ℚ_[p] ({y}:Set (PadicAlgCl p))
  have hf : FiniteDimensional ℚ_[p] S :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let _ := FiniteDimensional.proper ℚ_[p] S
  let z : S := ⟨y,IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)⟩
  obtain ⟨i,j,hij,hz⟩ := compact z hy
  let v : padicValSubring p := ⟨(y:ℂ_[p]),by
    change ‖(y:ℂ_[p])‖ ≤ 1
    rwa [PadicComplex.norm_extends]⟩
  refine ⟨i,j,hij,?_⟩
  rw [(padicRed_eq_iff p x v).mpr hh,← map_pow,← map_pow,padicRed_eq_iff]
  change ‖((y:ℂ_[p])^i) - ((y:ℂ_[p])^j)‖ < 1
  rw [PadicComplex.coe_eq,← map_pow,← map_pow,← map_sub,← PadicComplex.coe_eq,PadicComplex.norm_extends]
  exact hz

lemma residue (x : padicValSubring p) :
    ∃ y : Bar p, padicResidueLift p y = padicRed p x := by
  obtain ⟨i,j,hi,hx⟩ := recurs x
  let P : (Bar p)[X] := X^i - X^j
  have hn : P ≠ 0 := sub_ne_zero.mpr (fun he => by
    have h := congrArg Polynomial.natDegree he
    rw [natDegree_X_pow,natDegree_X_pow] at h
    exact hi.ne h)
  have hm : padicRed p x ∈ (P.map (padicResidueLift p)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hn),IsRoot.def]
    simp only [P,Polynomial.map_sub,Polynomial.map_pow,map_X,eval_sub,eval_pow,eval_X,hx,sub_self]
  rw [(IsAlgClosed.splits P).roots_map,Multiset.mem_map] at hm
  obtain ⟨y,_,he⟩ := hm
  exact ⟨y,he⟩

lemma pick (x : ℂ_[p]) (hx : ‖x‖ = 1) :
    ∃ b : Bar p, b ≠ 0 ∧ ‖1-x*teichLift p b‖ < 1 := by
  let u : padicValSubring p := ⟨x⁻¹,by change ‖x⁻¹‖ ≤ 1; rw [norm_inv,hx,inv_one]⟩
  obtain ⟨b,hb⟩ := residue u
  have hc : ‖x⁻¹-teichLift p b‖ < 1 := (padicRed_eq_iff p u
    ⟨teichLift p b,norm_teichLift_le_one b⟩).mp ((padicRed_teichLift b).trans hb).symm
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have he : ‖1-x*teichLift p b‖ < 1 := by
    rw [← mul_inv_cancel₀ hn,← mul_sub,norm_mul,hx,one_mul]
    exact hc
  refine ⟨b,fun h => ?_,he⟩
  rw [h,teichLift_zero,mul_zero,sub_zero,norm_one] at he
  exact lt_irrefl _ he

lemma split (s : Finset ℂ_[p]) :
    ∃ t : Finset (Bar p), 0 ∉ t ∧ 1 ∈ t ∧
      ∀ x ∈ s, ‖x‖ = 1 → ∃ b ∈ t, ‖1-x*teichLift p b‖ < 1 := by
  let u := s.filter fun x => ‖x‖=1
  choose f hf hg using fun b : u => pick b.val (mem_filter.mp b.property).2
  refine ⟨insert 1 (univ.image f),?_,mem_insert_self _ _,fun x hx hn => ?_⟩
  · simp only [mem_insert,mem_image]
    rintro (he|⟨b,_,he⟩)
    · exact zero_ne_one he
    exact hf b he
  let b : u := ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  exact ⟨f b,mem_insert_of_mem (mem_image_of_mem f (mem_univ _)),hg b⟩

lemma repeated {D : ℕ} {x : Bar p} (hx : x^(p^D)=x) (j : ℕ) :
    x^(p^(D*j))=x := by
  induction j with
  | zero => rw [mul_zero,pow_zero,pow_one]
  | succ j ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hx]

lemma common (s : Finset (Bar p)) : ∃ D : ℕ, 0 < D ∧ ∀ b ∈ s, b^(p^D) = b := by
  choose m hm he using fun b : s => exists_pow_eq_self_algClosure b.val
  let d := ∏ b, m b
  refine ⟨d,Finset.prod_pos (fun b _ => hm b),fun b hb => ?_⟩
  let i : s := ⟨b,hb⟩
  obtain ⟨j,hj⟩ := (dvd_prod_of_mem m (mem_univ i) : m i ∣ d)
  rw [show d = m i*j from hj]
  exact repeated (he i) j

lemma gap (a b : Bar p) (h : a ≠ b) :
    ‖teichLift p a-teichLift p b‖ = 1 := by
  refine le_antisymm ((norm_sub_le_max_padicComplex _ _).trans
    (max_le (norm_teichLift_le_one _) (norm_teichLift_le_one _))) (le_of_not_gt fun he => h ?_)
  have hr := (padicRed_eq_iff p ⟨teichLift p a,norm_teichLift_le_one a⟩
    ⟨teichLift p b,norm_teichLift_le_one b⟩).mpr he
  rw [padicRed_teichLift,padicRed_teichLift] at hr
  exact padicResidueLift_injective p hr

open Poles

def ringWindow (t : Finset (Bar p)) (h : 0 ∉ t) (r : ℝ) (hr : 1 < r) : Window p t where
  r := r
  large := hr
  z b := teichLift p b.val
  unit b := norm_teichLift_eq_one (fun he => h (he ▸ b.property))

lemma separated (t : Finset (Bar p)) (h : 0 ∉ t) (r : ℝ) (hr : 1 < r) :
    (ringWindow t h r hr).Separated := fun a b he => gap a.val b.val (fun h => he (Subtype.ext h))

lemma near {c : ℝ} (h : c < 1) : ∀ᶠ r : ℝ in 𝓝 1, c*r < 1 := by
  have ht : Tendsto (fun r : ℝ => c*r) (𝓝 1) (𝓝 (c*1)) :=
    tendsto_const_nhds.mul tendsto_id
  exact ht.eventually (gt_mem_nhds (by rwa [mul_one]))

lemma select (s : Finset ℂ_[p]) (hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∃ (t : Finset (Bar p)) (ht : 0 ∉ t) (D : ℕ), 0 < D ∧ 1 ∈ t ∧
      (∀ b ∈ t, b^(p^D)=b) ∧
      ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, ∀ x ∈ s, (ringWindow t ht r hr).Fits x := by
  obtain ⟨t,h0,h1,hb⟩ := split s
  obtain ⟨D,hD,hd⟩ := common t
  refine ⟨t,h0,D,hD,h1,hd,?_⟩
  have he (x : s) : ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, (ringWindow t h0 r hr).Fits x := by
    rcases (hs x.val x.property).eq_or_lt with he|he
    · obtain ⟨b,hm,hh⟩ := hb x.val x.property he
      filter_upwards [near hh] with r hr using fun _ => Or.inr ⟨⟨b,hm⟩,he,hr⟩
    filter_upwards [near he] with r hr using fun _ => Or.inl hr
  filter_upwards [eventually_all.mpr he] with r hr using fun h x hx => hr ⟨x,hx⟩ h

lemma size {t : Finset (Bar p)} {ht : 0 ∉ t} {D j : ℕ} (hD : 0 < D) (hj : 0 < j)
    (hd : ∀ b ∈ t, b^(p^D) = b) {r : ℝ} (hr : 1 < r) (hr' : r ≤ p) :
    (ringWindow t ht r hr).Size (p^(D*j)) := by
  have hn := Nat.mul_pos hD hj
  refine ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne',?_,?_⟩
  · rw [Mahler.norm_q,← div_eq_inv_mul,div_le_one (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos (D*j))]
    refine hr'.trans (Nat.cast_le.mpr ?_)
    exact Nat.le_self_pow hn.ne' p
  exact fun b => teichLift_pow_eq_self hn (repeated (hd b.val b.property) j)

open Joint Poles.Window

theorem simultaneous {I D : Type} [Fintype D] {w : I → PosReal} (A : D → Joint.Endo p w)
    (hu : ∀ i, ‖A i‖ ≤ 1) (hf : ∀ i, FiniteDimensional ℂ_[p] (A i).toLinearMap.range) :
    ∃ (t : Finset (Bar p)) (ht : 0 ∉ t) (b : ℕ), 0 < b ∧ 1 ∈ t ∧
      (∀ x ∈ t, x^(p^b)=x) ∧
      ∀ᶠ r : ℝ in 𝓝 1, ∀ hr : 1 < r, ∀ i,
        BoundedInv (1 - kron (ringWindow t ht r hr).shift (A i)) 2 := by
  choose l hn he using fun i => Roll.kill (hu i) (hf i)
  let s := univ.biUnion (fun i => (l i).toFinset)
  have h (x) (hx : x ∈ s) : ‖x‖ ≤ 1 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hn i x (List.mem_toFinset.mp hi)
  obtain ⟨t,ht,b,hb,h1,hx,hg⟩ := select s h
  refine ⟨t,ht,b,hb,h1,hx,?_⟩
  have hp (i) : ∀ᶠ r : ℝ in 𝓝 1, r^(2*(l i).length) < 2 :=
    ((continuousAt_id.pow (2*(l i).length)).tendsto).eventually (gt_mem_nhds (by simp))
  filter_upwards [hg,eventually_all.mpr hp] with r hr hq
  intro hl i
  obtain ⟨V,hv,hl',hr'⟩ := Roll.resolvent (ringWindow t ht r hl) (hu i) (he i)
    (separated _ _ _ _) (fun a ha => hr hl a (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr ha⟩))
  exact ⟨V,hv.trans (hq i).le,hl',hr'⟩
end GammaProg.Affinoid
end
end
