import Conjectures.Goldbach.DswStepGammaProgression.GPTransitions

/- A change of scale between two successive applications of Frobenius.
   All operators below act on the unprojected rows. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
namespace Gauge
variable {p : ℕ} [Fact p.Prime] {B J I : Type} [Fintype B] [Fintype J]

def root (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ (p+1))
    (pow_pos (Fact.out : p.Prime).pos 2))

theorem root_pow (p : ℕ) [Fact p.Prime] :
    root p ^ (p^2) = (p : ℂ_[p]) ^ (p+1) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ (p+1))
    (pow_pos (Fact.out : p.Prime).pos 2))

lemma root_val (p : ℕ) [Fact p.Prime] : ‖root p‖ ^ (p^2) = rate p ^ (p+1) := by
  rw [← norm_pow,root_pow,norm_pow,norm_p_padicComplex,rate]

lemma root_ne (p : ℕ) [Fact p.Prime] : root p ≠ 0 := by
  intro h
  have hh := root_val p
  rw [h,norm_zero,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hh
  exact (pow_pos (rate_pos p) _).ne hh

lemma root_small (p : ℕ) [Fact p.Prime] : ‖root p‖ < 1 := by
  by_contra! h
  have he := one_le_pow₀ h (n:=p^2)
  rw [root_val] at he
  exact (pow_lt_one₀ (rate_pos p).le (rate_lt_one p) (Nat.succ_ne_zero _)).not_ge he

def ratio (p : ℕ) [Fact p.Prime] := ‖root p‖^p * (p:ℝ) ^ ((1 : ℝ) / ((p:ℝ)-1))

lemma ratio_pos (p : ℕ) [Fact p.Prime] : 0 < ratio p := by
  have hh := norm_pos_iff.mpr (root_ne p)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold ratio
  positivity

lemma ratio_lt (p : ℕ) [Fact p.Prime] : ratio p < 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hd : (p:ℝ) - 1 ≠ 0 := by exact_mod_cast (show (p:ℤ) - 1 ≠ 0 by omega)
  by_contra! h
  have hh := one_le_pow₀ h (n:=p * (p-1))
  rw [ratio,mul_pow,← pow_mul,← mul_assoc,← sq, pow_mul,root_val,
    ← Real.rpow_mul_natCast hp'.le,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one,show (1:ℝ) / ((p:ℝ)-1) * (p*((p:ℝ)-1)) = p by field_simp,
    Real.rpow_natCast,← pow_mul] at hh
  have hk : p < (p+1)*(p-1) := by rw [Nat.mul_sub_one, lt_tsub_iff_left]; nlinarith
  have ha := pow_lt_pow_right_of_lt_one₀ (rate_pos p) (rate_lt_one p) hk
  have he := mul_lt_mul_of_pos_right ha (pow_pos hp' p)
  rw [← mul_pow,rate,inv_mul_cancel₀ hp'.ne',one_pow] at he
  exact he.not_ge hh

variable {H A Z : Op p I}

def expoTerm (H : Op p I) (n : ℕ) : Op p I := ((n.factorial : ℂ_[p])⁻¹) • (H^n)

def expo (H : Op p I) := ∑' n, expoTerm H n

lemma expoTerm_le (h : ‖H‖ ≤ ‖root p‖ ^ p) (n : ℕ) :
    ‖expoTerm H n‖ ≤ ratio p ^ n := by
  have hb : ‖H^n‖ ≤ (‖root p‖^p)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) (by positivity))
  rw [expoTerm,norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have hh := norm_div_factorial_le ((root p)^p) n
  rw [norm_div,norm_pow,norm_pow,div_eq_inv_mul] at hh
  exact hh

lemma expoSummable (h : ‖H‖ ≤ ‖root p‖ ^ p) : Summable (expoTerm H) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (ratio_pos p).le (ratio_lt p))
    (expoTerm_le h)

lemma expo_small (h : ‖H‖ ≤ ‖root p‖ ^ p) : ‖expo H - 1‖ ≤ ratio p := by
  rw [expo,(expoSummable h).tsum_eq_zero_add,show expoTerm H 0 = 1 by simp [expoTerm],add_comm,add_sub_cancel_right]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (ratio_pos p).le fun i =>
    (expoTerm_le h _).trans ?_
  exact pow_le_of_le_one (ratio_pos p).le (ratio_lt p).le (by omega)

lemma expo_norm (h : ‖H‖ ≤ ‖root p‖ ^ p) : ‖expo H‖ ≤ 1 := by
  rw [← sub_add_cancel (expo H) 1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((expo_small h).trans (ratio_lt p).le) ContinuousLinearMap.norm_id_le)

lemma commute_power (he : A * H = H * A + Z) (hc : Commute Z H) (n : ℕ) :
    A * H^(n+1) = H^(n+1) * A + ((n+1:ℕ):ℂ_[p]) • (H^n * Z) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ H (n+1),← mul_assoc,ih,add_mul,mul_assoc,he,mul_add,← mul_assoc,
      smul_mul_assoc,mul_assoc _ Z,hc.eq,← mul_assoc,← pow_succ H n,Nat.cast_succ (n+1),add_smul,one_smul]
    abel

lemma expo_swap (h : ‖H‖ ≤ ‖root p‖ ^ p) (he : A * H = H * A + Z) (hc : Commute Z H) :
    A * expo H = expo H * (A + Z) := by
  have hs := expoSummable h
  have ht (n : ℕ) : A * expoTerm H (n+1) =
      expoTerm H (n+1) * A + expoTerm H n * Z := by
    rw [expoTerm,expoTerm,mul_smul_comm,commute_power he hc,smul_add,smul_smul,
      smul_mul_assoc,smul_mul_assoc]
    congr 2
    rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),mul_one]
  rw [expo, mul_add, ← hs.tsum_mul_left, ← hs.tsum_mul_right, ← hs.tsum_mul_right,
    (hs.mul_left A).tsum_eq_zero_add,(hs.mul_right A).tsum_eq_zero_add]
  simp only [ht,show expoTerm H 0 = 1 by simp [expoTerm],mul_one,one_mul]
  rw [add_assoc]
  congr 1
  exact Summable.tsum_add ((hs.comp_injective Nat.succ_injective).mul_right A) (hs.mul_right Z)

lemma commute_expo (hc : Commute A H) : Commute A (expo H) := by
  apply Commute.tsum_right
  intro i
  exact (hc.pow_right i).smul_right _

def scale (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] : Op p (Index B J) :=
  WeightedC0.diagCLM (fun x => root p ^ mass x) 1 zero_le_one
    (fun x => by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (root_small p).le)

lemma scale_basis (p : ℕ) [Fact p.Prime] (x : Index B J) :
    scale p B J (basis p x) = root p ^ mass x • basis p x := by
  apply WeightedC0.ext
  intro y
  change root p ^ mass y * basis p x y = root p ^ mass x * basis p x y
  rw [basis,pt_apply]
  split
  · subst y; rfl
  simp

lemma scale_diag (p : ℕ) [Fact p.Prime] (f : Index B J → ℕ) :
    Commute (scale p B J) (diagonal p f) := by
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,diagonal_basis,scale_basis,map_smul]
  rw [smul_comm]

lemma mass_slide (l : B) (v : Option J) (x : Index B J) (n : ℕ) :
    mass (slide n l v x) = mass x + n := by
  simp [mass,slide,sum_add_distrib]

lemma scale_along (p : ℕ) [Fact p.Prime] (l : B) (v : Option J) (n : ℕ) :
    scale p B J * (along p (shift l v))^n =
      (root p ^ n • (along p (shift l v))^n) * scale p B J := by
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_slide,scale_basis,map_smul,
    ContinuousLinearMap.smul_apply,smul_smul,mass_slide,pow_add]

variable (c : B → Option J → Bar p)

def smallJump (l : B) (v : Option J) (n : ℕ) :=
  root p ^ p^n • jumpMap c l v n

lemma scale_jump (l : B) (v : Option J) (n : ℕ) :
    scale p B J * jumpMap c l v n = smallJump c l v n * scale p B J := by
  rw [smallJump,jumpMap,mul_smul_comm,scale_along,smul_comm (root p ^ _)]
  simp only [smul_mul_assoc]

def wind (l : B) (v : Option J) (n : ℕ) :=
  (((p:ℂ_[p])^(n+1))⁻¹) • smallJump c l v (n+1)

def fieldOp (l : B) (v : Option J) := ∑' n, wind c l v n
def potential := -∑ l, ∑ v, fieldOp c l v
def change := expo (potential c)
def correction (l : B) (v : Option J) := ∑' n, smallJump c l v (n+1)

lemma smallJump_sum (l : B) (v : Option J) : Summable (smallJump c l v) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p))
  intro n
  rw [smallJump,norm_smul,norm_pow]
  have hh := Nat.lt_pow_self (n:=n) (Fact.out : p.Prime).one_lt
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (root_small p).le)).trans ?_
  exact (norm_jumpMap c l v n).trans (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega))

lemma wind_norm (l : B) (v : Option J) (n : ℕ) :
    ‖wind c l v n‖ ≤ ‖root p‖ ^ (p^(n+1)) := by
  have hv : ‖jumpMap c l v (n+1)‖ ≤ rate p ^ (n+1) := by
    refine (norm_jumpMap c l v _).trans ?_
    have hn := Nat.lt_pow_self (n:=n+1) (Fact.out : p.Prime).one_lt
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
  rw [wind,norm_smul,norm_inv,norm_pow,norm_p_padicComplex,smallJump,norm_smul,norm_pow,
    mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) ((inv_mul_le_iff₀ (pow_pos (rate_pos p) _)).mpr
    (by rw [mul_one];exact hv))

lemma wind_sum (l : B) (v : Option J) : Summable (wind c l v) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) (root_small p))
  intro n
  exact (wind_norm c l v n).trans (pow_le_pow_of_le_one (norm_nonneg _) (root_small p).le
    (le_trans (Nat.le_succ n) (Nat.lt_pow_self (n:=n+1) (Fact.out : p.Prime).one_lt).le))

lemma pot_norm : ‖potential c‖ ≤ ‖root p‖^p := by
  rw [potential,norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v _ => ?_
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n =>
    (wind_norm c l v n).trans ?_
  exact pow_le_pow_of_le_one (norm_nonneg _) (root_small p).le
    (Nat.le_self_pow (Nat.succ_ne_zero n) p)

lemma change_norm : ‖change c‖ ≤ 1 := expo_norm (pot_norm c)
lemma change_err : ‖change c - 1‖ ≤ ratio p := expo_small (pot_norm c)

lemma scale_tail (l : B) (v : Option J) :
    scale p B J * tailFlux c l v = correction c l v * scale p B J := by
  have hs : Summable fun r => jumpMap c l v (r+1) :=
    (summable_nat_add_iff 1).mpr (jump_summable c l v)
  have ht : Summable fun r => smallJump c l v (r+1) :=
    (summable_nat_add_iff 1).mpr (smallJump_sum c l v)
  rw [tailFlux,correction,← hs.tsum_mul_left,← ht.tsum_mul_right]
  exact tsum_congr fun n => scale_jump c l v _

lemma commutes {T : Op p (Index B J)}
    (ht : ∀ l v, Commute T (along p (shift l v))) : Commute T (potential c) := by
  apply Commute.neg_right
  apply Commute.sum_right
  intro l _
  apply Commute.sum_right
  intro v _
  apply Commute.tsum_right
  intro n
  exact ((((ht l v).pow_right _).smul_right _).smul_right _).smul_right _

lemma shift_comm (l : B) (v : Option J) : Commute (along p (shift l v)) (potential c) := by
  apply commutes
  intro i j
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  exact congrArg (basis p)
    (Prod.ext (funext fun _ => Nat.add_right_comm _ _ _) (funext fun _ => Nat.add_right_comm _ _ _))

lemma correction_comm (l : B) (v : Option J) : Commute (correction c l v) (potential c) := by
  apply Commute.tsum_left
  intro n
  exact (((shift_comm c l v).pow_left _).smul_left _).smul_left _

lemma raise_comm (v : Option J) : Commute (along p (raiseX v)) (change c) := by
  apply commute_expo
  apply commutes
  intro l w
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  apply congrArg (basis p)
  exact Prod.ext rfl (funext fun _ => Nat.add_right_comm _ _ _)

lemma scale_raise (p : ℕ) [Fact p.Prime] (v : Option J) :
    Commute (along p (raiseX v : Index B J → Index B J)) (scale p B J) := by
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis,scale_basis,map_smul]
  rfl

lemma degree_wind (f : Index B J → ℕ) (l : B) (v : Option J)
    (b : Prop) [Decidable b] (hf : ∀ n x, f (slide n l v x) = f x + if b then n else 0)
    (n : ℕ) :
    diagonal p f * wind c l v n = wind c l v n * diagonal p f +
      if b then smallJump c l v (n+1) else 0 := by
  apply eq_points
  intro x
  by_cases h : b <;>
    simp only [h,ite_true,ite_false,add_zero,wind,smallJump,jumpMap,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_smul,diagonal_basis,
      along_slide,hf,Nat.cast_add,Nat.cast_pow,add_smul,smul_add]
  · rw [smul_comm ((f x):ℂ_[p]),smul_comm ((f x):ℂ_[p]),smul_comm ((f x):ℂ_[p])]
    congr 1
    rw [smul_comm (((p:ℂ_[p])^(n+1))⁻¹),smul_comm (((p:ℂ_[p])^(n+1))⁻¹),
      inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
  module

lemma degree_field (f : Index B J → ℕ) (l : B) (v : Option J)
    (b : Prop) [Decidable b] (hf : ∀ n x, f (slide n l v x) = f x + if b then n else 0) :
    diagonal p f * fieldOp c l v = fieldOp c l v * diagonal p f +
      if b then correction c l v else 0 := by
  have hs := wind_sum c l v
  have ht : Summable fun n => smallJump c l v (n+1) :=
    (summable_nat_add_iff 1).mpr (smallJump_sum c l v)
  rw [fieldOp,← hs.tsum_mul_left,← hs.tsum_mul_right]
  by_cases h : b
  · rw [if_pos h,correction,← (hs.mul_right _).tsum_add ht]
    exact tsum_congr fun n => by rw [degree_wind c f l v b hf,if_pos h]
  rw [if_neg h,add_zero]
  exact tsum_congr fun n => by rw [degree_wind c f l v b hf,if_neg h,add_zero]

lemma bracket_y (i : B) :
    ydeg p J i * potential c = potential c * ydeg p J i - ∑ v, correction c i v := by
  have he (l : B) (v : Option J) :
      ydeg p J i * fieldOp c l v = fieldOp c l v * ydeg p J i +
        if i = l then correction c l v else 0 :=
    degree_field c _ l v (i=l) (fun _ _ => rfl)
  simp only [potential,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,he,sum_add_distrib]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, mem_univ, if_true]
  abel

lemma bracket_x (i : J) :
    xdeg p B i * potential c = potential c * xdeg p B i - ∑ l, correction c l (some i) := by
  have he (l : B) (v : Option J) :
      xdeg p B i * fieldOp c l v = fieldOp c l v * xdeg p B i +
        if some i = v then correction c l v else 0 :=
    degree_field c _ l v (some i=v) (fun _ _ => rfl)
  simp only [potential,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,he,sum_add_distrib,
    Finset.sum_ite_eq,mem_univ,if_true]
  abel

lemma move_expo {D L V : Op p (Index B J)} (hd : D * potential c = potential c * D - V)
    (hl : Commute L (potential c)) (hv : Commute V (potential c)) :
    (D + L + V) * change c = change c * (D + L) := by
  have he : (D + L + V) * potential c = potential c * (D + L + V) + (-V) := by
    rw [add_mul,add_mul,hd,hl.eq,hv.eq,mul_add,mul_add]; abel
  simpa only [add_neg_cancel_right,change] using expo_swap (pot_norm c) he hv.neg_left

lemma scale_first (l : B) (v : Option J) : scale p B J *
    (teichLift p (c l v) • along p (shift l v)) = smallJump c l v 0 * scale p B J := by
  have h := scale_jump c l v 0
  simpa only [show jumpMap c l v 0 = teichLift p (c l v) • along p (shift l v) by
    simp only [jumpMap,jump_zero,one_mul,pow_zero,pow_one]] using h

lemma head_comm (l : B) (v : Option J) : Commute (smallJump c l v 0) (potential c) :=
  (((shift_comm c l v).pow_left _).smul_left _).smul_left _

def scaledDy (i : B) := ydeg p J i + (∑ v, smallJump c i v 0) +
  ∑ v, correction c i v

lemma scale_linear_y (i : B) :
    scale p B J * Raw.Dy c i =
      (ydeg p J i + ∑ v, smallJump c i v 0) * scale p B J := by
  simp only [Raw.Dy,ydeg,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,scale_first,
    (scale_diag p _).eq]

lemma scale_Dy (i : B) : scale p B J * Dy c i = scaledDy c i * scale p B J := by
  rw [dy_expand,mul_add,scale_linear_y,scaledDy,add_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,scale_tail,add_mul]

lemma change_Dy (i : B) :
    change c * scale p B J * Raw.Dy c i = scaledDy c i * (change c * scale p B J) := by
  rw [mul_assoc,scale_linear_y,scaledDy,← mul_assoc _ (change c) (scale p B J),
    move_expo c (bracket_y c i) (Commute.sum_left _ _ _ (fun _ _ => head_comm _ _ _))
      (Commute.sum_left _ _ _ (fun _ _ => correction_comm _ _ _)),mul_assoc]

def scaledDx (i : J) := xdeg p B i + (∑ l, smallJump c l (some i) 0) +
  ∑ l, correction c l (some i)

lemma scale_linear_x (i : J) :
    scale p B J * Raw.Dx c i =
      (xdeg p B i + ∑ l, smallJump c l (some i) 0) * scale p B J := by
  simp only [Raw.Dx,xdeg,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,scale_first,
    (scale_diag p _).eq]

lemma scale_Dx (i : J) : scale p B J * Dx c i = scaledDx c i * scale p B J := by
  rw [dx_expand,mul_add,scale_linear_x,scaledDx,add_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,scale_tail,add_mul]

lemma change_Dx (i : J) :
    change c * scale p B J * Raw.Dx c i = scaledDx c i * (change c * scale p B J) := by
  rw [mul_assoc,scale_linear_x,scaledDx,← mul_assoc _ (change c) (scale p B J),
    move_expo c (bracket_x c i) (Commute.sum_left _ _ _ (fun _ _ => head_comm _ _ _))
      (Commute.sum_left _ _ _ (fun _ _ => correction_comm _ _ _)),mul_assoc]


open Cut
variable {t : ℕ} {M : Finset B} {x : Space p (Index B J)}

lemma scale_live (hx : Live (valid t M) x) : Live (valid t M) (scale p B J x) := by
  intro i hi
  change root p ^ mass i * x i = 0
  rw [hx i hi,mul_zero]

lemma field_live (l : B) (v : Option J) (hx : Live (valid t M) x) :
    Live (valid t M) (fieldOp c l v x) := by
  refine maps_live ?_ x hx
  intro z hz y hy
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p z))
  change L (∑' n, wind c l v n) = 0
  rw [L.map_tsum (wind_sum c l v)]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro n
  change wind c l v n (basis p z) y = 0
  simp only [wind,smallJump,jumpMap,ContinuousLinearMap.smul_apply,along_slide,
    WeightedC0.smul_apply,show basis p (slide (p^(n+1)) l v z) y = 0 from
    live_basis p (valid_slide hz l v _) y hy,mul_zero]

lemma potential_live (hx : Live (valid t M) x) : Live (valid t M) (potential c x) := by
  intro i hi
  simp only [potential,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply,
    WeightedC0.neg_apply,WeightedC0.sum_apply,fun l v => field_live c l v hx i hi,
    sum_const_zero,neg_zero]

lemma change_live (hx : Live (valid t M) x) : Live (valid t M) (change c x) := by
  have hpw (n : ℕ) : Live (valid t M) ((potential c ^ n) x) := by
    induction n with
    | zero => rw [pow_zero];exact hx
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact potential_live c ih
  intro i hi
  let L := (WeightedC0.coordCLM i).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) x)
  change L (∑' n, expoTerm (potential c) n) = 0
  rw [L.map_tsum (expoSummable (pot_norm c))]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro n
  change expoTerm (potential c) n x i = 0
  rw [expoTerm,ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,hpw n i hi,mul_zero]

end Gauge
end GpFruit.Raw.Canonical
end
