import Conjectures.EdgePublic.FerroCoolingCyclePowerSums.SignedCycles

/-
The identities trn_net and sg_heat adapt millerice's FDD.TT_net and
FDD.PA_rep in FerroDiffusiveSpinDeficit (e24122372e, Apache-2.0).
The signed action has the same comparison estimate as the ordinary action.
Below the energy cutoff a large signed colour is impossible, and transferring
a unit between ordinary colours is injective in the indicated range.
-/

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable {X C I : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C] [Fintype I]
variable (g : C) (τ : I → Perm X)

def trn (σ : Perm X) : Matrix (X → C) (X → C) ℝ := fun w v =>
  if w ∘ σ = v then phase σ (mask g w) else 0

theorem trn_mul (σ ρ : Perm X) : trn g σ * trn g ρ = trn g (σ * ρ) := by
  ext w v
  simp only [Matrix.mul_apply,trn,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_ite,mul_zero,phase_mul]
  rfl

theorem trn_one : trn g (1 : Perm X) = 1 := by
  ext w v
  simp [trn,phase_id,Matrix.one_apply]

theorem trn_vec (σ : Perm X) (f : (X → C) → ℝ) (w : X → C) :
    (trn g σ *ᵥ f) w = phase σ (mask g w) * f (w ∘ σ) := by
  simp [Matrix.mulVec,dotProduct,trn,ite_mul]

theorem trn_tr (σ : Perm X) : (trn g σ)ᵀ = trn g σ⁻¹ := by
  ext w v
  have h : v ∘ σ = w ↔ w ∘ σ.symm = v :=
    ⟨fun he => by rw [← he]; funext x; simp, fun he => by rw [← he]; funext x; simp⟩
  simp only [transpose_apply,trn,h,Perm.inv_def]
  split_ifs with hw
  · have he := phase_mul σ⁻¹ σ (mask g w)
    rw [inv_mul_cancel,phase_id] at he
    change 1 = _ * phase σ (mask g (w ∘ σ.symm)) at he
    rw [hw] at he
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (phase_abs σ (mask g v)) with h'|h' <;>
      rw [h',Perm.inv_def] at he <;> linarith
  rfl

def sg : Matrix (X → C) (X → C) ℝ :=
  ((Fintype.card I:ℝ)/2) • (1 : Matrix (X → C) (X → C) ℝ) - (1/2:ℝ) • ∑ i, trn g (τ i)

theorem sg_comm (A : Matrix (X → C) (X → C) ℝ) (h : ∀ i, trn g (τ i)*A = A*trn g (τ i)) :
    sg g τ * A = A * sg g τ := by
  simp only [sg,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Finset.sum_mul,Finset.mul_sum,h]

theorem trn_net (n : ℕ) :
    ∑ q : Fin n → I, trn g (FSM.net τ q) = (∑ i, trn g (τ i))^n := by
  induction n with
  | zero =>
    simp only [FSM.net,List.finRange_zero,List.foldl_nil, Fintype.sum_unique,pow_zero,trn_one]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [FSM.snoc, ← trn_mul, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

def wt (β : ℝ) (σ : Perm X) : ℝ :=
  Real.exp (-(Fintype.card I:ℝ)*β/2) * FSM.ww τ (β/2) σ

theorem wt_pos {β : ℝ} (h : 0 ≤ β) (σ : Perm X) : 0 ≤ wt τ β σ := by
  apply mul_nonneg (Real.exp_pos _).le
  unfold FSM.ww FSM.totf
  refine tsum_nonneg fun n => mul_nonneg (by positivity) ?_
  exact sum_nonneg fun _ _ => by dsimp; split_ifs <;> norm_num

theorem wt_tot (β : ℝ) (f : Perm X → ℝ) :
    (∑ σ, wt τ β σ * f σ) =
      Real.exp (-(Fintype.card I:ℝ)*β/2) * FSM.totf τ (β/2) f := by
  rw [FSM.tot_eq, mul_sum]
  exact sum_congr rfl fun i _ => by unfold wt;ring

theorem sg_heat (β : ℝ) (w v : X → C) :
    hk (sg g τ) β w v = ∑ σ, wt τ β σ * trn g σ w v := by
  rw [wt_tot]
  have e : hk (sg g τ) β = Real.exp (-(Fintype.card I:ℝ)*β/2) • hk (∑ i, trn g (τ i)) (-(β/2)) := by
    unfold hk
    have : (-β) • sg g τ = (-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ) +
        (-(-(β/2))) • ∑ i, trn g (τ i) := by rw [sg]; module
    rw [this, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
    have h2 : NormedSpace.exp ((-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ)) =
        Real.exp (-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, smul_mul_assoc, one_mul]
  rw [e, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← (hk_hasSum (∑ i, trn g (τ i)) (-(β/2)) w v).tsum_eq]
  unfold FSM.totf
  refine tsum_congr fun n => ?_
  rw [neg_neg, smul_pow, ← trn_net, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  ring

theorem wt_sum (β : ℝ) : (∑ σ, wt τ β σ) = 1 := by
  have h := wt_tot τ β (fun _ => 1)
  simp only [mul_one,FSM.totf,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at h
  rw [h]
  have e : (fun n : ℕ => (β/2)^n/(n.factorial:ℝ)*(Fintype.card I:ℝ)^n) =
      fun n : ℕ => (β/2*Fintype.card I)^n/(n.factorial:ℝ) := by
    funext n; rw [mul_pow];ring
  have he (x : ℝ) : (∑' n : ℕ, x^n/(n.factorial:ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    simp only [smul_eq_mul];ring
  rw [e,he,← Real.exp_add, show -(Fintype.card I:ℝ)*β/2 + β/2*Fintype.card I = 0 by ring,Real.exp_zero]

def form (σ : Perm X) (f : (X → C) → ℝ) :=
  ∑ w, (phase σ (mask g w) * f (w ∘ σ) - f w)^2

theorem form_nn (σ : Perm X) (f : (X → C) → ℝ) : 0 ≤ form g σ f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem form_id (σ : Perm X) (f : (X → C) → ℝ) :
    form g σ f = 2 * (f ⬝ᵥ f - f ⬝ᵥ (trn g σ *ᵥ f)) := by
  let e : Perm (X → C) := Equiv.arrowCongr σ.symm (Equiv.refl C)
  have he : (∑ w, (phase σ (mask g w) * f (w ∘ σ))^2) = ∑ w, (f w)^2 := by
    refine Eq.trans ?_ (Equiv.sum_comp e fun w => f w ^ 2)
    refine sum_congr rfl fun w _ => ?_
    rw [mul_pow,← sq_abs,phase_abs,one_pow,one_mul]
    rfl
  simp only [form,sub_sq,sum_add_distrib,sum_sub_distrib,he,dotProduct,trn_vec]
  simp only [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem sg_quad (f : (X → C) → ℝ) :
    4 * (f ⬝ᵥ (sg g τ *ᵥ f)) = ∑ i, form g (τ i) f := by
  simp only [sg,sub_mulVec,smul_mulVec,one_mulVec,sum_mulVec,
    dotProduct_sub,dotProduct_smul,dotProduct_sum,smul_eq_mul,form_id,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem sg_psd (f : (X → C) → ℝ) : 0 ≤ f ⬝ᵥ (sg g τ *ᵥ f) := by
  have h : 0 ≤ ∑ i, form g (τ i) f := sum_nonneg fun _ _ => form_nn _ _ _
  rw [← sg_quad] at h
  linarith

theorem sg_tr (hs : ∀ i, ∃ a b, τ i = Equiv.swap a b) : (sg g τ)ᵀ = sg g τ := by
  have h : ∀ i, (trn g (τ i))ᵀ = trn g (τ i) := by
    intro i
    obtain ⟨a,b,he⟩ := hs i
    rw [trn_tr,he,swap_inv]
  simp only [sg,transpose_sub,transpose_smul,transpose_one,transpose_sum,h]
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable {X C I : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C] [Fintype I]
variable (g : C) (τ : I → Perm X)

def allForm (f : (X → C) → ℝ) := ∑ x : X, ∑ y : X, form g (Equiv.swap x y) f

def Comparison (c : ℝ) : Prop :=
  ∀ f : Perm X → ℝ, let D := fun π : Perm X => ∑ σ : Perm X, (f (π * σ) - f σ)^2
  c * (∑ x : X, ∑ y : X, D (Equiv.swap x y)) ≤ ∑ i, D (τ i)

theorem comparison_form {c : ℝ} (h : Comparison τ c)
    (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y) (f : (X → C) → ℝ) :
    c * allForm g f ≤ 4 * (f ⬝ᵥ (sg g τ *ᵥ f)) := by
  let F := fun (w : X → C) (σ : Perm X) => (trn g σ⁻¹ *ᵥ f) w
  let D := fun (w : X → C) (π : Perm X) => ∑ σ, (F w (π * σ)-F w σ)^2
  have h1 : ∀ π : Perm X, π⁻¹ = π → (∑ w, D w π) = (Fintype.card (Perm X):ℝ)*form g π f := by
    intro π hp
    unfold D
    rw [sum_comm]
    have h2 (σ : Perm X) : (∑ w, (F w (π * σ) - F w σ)^2) = form g π f := by
      let e : Perm (X → C) := Equiv.arrowCongr σ (Equiv.refl C)
      refine Eq.trans ?_ (Equiv.sum_comp e fun w => (phase π (mask g w) * f (w ∘ π) - f w)^2)
      refine sum_congr rfl fun w _ => ?_
      unfold F
      rw [show (π * σ)⁻¹ = σ⁻¹ * π⁻¹ by simp,hp,← trn_mul,← Matrix.mulVec_mulVec,trn_vec,trn_vec,trn_vec,
          ← mul_sub,mul_pow,←sq_abs,phase_abs,one_pow,one_mul]
      rfl
    simp only [h2,sum_const,card_univ,nsmul_eq_mul]
  have h3 := sum_le_sum (s:=univ) fun w _ => h (F w)
  change (∑ w, c * ∑ x, ∑ y, D w (Equiv.swap x y)) ≤ ∑ w, ∑ i, D w (τ i) at h3
  rw [← mul_sum,sum_comm,sum_comm (f:=fun w i => D w (τ i))] at h3
  have h4 : ∀ i, (τ i)⁻¹ = τ i := by
    intro i
    obtain ⟨x,y,he⟩ := ht i
    rw [he,swap_inv]
  have hs : ∀ x : X, ∑ w, ∑ y, D w (Equiv.swap x y) =
      (Fintype.card (Perm X):ℝ) * ∑ y, form g (Equiv.swap x y) f := by
    intro x
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun y _ => h1 _ (swap_inv _ _)
  simp only [hs, fun i => h1 (τ i) (h4 i), ← mul_sum] at h3
  rw [mul_left_comm] at h3
  rw [sg_quad]
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem large_compare : ∀ᶠ l : ℕ in Filter.atTop,
    Comparison (FSM.tau (l+3)) (1 / ((l:ℝ)+3)^5) := by
  have h1 : Filter.Tendsto (fun l : ℕ => (l:ℝ)+3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (show (0:ℝ)<4/13 by norm_num)).comp h1
  filter_upwards [h2.eventually (gt_mem_nhds (show (0:ℝ) < 1/60000 by norm_num))] with l hl
  let R := (l:ℝ)+3
  change R^(-(4/13:ℝ)) < 1/60000 at hl
  have hf : 1/2 ≤ 1-30000 * R^(-(4:ℝ)/13) := by rw [neg_div];linarith
  have hr : 2 ≤ R := by unfold R;linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hp : 0 < R := by linarith
  have hs : 2 / R ≤ Real.sin (Real.pi/R) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi/R by positivity)
      (show Real.pi/R ≤ Real.pi/2 by gcongr)
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hg : 8 / R^2 ≤ 1-Real.cos (2*Real.pi/R) := by
    rw [show 2*Real.pi/R=2*(Real.pi/R) by ring,Real.cos_two_mul']
    have h := pow_le_pow_left₀ (by positivity) hs 2
    rw [div_pow] at h
    have : 8 / R^2 = 2*(2^2 / R^2) := by ring
    rw [this];linarith [Real.sin_sq_add_cos_sq (Real.pi/R)]
  intro f D
  have he : 1/R^5 ≤ (1-30000*R^(-(4:ℝ)/13))*(1-Real.cos (2*Real.pi/R))/(((l+3)^3:ℕ):ℝ) := by
    have hV : (((l+3)^3:ℕ):ℝ) = R^3 := by unfold R;push_cast;rfl
    rw [hV]
    calc 1/R^5 ≤ (1/2:ℝ)*(8/R^2)/R^3 := by field_simp;norm_num
         _ ≤ _ := by gcongr
  refine le_trans (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) ?_
  exact FerroPermCmp.perm_comparison_from_word l f

theorem allForm_expand (f : (X → C) → ℝ) :
    allForm g f = ∑ w, ∑ x, ∑ y,
      (phase (Equiv.swap x y) (mask g w) * f (w ∘ Equiv.swap x y) - f w)^2 := by
  unfold allForm form
  rw [sum_comm (s:= (univ : Finset (X → C)))]
  exact sum_congr rfl fun x _ => sum_comm

theorem ghost_energy (n : C → ℕ) (f : (X → C) → ℝ) (hf : ∀ w, f w ≠ 0 → cnt w = n)
    (hg : 2 ≤ n g) : (n g:ℝ)^2 * (f ⬝ᵥ f) ≤ allForm g f := by
  rw [allForm_expand,dotProduct,mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : f w = 0
  · rw [hw,mul_zero,mul_zero]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let S := univ.filter fun x => w x = g
  have hc : S.card = n g := congrFun (hf w hw) g
  calc _ ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, 4*(f w)^2 := by
          have he : ∀ x ∈ S, (∑ _y ∈ S.erase x, 4*(f w)^2) = ((n g - 1:ℕ):ℝ)*(4*(f w)^2) :=
            fun x hx => by rw [sum_const,card_erase_of_mem hx,hc,nsmul_eq_mul]
          rw [sum_congr rfl he]
          rw [sum_const,hc,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
          have hg' : (2:ℝ) ≤ n g := by exact_mod_cast hg
          rw [← sq,← mul_assoc _ 4,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
       _ ≤ _ := by
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
            (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
          refine sum_le_sum fun x hx => ?_
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.erase x))
            (fun _ _ _ => sq_nonneg _))
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hyx,hy⟩ := mem_erase.mp hy
          have hx' := (mem_filter.mp hx).2
          have hy' := (mem_filter.mp hy).2
          have h : w ∘ Equiv.swap x y = w := by
            funext z
            by_cases hz : z=x <;> by_cases ht : z=y <;>
              simp [hz,ht,hx',hy',Equiv.swap_apply_def]
          rw [phase_swap _ _ hyx.symm hx' hy',h]
          exact le_of_eq (by ring)
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable (g z a : Fin (K+1)) (τ : I → Perm X)

theorem up_zero_point {f : FCT.Wd X K → ℝ} (h : FCT.up z a f = 0)
    {w : FCT.Wd X K} {x : X} (hx : w x = z) (ha : z ≠ a) :
    (∑ y ∈ univ.filter (fun y => w y = a), f (w ∘ Equiv.swap x y)) = -f w := by
  have he : (univ.filter fun y => update w x a y = a) =
      insert x (univ.filter fun y => w y = a) := by
    ext y
    by_cases hy : y=x <;> simp [hy]
  have hf : x ∉ univ.filter (fun y => w y = a) := by simp [hx,ha]
  have h1 := congrFun h (update w x a)
  unfold FCT.up at h1
  rw [← sum_filter,he,sum_insert hf,Function.update_idem,←hx,Function.update_eq_self,
      Pi.zero_apply] at h1
  have hu : ∀ y ∈ univ.filter fun y => w y=a,
      update (update w x a) y (w x) = w ∘ Equiv.swap x y := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    have hne : x ≠ y := by rintro rfl; exact hf hy
    funext u
    by_cases hu : u=y
    · subst u; simp
    by_cases hv : u=x
    · subst u; simp [hne,hy']
    simp [hu,hv,Equiv.swap_apply_def]
  rw [sum_congr rfl fun y hy => congrArg f (hu y hy)] at h1
  exact eq_neg_of_add_eq_zero_left (by linarith)

theorem up_energy (hz : z ≠ g) (ha : a ≠ g) (hne : z ≠ a) (n : Fin (K+1) → ℕ)
    (f : FCT.Wd X K → ℝ) (hf : ∀ w, f w ≠ 0 → cnt w = n) (hu : FCT.up z a f = 0) :
    (n z:ℝ)*n a * (f ⬝ᵥ f) ≤ allForm g f := by
  rw [allForm_expand,dotProduct,mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : f w = 0
  · rw [hw,mul_zero,mul_zero]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  let S := univ.filter fun x => w x = z
  let T := univ.filter fun y => w y = a
  have hc : S.card = n z := congrFun (hf w hw) z
  have hd : T.card = n a := congrFun (hf w hw) a
  rw [mul_assoc (n z:ℝ),←hc,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun x hx => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sq_nonneg _))
  have hx' := (mem_filter.mp hx).2
  have h1 := up_zero_point z a hu hx' hne
  change (∑ y ∈ T, _) = _ at h1
  calc _ ≤ ∑ y ∈ T, (f w * f w - 2 * f w * f (w ∘ Equiv.swap x y)) := by
          rw [sum_sub_distrib,← mul_sum (a:=2 * f w),h1,sum_const,hd,nsmul_eq_mul]
          nlinarith [sq_nonneg (f w)]
       _ ≤ _ := by
          refine sum_le_sum fun y hy => ?_
          rw [phase_swap_out g w (hx'.symm ▸ hz) (((mem_filter.mp hy).2).symm ▸ ha),one_mul]
          nlinarith [sq_nonneg (f (w ∘ Equiv.swap x y))]

theorem up_inj (n : Fin (K+1) → ℕ) (f : FCT.Wd X K → ℝ)
    (hf : ∀ w, f w ≠ 0 → cnt w = n) (hu : FCT.up z a f = 0) (hh : n a < n z) : f = 0 := by
  have hm (c : Fin (K+1)) :
      (∑ y, ∑ w : FCT.Wd X K, if w y=c then f w ^ 2 else 0) = (n c:ℝ)*∑ w, f w^2 := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : f w = 0
    · simp [hw]
    rw [← sum_filter,sum_const,nsmul_eq_mul,show (univ.filter fun y => w y=c).card = n c from
      congrFun (hf w hw) c]
  have h := FCT.up_comm z a f
  rw [hu,hm,hm] at h
  simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at h
  by_contra he
  obtain ⟨w,hw⟩ := Function.ne_iff.mp he
  have hq : 0 < ∑ u, f u ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨w,mem_univ _,sq_pos_of_ne_zero hw⟩
  have hp := mul_lt_mul_of_pos_right (show (n a:ℝ) < n z by exact_mod_cast hh) hq
  linarith [show 0 ≤ ∑ u, (FCT.up a z f u)^2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem trn_comm (σ : Perm X) (A : Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ)
    (hi : FCT.Inv σ A) (hp : ∀ w v, A w v ≠ 0 → mask g w = mask g v) :
    trn g σ * A = A * trn g σ := by
  ext w v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [trn,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_eq_single (v ∘ σ.symm)]
  · have hv : (v ∘ σ.symm) ∘ σ = v := by funext x; simp
    have he := hi w (v ∘ σ.symm)
    rw [show (v ∘ σ.symm) ∘ σ = v from hv] at he
    rw [he,ite_eq_left hv]
    by_cases h : A w (v ∘ σ.symm) = 0
    · simp [h]
    rw [hp _ _ h,mul_comm]
  · intro u _ hu
    rw [ite_eq_right,mul_zero]
    rintro rfl
    exact hu (by funext x; simp)
  simp

theorem sg_up (hz : z ≠ g) (ha : a ≠ g) :
    sg g τ * FCT.UM z a = FCT.UM z a * sg g τ := by
  refine sg_comm _ _ _ fun i => trn_comm _ _ _ (FCT.UM_inv z a (τ i)) ?_
  intro w v h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have h' : w x=a ∧ update w x z=v := by by_contra h';exact hx (ite_eq_right h')
  rw [← h'.2]
  funext y
  by_cases hy : y=x <;> simp [mask,hy,h'.1,hz,ha]

def sector (X : Type) [Fintype X] [DecidableEq X] (n : Fin (K+1) → ℕ) :
    Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ := FCT.Pc (fun w => cnt w = n)

theorem sg_sector (n : Fin (K+1) → ℕ) : sg g τ * sector X n = sector X n * sg g τ := by
  refine sg_comm _ _ _ fun i => trn_comm _ _ _ (FCT.Pc_inv _ (τ i)
    (fun w => by rw [cnt_reindex])) ?_
  intro w v h
  by_cases he : w = v
  · rw [he]
  exact False.elim (h (diagonal_apply_ne _ he))

theorem cnt_update (w : FCT.Wd X K) (x : X) (c : Fin (K+1)) :
    cnt (update w x z) c + (if w x = c then 1 else 0) =
    cnt w c + (if z = c then 1 else 0) := by
  have aux (v : FCT.Wd X K) : cnt v c = ∑ y, if v y = c then 1 else 0 := by
    simp [cnt,←sum_filter]
  rw [aux,aux,←add_sum_erase _ _ (mem_univ x),←add_sum_erase _ (fun y => if w y=c then 1 else 0) (mem_univ x)]
  have e : ∀ y ∈ univ.erase x, (if update w x z y=c then 1 else 0) = (if w y=c then 1 else 0) :=
    fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]
  rw [sum_congr rfl e]
  simp only [Function.update_self]
  omega

def Step (n n' : Fin (K+1) → ℕ) := ∀ c,
   n' c + (if z = c then 1 else 0) = n c + (if a = c then 1 else 0)

theorem up_support {n n' : Fin (K+1) → ℕ} (hs : Step z a n n')
    (f : FCT.Wd X K → ℝ) (hf : ∀ w, f w ≠ 0 → cnt w = n) :
    ∀ w, FCT.up z a f w ≠ 0 → cnt w = n' := by
  intro w hw
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hw
  by_cases h : w x = a
  · rw [ite_eq_left h] at hx
    funext c
    have he := cnt_update z w x c
    rw [h,hf _ hx] at he
    exact Nat.add_right_cancel (he.symm.trans (hs c).symm)
  exact (hx (ite_eq_right h)).elim
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}

section abstract
variable {Y : Type} [DecidableEq Y] [Fintype Y] [Nonempty Y]
variable {A P : Matrix Y Y ℝ} {W : ℕ → Matrix Y Y ℝ} {N : ℕ} {levellow : ℝ}

theorem tr_filter (hA : Aᵀ = A) (hp : Pᵀ = P) (hp2 : P*P=P) (t : ℝ) :
    trace (P*hk A t) ≤ trace (hk A t) := by
  have h := FCT.tr_nonneg A hA (1-P) (by rw [transpose_sub,transpose_one,hp])
    (by rw [sub_mul,one_mul,mul_sub,mul_one,hp2,sub_self,sub_zero]) t
  rw [sub_mul,one_mul,trace_sub] at h
  exact sub_nonneg.mp h

theorem two_proj {T : Matrix Y Y ℝ} (hp : Pᵀ=P) (hp2 : P*P=P) (ht : Tᵀ=T)
    (ht2 : T*T=T) (hc : P*T=T*P) : (P*T)ᵀ=P*T ∧ (P*T)*(P*T)=P*T := by
  constructor
  · rw [transpose_mul,hp,ht,hc]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc T,←hc, Matrix.mul_assoc _ T,ht2,←Matrix.mul_assoc,hp2]

theorem cut_est (hA : Aᵀ = A) (hp : Pᵀ = P) (hp2 : P*P=P) (hc : A*P=P*A)
    (hw : FCT.Win A levellow W N) (hl : 0 < levellow) {β : ℝ} (hβ : 0 ≤ β) :
    trace (P*W 0*hk A β) ≤ trace (P*hk A β) ∧
    trace (P*hk A β) ≤ trace (P*W 0*hk A β) + Real.exp (-(β/2)*levellow) * trace (hk A (β/2)) := by
  have hn : 0 ∈ range N := mem_range.mpr (by
    by_contra! h
    have h0 := hw.one
    rw [show N = 0 by omega,range_zero,sum_empty] at h0
    exact zero_ne_one h0)
  let Q := fun j => P * W j
  have pq (j : ℕ) : (Q j)ᵀ=Q j ∧ Q j*Q j=Q j :=
    two_proj hp hp2 (hw.tr j) (hw.sq j) (hw.comm P hc.symm j)
  have hnq (j : ℕ) (t : ℝ) : 0 ≤ trace (Q j * hk A t) :=
    FCT.tr_nonneg _ hA _ (pq j).1 (pq j).2 t
  have hsum (t : ℝ) : trace (P*hk A t) = ∑ j ∈ range N, trace (Q j*hk A t) := by
    rw [← trace_sum,← Finset.sum_mul]
    unfold Q
    rw [← Finset.mul_sum,hw.one,mul_one]
  rw [hsum]
  refine ⟨single_le_sum (fun j _ => hnq j _) hn,?_⟩
  rw [← add_sum_erase _ _ hn]
  apply add_le_add_right
  have hs : (∑ j ∈ (range N).erase 0, trace (Q j*hk A (β/2))) ≤ trace (hk A (β/2)) := by
    refine le_trans ?_ (tr_filter hA hp hp2 _)
    rw [hsum]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => hnq i _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  let B := hk A (β/2) * P
  have hb : ∀ x : Y → ℝ, 0 ≤ x ⬝ᵥ (B *ᵥ x) := by
    intro x
    have he : B = (hk A (β/4) * P)*(hk A (β/4) * P)ᵀ := by
      unfold B
      rw [transpose_mul,hp,hk_transpose _ hA,Matrix.mul_assoc,
          ← Matrix.mul_assoc P,hp2,← FCT.hk_inter _ _ _ hc,
          ← Matrix.mul_assoc,← hk_plus,show β/4+β/4=β/2 by ring]
    rw [he,FCT.quad_tr]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have h := hw.dec B hb j (β/2) (by positivity)
  have e : B * (W j * hk A (β/2)) = hk A (β/2) * (Q j * hk A (β/2)) := by
    unfold B Q; simp only [Matrix.mul_assoc]
  rw [e,trace_mul_comm (hk A (β/2)),Matrix.mul_assoc (Q j),← hk_plus,add_halves] at h
  have e' : trace (B * W j) = trace (Q j*hk A (β/2)) := by
    unfold B Q; rw [Matrix.mul_assoc,trace_mul_comm]
  rw [e'] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnq _ _))
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_mem_erase hj)
  exact mul_le_mul_of_nonpos_left (le_mul_of_one_le_left hl.le hj') (by linarith)

end abstract

variable {g z a : Fin (K+1)} {τ : I → Perm X}
variable {W : ℕ → Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ} {N D : ℕ} {c : ℝ}
variable (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
variable (hcomp : Comparison τ c) (hc : 0 < c)
variable (hw : FCT.Win (sg g τ) (c * (D:ℝ)^2 / 4) W N)
def low (g : Fin (K+1)) (τ : I → Perm X)
    (W : ℕ → Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ) (β : ℝ) (n : Fin (K+1) → ℕ) :=
  trace (sector X n * W 0 * hk (sg g τ) β)

theorem dp_pos {Y : Type} [Fintype Y] {f : Y → ℝ} (hf : f ≠ 0) : 0 < f ⬝ᵥ f :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hf))

include ht hcomp hc in
theorem no_bad {κ : ℝ} (f : FCT.Wd X K → ℝ) (hf : f ≠ 0)
    (he : sg g τ *ᵥ f = κ • f) (hk : κ < c * (D:ℝ)^2 / 4) :
    ¬ (D:ℝ)^2 * (f ⬝ᵥ f) ≤ allForm g f := by
  intro h
  have h1 := (mul_le_mul_of_nonneg_left h hc.le).trans (comparison_form g τ hcomp ht f)
  rw [he,dotProduct_smul,smul_eq_mul] at h1
  have h2 : 0 < f ⬝ᵥ f := dp_pos hf
  linarith [mul_lt_mul_of_pos_right hk h2]

include ht hcomp hc hw in
theorem ghost_zero (hD : 2 ≤ D) (n : Fin (K+1) → ℕ) (hg : D ≤ n g) (β : ℝ) :
    low g τ W β n = 0 := by
  let P := sector X n
  have hp : sg g τ * P = P * sg g τ := sg_sector _ _ _
  have hz : P * W 0 = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    by_contra h
    let f := (P * W 0) *ᵥ Pi.single i 1
    have hwf : W 0 *ᵥ f = f := by
      unfold f
      rw [mulVec_mulVec,← Matrix.mul_assoc,← hw.comm P hp.symm,Matrix.mul_assoc,hw.sq]
    have hpf : P *ᵥ f = f := by
      unfold f
      rw [mulVec_mulVec,← Matrix.mul_assoc, show P*P=P from FCT.Pc_sq _]
    obtain ⟨y,κ,hy,he,hk,_,hs⟩ := hw.eig 0 (by simp) 0 f hwf (by simp) h
    simp only [Nat.cast_zero,zero_add,one_mul] at hk
    have hm : ∀ w, y w ≠ 0 → cnt w = n := (FCT.Pc_vec _ _).mp (hs P hp.symm hpf)
    exact no_bad ht hcomp hc _ hy he hk ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hg) 2) (dp_pos hy).le).trans
      (ghost_energy g n y hm (hD.trans hg)))
  unfold low
  rw [show sector X n * W 0 = 0 from hz,zero_mul,trace_zero]

include ht hcomp hc hw in
theorem low_mono (hz : z ≠ g) (ha : a ≠ g) (hne : z ≠ a)
    {n n' : Fin (K+1) → ℕ} (hs : Step z a n n') (hD : D ≤ n z) (β : ℝ) :
    low g τ W β n ≤ low g τ W β n' := by
  let P := sector X n
  let T := sector X n'
  let A := sg g τ
  let U := FCT.UM (X:=X) z a
  have hp : A*P=P*A := sg_sector _ _ _
  have hq : A*T=T*A := sg_sector _ _ _
  have ha' : Aᵀ=A := sg_tr _ _ ht
  have hu : A*U=U*A := sg_up g z a τ hz ha
  have huw : A*W 0=W 0*A := hw.comm A rfl 0
  have h1 := two_proj (show Pᵀ=P from FCT.Pc_tr _) (FCT.Pc_sq _) (hw.tr 0) (hw.sq 0) (hw.comm P hp.symm 0)
  have h2 := two_proj (show Tᵀ=T from FCT.Pc_tr _) (FCT.Pc_sq _) (hw.tr 0) (hw.sq 0) (hw.comm T hq.symm 0)
  refine FCT.tr_proj A Uᵀ (P * W 0) (T * W 0) ha' ?_ ?_ ?_ h1.1 h1.2 h2.1 h2.2 ?_ β
  · have h := congrArg Matrix.transpose hu
    rw [transpose_mul,transpose_mul,ha'] at h
    exact h.symm
  · rw [←Matrix.mul_assoc,hp,Matrix.mul_assoc,huw,←Matrix.mul_assoc]
  · rw [←Matrix.mul_assoc,hq,Matrix.mul_assoc,huw,←Matrix.mul_assoc]
  intro f hf h0
  rw [transpose_transpose] at h0
  have hwf : W 0 *ᵥ f = f := by
    conv_lhs => rw [← hf]
    rw [mulVec_mulVec,← Matrix.mul_assoc,← hw.comm P hp.symm,Matrix.mul_assoc,hw.sq,hf]
  have hpf : P *ᵥ f = f := by rw [← mulVec_mulVec,hwf] at hf;exact hf
  have hnf := (FCT.Pc_vec _ _).mp hpf
  have huf : U *ᵥ f = 0 := by
    have htu : T *ᵥ (U *ᵥ f) = U *ᵥ f := by
      unfold U
      rw [FCT.UM_vec]
      exact (FCT.Pc_vec _ _).mpr (up_support z a hs f hnf)
    rw [← mulVec_mulVec, mulVec_mulVec f (W 0),← hw.comm U hu.symm,←mulVec_mulVec,hwf,htu] at h0
    exact h0
  by_cases hlt : n a < n z
  · unfold U at huf
    rw [FCT.UM_vec] at huf
    exact up_inj z a n f hnf huf hlt
  by_contra hf'
  obtain ⟨y,κ,hy,he,hk,hyu,hyp⟩ := hw.eig U hu.symm 0 f hwf huf hf'
  simp only [Nat.cast_zero,zero_add,one_mul] at hk
  unfold U at hyu
  rw [FCT.UM_vec] at hyu
  have hny := (FCT.Pc_vec _ _).mp (hyp P hp.symm hpf)
  refine no_bad ht hcomp hc _ hy he hk (le_trans ?_ (up_energy g z a hz ha hne n y hny hyu))
  rw [sq]
  have h' := (dp_pos hy).le
  gcongr
  omega
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}

def trc (g : Fin (K+1)) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) : ℝ :=
  trace (sector X n * hk (sg g τ) β)

theorem trc_nn (g : Fin (K+1)) (τ : I → Perm X) (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
    (β : ℝ) (n : Fin (K+1) → ℕ) : 0 ≤ trc g τ β n :=
  FCT.tr_nonneg _ (sg_tr g τ ht) _ (FCT.Pc_tr _) (FCT.Pc_sq _) _

theorem transfer {g : Fin (K+1)} {D : ℕ} {L : (Fin (K+1) → ℕ) → ℝ}
    (h : ∀ {z a : Fin (K+1)}, z ≠ g → a ≠ g → z ≠ a → ∀ {n n'}, Step z a n n' → D ≤ n z → L n ≤ L n')
    {n m : Fin (K+1) → ℕ} (he : ∑ c, n c = ∑ c, m c) (hg : n g = m g)
    (hd : ∀ c, m c < n c → D ≤ m c) : L n ≤ L m := by
  suffices ∀ k, ∀ v : Fin (K+1) → ℕ, ∑ c, v c = ∑ c, m c →
      v g = m g → (∀ c, m c < v c → D ≤ m c) → ∑ c, (v c-m c) = k → L v ≤ L m from
    this _ n he hg hd rfl
  intro k
  induction k with
  | zero =>
    intro v hv _ _ hk
    have hx : ∀ c, v c ≤ m c := fun c => Nat.sub_eq_zero_iff_le.mp
      (sum_eq_zero_iff.mp hk c (mem_univ _))
    have e : v = m := funext fun c =>
      (sum_eq_sum_iff_of_le (fun i _ => hx i)).mp hv c (mem_univ _)
    rw [e]
  | succ k ih =>
    intro v hv vg vd hk
    obtain ⟨z,_,hz'⟩ := exists_ne_zero_of_sum_ne_zero (hk.trans_ne (Nat.succ_ne_zero k))
    have hz : m z < v z := by omega
    have hex : ∃ a, v a < m a := by
      by_contra! hq
      have e := sum_lt_sum (fun i _ => hq i) ⟨z,mem_univ _,hz⟩
      exact e.ne hv.symm
    obtain ⟨a,ha⟩ := hex
    have hzg : z ≠ g := by rintro rfl;omega
    have hag : a ≠ g := by rintro rfl;omega
    have hza : z ≠ a := by rintro rfl;omega
    let u : Fin (K+1) → ℕ := fun c => v c - (if z=c then 1 else 0) + (if a=c then 1 else 0)
    have hs : Step z a v u := by
      intro c
      unfold u
      by_cases hc : z=c
      · subst c; simp [hza.symm]; omega
      simp [hc]
    refine (h hzg hag hza hs ((vd z hz).trans hz.le)).trans (ih u ?_ ?_ ?_ ?_)
    · have e := sum_congr (rfl : (univ : Finset (Fin (K+1)))=univ) fun c _ => hs c
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at e
      omega
    · simpa [u,hzg,hag] using vg
    · intro c hc
      refine vd c ?_
      unfold u at hc
      by_cases h1 : a=c
      · subst c; simp [hza] at hc;omega
      simp only [ite_eq_right h1] at hc;omega
    · have e : ∀ c, (u c - m c) + (if z=c then 1 else 0) = v c - m c := by
        intro c
        unfold u
        by_cases h1 : a=c
        · subst c; simp [hza];omega
        by_cases h2 : z=c
        · subst c; simp [hza.symm];omega
        simp [h1,h2]
      have es := sum_congr (rfl : (univ : Finset (Fin (K+1)))=univ) fun c _ => e c
      simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,hk] at es
      omega

structure Flat (g : Fin (K+1)) (D : ℕ) (E : ℝ) (T : (Fin (K+1) → ℕ) → ℝ) : Prop where
  pos : 2 ≤ D
  err : 0 ≤ E
  nn : ∀ n, 0 ≤ T n
  tail : ∀ n, D ≤ n g → T n ≤ E
  shift : ∀ n m, (∑ c, n c) = ∑ c, m c → n g = m g →
    (∀ c, m c < n c → D ≤ m c) → T n ≤ T m + E

theorem flat_of_heat {g : Fin (K+1)} {D : ℕ} {E c β : ℝ} {τ : I → Perm X}
    (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
    (hcomp : Comparison τ c) (hc : 0 < c) (hb : 0 ≤ β) (hd : 2 ≤ D) (he : 0 ≤ E)
    (htr : Real.exp (-(β/2)*(c*(D:ℝ)^2/4)) * trace (hk (sg g τ) (β/2)) ≤ E) :
    Flat g D E (trc g τ β) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlev : 0 < c*(D:ℝ)^2/4 := by positivity
  obtain ⟨W,N,hw⟩ := FCT.win (sg g τ) (sg_tr _ _ ht) (sg_psd _ _) hlev
  have h0 : ∀ n, low g τ W β n ≤ trc g τ β n ∧ trc g τ β n ≤ low g τ W β n + E := by
    intro n
    have h := cut_est (sg_tr g τ ht) (show (sector X n)ᵀ=sector X n from FCT.Pc_tr _)
      (FCT.Pc_sq _) (sg_sector g τ n) hw hlev hb
    exact ⟨h.1,h.2.trans (add_le_add_right htr _)⟩
  refine ⟨hd,he,trc_nn g τ ht β,?_,?_⟩
  · intro n hn
    have h := (h0 n).2
    rwa [ghost_zero ht hcomp hc hw hd n hn β, zero_add] at h
  intro n m hn hg hd'
  have h : low g τ W β n ≤ low g τ W β m :=
    transfer (g:=g) (D:=D) (L:=low g τ W β)
      (fun {_ _} hz ha hne {_ _} hs hD => low_mono ht hcomp hc hw hz ha hne hs hD β) hn hg hd'
  exact (h0 n).2.trans (add_le_add_left (h.trans (h0 m).1) _)

theorem trc_word (g : Fin (K+1)) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) :
    trc g τ β n =
      ∑ σ, wt τ β σ *
        ∑ w ∈ univ.filter (fun w : FCT.Wd X K => w ∘ σ = w ∧ cnt w = n), phase σ (mask g w) := by
  unfold trc sector
  rw [FCT.Pc_trace]
  simp only [sg_heat,trn,sum_filter,mul_sum,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => ?_
  split_ifs <;> simp_all

theorem trc_plain (g : Fin (K+1)) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) (hg : n g = 0) :
    trc g τ β n = ∑ σ, wt τ β σ * plain σ n := by
  rw [trc_word]
  refine sum_congr rfl fun σ _ => congrArg _ (sum_congr rfl fun w hw => ?_)
  have he := (mem_filter.mp hw).2.2
  have h0 : cnt w g = 0 := by rw [he,hg]
  have h := sgn_empty σ g w ((cnt_zero w g).mp h0)
  simpa [sgn,h0] using h

end Cooling
end
