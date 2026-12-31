import Mathlib
import Conjectures.EdgePublic.FerroCoolingCyclePowerSums

/-
Extend the signed colour method of FerroCoolingCyclePowerSums to an
arbitrary fixed set of auxiliary colours. We use a product of signs on
the auxiliary colours. Its absolute value is one, so the ordinary heat
trace still controls the errors. The transfer argument acts on a pair
of ordinary colours and preserves every auxiliary colour.
-/

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

def signedT {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
    (G : Finset (Fin (K+1))) (τ : I → Equiv.Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) :=
  ∑ σ, wt τ β σ * ∑ w ∈ univ.filter (fun w : X → Fin (K+1) => w ∘ σ = w ∧ cnt w = n),
    ∏ g ∈ G, sgn σ g w

structure MultiFlat (K d : ℕ) (e : ℝ) (T : Finset (Fin (K+1)) → (Fin (K+1) → ℕ) → ℝ) : Prop where
  tail : ∀ G n g, g ∈ G → d ≤ n g → |T G n| ≤ e
  eq : ∀ G n m, (∑ c, n c) = ∑ c, m c → (∀ g ∈ G, n g = m g) →
    (∀ c, n c ≠ m c → d ≤ n c ∧ d ≤ m c) → |T G n - T G m| ≤ e
  mono : ∀ n m, (∑ c, n c) = ∑ c, m c → (∀ c, m c < n c → d ≤ m c) → T ∅ n ≤ T ∅ m + e

end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable {X C I : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C] [Fintype I]
variable (G : Finset C) (τ : I → Perm X)

def phaseG (σ : Perm X) (w : X → C) : ℝ := ∏ g ∈ G, phase σ (mask g w)

omit [DecidableEq C] [Fintype C] in
theorem phaseG_mul (σ τ : Perm X) (w : X → C) :
    phaseG G (σ * τ) w = phaseG G σ w * phaseG G τ (w ∘ σ) := by
  simp only [phaseG,phase_mul,prod_mul_distrib]
  rfl

omit [DecidableEq C] [Fintype C] in
theorem phaseG_abs (σ : Perm X) (w : X → C) : |phaseG G σ w| = 1 := by
  rw [phaseG,Finset.abs_prod]
  exact prod_eq_one fun _ _ => phase_abs _ _

omit [DecidableEq C] [Fintype C] in
theorem phaseG_id (w : X → C) : phaseG G 1 w = 1 :=
  prod_eq_one fun _ _ => phase_id _

omit [Fintype C] in
theorem phaseG_swap {g : C} (hg : g ∈ G) (w : X → C) {x y : X} (h : x ≠ y)
    (hx : w x = g) (hy : w y = g) : phaseG G (Equiv.swap x y) w = -1 := by
  rw [phaseG, prod_eq_single_of_mem g hg,phase_swap _ _ h hx hy]
  intro b _ hb
  exact phase_swap_out _ _ (hx.symm ▸ hb.symm) (hy.symm ▸ hb.symm)

omit [Fintype C] in
theorem phaseG_swap_out (w : X → C) {x y : X}
    (hx : w x ∉ G) (hy : w y ∉ G) : phaseG G (Equiv.swap x y) w = 1 :=
  prod_eq_one fun _b hb => phase_swap_out _ _ (fun h => hx (h.symm ▸ hb)) (fun h => hy (h.symm ▸ hb))

def mg_trn (σ : Perm X) : Matrix (X → C) (X → C) ℝ := fun w v =>
  if w ∘ σ = v then phaseG G σ w else 0

theorem mg_trn_mul (σ ρ : Perm X) : mg_trn G σ * mg_trn G ρ = mg_trn G (σ * ρ) := by
  ext w v
  simp only [Matrix.mul_apply,mg_trn,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_ite,mul_zero,phaseG_mul]
  rfl

omit [Fintype C] in
theorem mg_trn_one : mg_trn G (1 : Perm X) = 1 := by
  ext w v
  simp [mg_trn,phaseG_id,Matrix.one_apply]

theorem mg_trn_vec (σ : Perm X) (f : (X → C) → ℝ) (w : X → C) :
    (mg_trn G σ *ᵥ f) w = phaseG G σ w * f (w ∘ σ) := by
  simp [Matrix.mulVec,dotProduct,mg_trn,ite_mul]

omit [Fintype C] in
theorem mg_trn_tr (σ : Perm X) : (mg_trn G σ)ᵀ = mg_trn G σ⁻¹ := by
  ext w v
  have h : v ∘ σ = w ↔ w ∘ σ.symm = v :=
    ⟨fun he => by rw [← he]; funext x; simp, fun he => by rw [← he]; funext x; simp⟩
  simp only [transpose_apply,mg_trn,h,Perm.inv_def]
  split_ifs with hw
  · have he := phaseG_mul G σ⁻¹ σ w
    rw [inv_mul_cancel,phaseG_id] at he
    change 1 = _ * phaseG G σ (w ∘ σ.symm) at he
    rw [hw] at he
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (phaseG_abs G σ v) with h'|h' <;>
      rw [h',Perm.inv_def] at he <;> linarith
  rfl

def mg_sg : Matrix (X → C) (X → C) ℝ :=
  ((Fintype.card I:ℝ)/2) • (1 : Matrix (X → C) (X → C) ℝ) - (1/2:ℝ) • ∑ i, mg_trn G (τ i)

theorem mg_sg_comm (A : Matrix (X → C) (X → C) ℝ) (h : ∀ i, mg_trn G (τ i)*A = A*mg_trn G (τ i)) :
    mg_sg G τ * A = A * mg_sg G τ := by
  simp only [mg_sg,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Finset.sum_mul,Finset.mul_sum,h]

theorem mg_trn_net (n : ℕ) :
    ∑ q : Fin n → I, mg_trn G (FSM.net τ q) = (∑ i, mg_trn G (τ i))^n := by
  induction n with
  | zero =>
    simp only [FSM.net,List.finRange_zero,List.foldl_nil, Fintype.sum_unique,pow_zero,mg_trn_one]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
    simp only [FSM.snoc, ← mg_trn_mul, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

theorem mg_sg_heat (β : ℝ) (w v : X → C) :
    hk (mg_sg G τ) β w v = ∑ σ, wt τ β σ * mg_trn G σ w v := by
  rw [wt_tot]
  have e : hk (mg_sg G τ) β = Real.exp (-(Fintype.card I:ℝ)*β/2) • hk (∑ i, mg_trn G (τ i)) (-(β/2)) := by
    unfold hk
    have : (-β) • mg_sg G τ = (-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ) +
        (-(-(β/2))) • ∑ i, mg_trn G (τ i) := by rw [mg_sg]; module
    rw [this, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
    have h2 : NormedSpace.exp ((-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ)) =
        Real.exp (-(Fintype.card I:ℝ)*β/2) • (1 : Matrix (X → C) (X → C) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, smul_mul_assoc, one_mul]
  rw [e, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← (hk_hasSum (∑ i, mg_trn G (τ i)) (-(β/2)) w v).tsum_eq]
  unfold FSM.totf
  refine tsum_congr fun n => ?_
  rw [neg_neg, smul_pow, ← mg_trn_net, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  ring

def mg_form (σ : Perm X) (f : (X → C) → ℝ) :=
  ∑ w, (phaseG G σ w * f (w ∘ σ) - f w)^2

omit [DecidableEq C] in
theorem mg_form_nn (σ : Perm X) (f : (X → C) → ℝ) : 0 ≤ mg_form G σ f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mg_form_id (σ : Perm X) (f : (X → C) → ℝ) :
    mg_form G σ f = 2 * (f ⬝ᵥ f - f ⬝ᵥ (mg_trn G σ *ᵥ f)) := by
  let e : Perm (X → C) := Equiv.arrowCongr σ.symm (Equiv.refl C)
  have he : (∑ w, (phaseG G σ w * f (w ∘ σ))^2) = ∑ w, (f w)^2 := by
    refine Eq.trans ?_ (Equiv.sum_comp e fun w => f w ^ 2)
    refine sum_congr rfl fun w _ => ?_
    rw [mul_pow,← sq_abs,phaseG_abs,one_pow,one_mul]
    rfl
  simp only [mg_form,sub_sq,sum_add_distrib,sum_sub_distrib,he,dotProduct,mg_trn_vec]
  simp only [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem mg_sg_quad (f : (X → C) → ℝ) :
    4 * (f ⬝ᵥ (mg_sg G τ *ᵥ f)) = ∑ i, mg_form G (τ i) f := by
  simp only [mg_sg,sub_mulVec,smul_mulVec,one_mulVec,sum_mulVec,
    dotProduct_sub,dotProduct_smul,dotProduct_sum,smul_eq_mul,mg_form_id,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem mg_sg_psd (f : (X → C) → ℝ) : 0 ≤ f ⬝ᵥ (mg_sg G τ *ᵥ f) := by
  have h : 0 ≤ ∑ i, mg_form G (τ i) f := sum_nonneg fun _ _ => mg_form_nn _ _ _
  rw [← mg_sg_quad] at h
  linarith

theorem mg_sg_tr (hs : ∀ i, ∃ a b, τ i = Equiv.swap a b) : (mg_sg G τ)ᵀ = mg_sg G τ := by
  have h : ∀ i, (mg_trn G (τ i))ᵀ = mg_trn G (τ i) := by
    intro i
    obtain ⟨a,b,he⟩ := hs i
    rw [mg_trn_tr,he,swap_inv]
  simp only [mg_sg,transpose_sub,transpose_smul,transpose_one,transpose_sum,h]
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable {X C I : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C] [Fintype I]
variable (G : Finset C) (τ : I → Perm X)

def mg_allForm (f : (X → C) → ℝ) := ∑ x : X, ∑ y : X, mg_form G (Equiv.swap x y) f

theorem mg_comparison_form {c : ℝ} (h : Comparison τ c)
    (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y) (f : (X → C) → ℝ) :
    c * mg_allForm G f ≤ 4 * (f ⬝ᵥ (mg_sg G τ *ᵥ f)) := by
  let F := fun (w : X → C) (σ : Perm X) => (mg_trn G σ⁻¹ *ᵥ f) w
  let D := fun (w : X → C) (π : Perm X) => ∑ σ, (F w (π * σ)-F w σ)^2
  have h1 : ∀ π : Perm X, π⁻¹ = π → (∑ w, D w π) = (Fintype.card (Perm X):ℝ)*mg_form G π f := by
    intro π hp
    unfold D
    rw [sum_comm]
    have h2 (σ : Perm X) : (∑ w, (F w (π * σ) - F w σ)^2) = mg_form G π f := by
      let e : Perm (X → C) := Equiv.arrowCongr σ (Equiv.refl C)
      refine Eq.trans ?_ (Equiv.sum_comp e fun w => (phaseG G π w * f (w ∘ π) - f w)^2)
      refine sum_congr rfl fun w _ => ?_
      unfold F
      rw [show (π * σ)⁻¹ = σ⁻¹ * π⁻¹ by simp,hp,← mg_trn_mul,← Matrix.mulVec_mulVec,mg_trn_vec,mg_trn_vec,mg_trn_vec,
          ← mul_sub,mul_pow,←sq_abs,phaseG_abs,one_pow,one_mul]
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
      (Fintype.card (Perm X):ℝ) * ∑ y, mg_form G (Equiv.swap x y) f := by
    intro x
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun y _ => h1 _ (swap_inv _ _)
  simp only [hs, fun i => h1 (τ i) (h4 i), ← mul_sum] at h3
  rw [mul_left_comm] at h3
  rw [mg_sg_quad]
  exact le_of_mul_le_mul_left h3 (by positivity)

omit [DecidableEq C] in
theorem mg_allForm_expand (f : (X → C) → ℝ) :
    mg_allForm G f = ∑ w, ∑ x, ∑ y,
      (phaseG G (Equiv.swap x y) w * f (w ∘ Equiv.swap x y) - f w)^2 := by
  unfold mg_allForm mg_form
  rw [sum_comm (s:= (univ : Finset (X → C)))]
  exact sum_congr rfl fun x _ => sum_comm

theorem mg_ghost_energy {g : C} (hmem : g ∈ G) (n : C → ℕ) (f : (X → C) → ℝ) (hf : ∀ w, f w ≠ 0 → cnt w = n)
    (hg : 2 ≤ n g) : (n g:ℝ)^2 * (f ⬝ᵥ f) ≤ mg_allForm G f := by
  rw [mg_allForm_expand,dotProduct,mul_sum]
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
          rw [phaseG_swap _ hmem _ hyx.symm hx' hy',h]
          exact le_of_eq (by ring)
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable (G : Finset (Fin (K+1))) (z a : Fin (K+1)) (τ : I → Perm X)

theorem mg_up_energy (hz : z ∉ G) (ha : a ∉ G) (hne : z ≠ a) (n : Fin (K+1) → ℕ)
    (f : FCT.Wd X K → ℝ) (hf : ∀ w, f w ≠ 0 → cnt w = n) (hu : FCT.up z a f = 0) :
    (n z:ℝ)*n a * (f ⬝ᵥ f) ≤ mg_allForm G f := by
  rw [mg_allForm_expand,dotProduct,mul_sum]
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
          rw [phaseG_swap_out G w (hx'.symm ▸ hz) (((mem_filter.mp hy).2).symm ▸ ha),one_mul]
          nlinarith [sq_nonneg (f (w ∘ Equiv.swap x y))]

theorem mg_trn_comm (σ : Perm X) (A : Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ)
    (hi : FCT.Inv σ A) (hp : ∀ w v, A w v ≠ 0 → ∀ g ∈ G, mask g w = mask g v) :
    mg_trn G σ * A = A * mg_trn G σ := by
  ext w v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mg_trn,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_eq_single (v ∘ σ.symm)]
  · have hv : (v ∘ σ.symm) ∘ σ = v := by funext x; simp
    have he := hi w (v ∘ σ.symm)
    rw [show (v ∘ σ.symm) ∘ σ = v from hv] at he
    rw [he,ite_eq_left hv]
    by_cases h : A w (v ∘ σ.symm) = 0
    · simp [h]
    have heq : phaseG G σ w = phaseG G σ (v ∘ σ.symm) :=
      prod_congr rfl fun g hg => congrArg _ (hp _ _ h g hg)
    rw [heq,mul_comm]
  · intro u _ hu
    rw [ite_eq_right,mul_zero]
    rintro rfl
    exact hu (by funext x; simp)
  simp

theorem mg_sg_up (hz : z ∉ G) (ha : a ∉ G) :
    mg_sg G τ * FCT.UM z a = FCT.UM z a * mg_sg G τ := by
  refine mg_sg_comm _ _ _ fun i => mg_trn_comm _ _ _ (FCT.UM_inv z a (τ i)) ?_
  intro w v h g hg
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have h' : w x=a ∧ update w x z=v := by by_contra h';exact hx (ite_eq_right h')
  rw [← h'.2]
  funext y
  have hz' : z ≠ g := fun h => hz (h.symm ▸ hg)
  have ha' : a ≠ g := fun h => ha (h.symm ▸ hg)
  by_cases hy : y=x <;> simp [mask,hy,h'.1,hz',ha']

theorem mg_sg_sector (n : Fin (K+1) → ℕ) : mg_sg G τ * sector X n = sector X n * mg_sg G τ := by
  refine mg_sg_comm _ _ _ fun i => mg_trn_comm _ _ _ (FCT.Pc_inv _ (τ i)
    (fun w => by rw [cnt_reindex])) ?_
  intro w v h g hg
  by_cases he : w = v
  · rw [he]
  exact False.elim (h (diagonal_apply_ne _ he))

end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable {G : Finset (Fin (K+1))} {z a : Fin (K+1)} {τ : I → Perm X}
variable {W : ℕ → Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ} {N D : ℕ} {c : ℝ}
variable (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
variable (hcomp : Comparison τ c) (hc : 0 < c)
variable (hw : FCT.Win (mg_sg G τ) (c * (D:ℝ)^2 / 4) W N)
def mg_low (G : Finset (Fin (K+1))) (τ : I → Perm X)
    (W : ℕ → Matrix (FCT.Wd X K) (FCT.Wd X K) ℝ) (β : ℝ) (n : Fin (K+1) → ℕ) :=
  trace (sector X n * W 0 * hk (mg_sg G τ) β)

include ht hcomp hc in
theorem mg_no_bad {κ : ℝ} (f : FCT.Wd X K → ℝ) (hf : f ≠ 0)
    (he : mg_sg G τ *ᵥ f = κ • f) (hk : κ < c * (D:ℝ)^2 / 4) :
    ¬ (D:ℝ)^2 * (f ⬝ᵥ f) ≤ mg_allForm G f := by
  intro h
  have h1 := (mul_le_mul_of_nonneg_left h hc.le).trans (mg_comparison_form G τ hcomp ht f)
  rw [he,dotProduct_smul,smul_eq_mul] at h1
  have h2 : 0 < f ⬝ᵥ f := dp_pos hf
  linarith [mul_lt_mul_of_pos_right hk h2]

include ht hcomp hc hw in
theorem mg_ghost_zero {g : Fin (K+1)} (hmem : g ∈ G) (hD : 2 ≤ D) (n : Fin (K+1) → ℕ) (hg : D ≤ n g) (β : ℝ) :
    mg_low G τ W β n = 0 := by
  let P := sector X n
  have hp : mg_sg G τ * P = P * mg_sg G τ := mg_sg_sector _ _ _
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
    exact mg_no_bad ht hcomp hc _ hy he hk ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hg) 2) (dp_pos hy).le).trans
      (mg_ghost_energy G hmem n y hm (hD.trans hg)))
  unfold mg_low
  rw [show sector X n * W 0 = 0 from hz,zero_mul,trace_zero]

include ht hcomp hc hw in
theorem mg_low_mono (hz : z ∉ G) (ha : a ∉ G) (hne : z ≠ a)
    {n n' : Fin (K+1) → ℕ} (hs : Step z a n n') (hD : D ≤ n z) (β : ℝ) :
    mg_low G τ W β n ≤ mg_low G τ W β n' := by
  let P := sector X n
  let T := sector X n'
  let A := mg_sg G τ
  let U := FCT.UM (X:=X) z a
  have hp : A*P=P*A := mg_sg_sector _ _ _
  have hq : A*T=T*A := mg_sg_sector _ _ _
  have ha' : Aᵀ=A := mg_sg_tr _ _ ht
  have hu : A*U=U*A := mg_sg_up G z a τ hz ha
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
  refine mg_no_bad ht hcomp hc _ hy he hk (le_trans ?_ (mg_up_energy G z a hz ha hne n y hny hyu))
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

def mg_trc (G : Finset (Fin (K+1))) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) : ℝ :=
  trace (sector X n * hk (mg_sg G τ) β)

theorem mg_trc_nn (G : Finset (Fin (K+1))) (τ : I → Perm X) (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
    (β : ℝ) (n : Fin (K+1) → ℕ) : 0 ≤ mg_trc G τ β n :=
  FCT.tr_nonneg _ (mg_sg_tr G τ ht) _ (FCT.Pc_tr _) (FCT.Pc_sq _) _

theorem mg_transfer {G : Finset (Fin (K+1))} {D : ℕ} {L : (Fin (K+1) → ℕ) → ℝ}
    (h : ∀ {z a : Fin (K+1)}, z ∉ G → a ∉ G → z ≠ a → ∀ {n n'}, Step z a n n' → D ≤ n z → L n ≤ L n')
    {n m : Fin (K+1) → ℕ} (he : ∑ c, n c = ∑ c, m c) (hg : ∀ g ∈ G, n g = m g)
    (hd : ∀ c, m c < n c → D ≤ m c) : L n ≤ L m := by
  suffices ∀ k, ∀ v : Fin (K+1) → ℕ, ∑ c, v c = ∑ c, m c →
      (∀ g ∈ G, v g = m g) → (∀ c, m c < v c → D ≤ m c) → ∑ c, (v c-m c) = k → L v ≤ L m from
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
    have hzg : z ∉ G := fun h => hz.ne (vg z h).symm
    have hag : a ∉ G := fun h => ha.ne (vg a h)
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
    · intro g hg
      have h1 : z ≠ g := fun h => hzg (h.symm ▸ hg)
      have h2 : a ≠ g := fun h => hag (h.symm ▸ hg)
      simpa [u,h1,h2] using vg g hg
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

theorem mg_trc_word (G : Finset (Fin (K+1))) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) :
    mg_trc G τ β n =
      ∑ σ, wt τ β σ *
        ∑ w ∈ univ.filter (fun w : FCT.Wd X K => w ∘ σ = w ∧ cnt w = n), phaseG G σ w := by
  unfold mg_trc sector
  rw [FCT.Pc_trace]
  simp only [mg_sg_heat,mg_trn,sum_filter,mul_sum,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => ?_
  split_ifs <;> simp_all

theorem mg_signed_eq (G : Finset (Fin (K+1))) (τ : I → Perm X) (β : ℝ) (n : Fin (K+1) → ℕ) :
    signedT G τ β n = (∏ g ∈ G, (-1:ℝ)^(n g)) * mg_trc G τ β n := by
  rw [signedT,mg_trc_word,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  simp only [sgn, (mem_filter.mp hw).2.2, prod_mul_distrib, phaseG]

theorem mg_factor_abs (G : Finset (Fin (K+1))) (n : Fin (K+1) → ℕ) :
    |∏ g ∈ G, (-1:ℝ)^(n g)| = 1 := by
  simp [Finset.abs_prod,abs_pow]

end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}

theorem mg_estimate {G : Finset (Fin (K+1))} {D : ℕ} {E c β : ℝ} {τ : I → Perm X}
    (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
    (hcomp : Comparison τ c) (hc : 0 < c) (hb : 0 ≤ β) (hd : 2 ≤ D)
    (htr : Real.exp (-(β/2)*(c*(D:ℝ)^2/4)) * trace (hk (mg_sg G τ) (β/2)) ≤ E) :
    (∀ n g, g ∈ G → D ≤ n g → mg_trc G τ β n ≤ E) ∧
    (∀ n m, (∑ c, n c) = ∑ c, m c → (∀ g ∈ G, n g = m g) →
      (∀ c, m c < n c → D ≤ m c) → mg_trc G τ β n ≤ mg_trc G τ β m + E) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlev : 0 < c*(D:ℝ)^2/4 := by positivity
  obtain ⟨W,N,hw⟩ := FCT.win (mg_sg G τ) (mg_sg_tr _ _ ht) (mg_sg_psd _ _) hlev
  have h0 : ∀ n, mg_low G τ W β n ≤ mg_trc G τ β n ∧ mg_trc G τ β n ≤ mg_low G τ W β n + E := by
    intro n
    have h := cut_est (mg_sg_tr G τ ht) (show (sector X n)ᵀ=sector X n from FCT.Pc_tr _)
      (FCT.Pc_sq _) (mg_sg_sector G τ n) hw hlev hb
    exact ⟨h.1,h.2.trans (add_le_add_right htr _)⟩
  constructor
  · intro n g hmem hn
    have h := (h0 n).2
    rwa [mg_ghost_zero ht hcomp hc hw hmem hd n hn β, zero_add] at h
  intro n m hn hg hd'
  have h : mg_low G τ W β n ≤ mg_low G τ W β m :=
    mg_transfer (G:=G) (D:=D) (L:=mg_low G τ W β)
      (fun {_ _} hz ha hne {_ _} hs hD => mg_low_mono ht hcomp hc hw hz ha hne hs hD β) hn hg hd'
  exact (h0 n).2.trans (add_le_add_left (h.trans (h0 m).1) _)

theorem multi_of_heat {D : ℕ} {E c β : ℝ} {τ : I → Perm X}
    (ht : ∀ i, ∃ x y, τ i = Equiv.swap x y)
    (hcomp : Comparison τ c) (hc : 0 < c) (hb : 0 ≤ β) (hd : 2 ≤ D)
    (htr : ∀ G : Finset (Fin (K+1)),
      Real.exp (-(β/2)*(c*(D:ℝ)^2/4)) * trace (hk (mg_sg G τ) (β/2)) ≤ E) :
    MultiFlat K D E (fun G => signedT G τ β) := by
  have h (G : Finset (Fin (K+1))) := mg_estimate ht hcomp hc hb hd (htr G)
  constructor
  · intro G n g hg hn
    rw [mg_signed_eq,abs_mul,mg_factor_abs,one_mul,abs_of_nonneg (mg_trc_nn G τ ht β n)]
    exact (h G).1 n g hg hn
  · intro G n m he hg hd'
    have e : (∏ g ∈ G, (-1:ℝ)^(n g)) = ∏ g ∈ G, (-1:ℝ)^(m g) :=
      prod_congr rfl fun g hmem => by rw [hg g hmem]
    rw [mg_signed_eq,mg_signed_eq,e,←mul_sub,abs_mul,mg_factor_abs,one_mul,abs_le]
    have h1 := (h G).2 n m he hg (fun c hc => (hd' c hc.ne.symm).2)
    have h2 := (h G).2 m n he.symm (fun g hmem => (hg g hmem).symm)
      (fun c hc => (hd' c hc.ne).1)
    constructor <;> linarith
  · intro n m he hd'
    simp only [mg_signed_eq,prod_empty,one_mul]
    exact (h ∅).2 n m he (by simp) hd'

end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function Matrix FDD
open scoped Classical
variable (K L M : ℕ) [NeZero L] [NeZero M]
open FCT FME FSM

theorem mg_dom_trace (G : Finset (Fin (K+1))) {t : ℝ} (ht : 0 ≤ t) :
    trace (hk (mg_sg G (FSM.tau L)) t) ≤ trace (hk (GW K (FSM.tau L)) t) := by
  change _ ≤ ∑ w, hk (GW K (FSM.tau L)) t w w
  rw [← FCT.tr_rep]
  have hV : (Fintype.card (FSM.Tor L × Fin 3):ℝ) = 3*((L^3:ℕ):ℝ) := by
    rw [Fintype.card_prod,cardT,Fintype.card_fin];push_cast;ring
  have he : -(3:ℝ)*((L^3:ℕ):ℝ)*t/2 = -(Fintype.card (FSM.Tor L × Fin 3):ℝ)*t/2 := by
    rw [hV];ring
  rw [he,←wt_tot]
  simp only [trace,Matrix.diag_apply,mg_sg_heat,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left ?_ (wt_pos _ ht _)
  unfold mg_trn
  split_ifs
  · exact (le_abs_self _).trans_eq (phaseG_abs _ _ _)
  exact le_rfl
end Cooling
end

noncomputable section
namespace Cooling
open Filter Topology Real Matrix FDD

theorem eventual_multi (K : ℕ) (β : ℕ → ℝ) (hp : ∀ l, 0 < β l) (har : Ar β) :
    ∀ᶠ l : ℕ in atTop, MultiFlat K (D l) (E l) (fun G => signedT G (FSM.tau (l+3)) (β l)) := by
  filter_upwards [cell_size K β hp har,big_size K β hp har,large_compare,
    D_lim.eventually (eventually_ge_atTop 2),u_lim.eventually (eventually_ge_atTop 2)]
    with l hsm hbig hc hd hu
  have hs := side_pos l
  have hu1 : 1 ≤ u l := by omega
  have hi : 0 < u l^2 := pow_pos (by omega) _
  have : NeZero (u l^2) := ⟨hi.ne'⟩
  have hm : 2*(u l^2) ≤ l+3 := by
    have he : u l ^ 4 ≤ l+3 := by
      have h := (scale l hu1).1
      unfold side at h
      exact_mod_cast h
    refine le_trans ?_ he
    have h2 : 2 ≤ u l^2 := by nlinarith
    rw [show u l^4 = u l^2*u l^2 by ring]
    exact Nat.mul_le_mul_right _ h2
  have hsm' : (1+3*(K:ℝ)*((l+3:ℕ):ℝ)^3) *
      exp (-((β l / 2) * ((u l^2:ℕ):ℝ)^2 / (18432*(K+1)*((l+3:ℕ):ℝ)^2))) ≤ 1/2 := by
    push_cast;exact hsm
  have hβ := hp l
  refine multi_of_heat FME.tau_sw hc (by positivity) hβ.le hd ?_
  intro G
  have h := (mg_dom_trace K (l+3) G (by positivity : 0 ≤ β l / 2)).trans (all_cells K (l+3) (u l^2) hm (by positivity) hsm')
  push_cast at h
  exact ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans hbig)
end Cooling
end
