import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusExtend
namespace LiuGlobalTransfer.Extension
open ICv RadA Polynomial
set_option maxHeartbeats 5000000
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field E]

theorem coordCurve (w : I → ℤ) (x : G I E) (h : depth w 1 x) (i j : I) :
    ∃ p : E[X], p.eval 0 = (1 : TMA.M I E) i j ∧ ∀ s : Eˣ,
      p.eval s.val = (diag w s * x * (diag w s)⁻¹).val i j := by
  let n := (w i - w j).toNat
  refine ⟨C ((1 : TMA.M I E) i j) + X^n * C (dif x i j),?_,?_⟩
  · rw [eval_add,eval_C,eval_mul,eval_pow,eval_X,eval_C]
    by_cases hn : n = 0
    · rw [h i j (by unfold n at hn;omega),mul_zero,add_zero]
    · rw [zero_pow hn,zero_mul,add_zero]
  intro s
  rw [eval_add,eval_C,eval_mul,eval_pow,eval_X,eval_C]
  have t := twistDeg (x := x) (y := diag w s) (w := w) (s := s) rfl i j
  rw [dif,Matrix.sub_apply] at t
  by_cases l : w i - w j < (1:ℤ)
  · rw [h i j l,mul_zero,add_zero]
    rw [h i j l,mul_zero] at t
    exact (sub_eq_zero.mp t).symm
  have hn : w i - w j = (n:ℤ) := by unfold n;omega
  rw [hn,zpow_natCast,Units.val_pow_eq_pow_val] at t
  rw [←t,add_sub_cancel]

theorem polyCurve (w : I → ℤ) (x : G I E) (h : depth w 1 x)
    (f : MvPolynomial (Z I) ℤ) :
    ∃ p : E[X], p.eval 0 = ev (1 : G I E) f ∧ ∀ s : Eˣ,
      p.eval s.val = ev (diag w s * x * (diag w s)⁻¹) f := by
  have hc (z : Z I) : ∃ p : E[X], p.eval 0 = coord (1 : G I E) z ∧ ∀ s : Eˣ,
      p.eval s.val = coord (diag w s * x * (diag w s)⁻¹) z := by
    rcases z with ⟨b,i,j⟩
    cases b
    · obtain ⟨p,hp,hq⟩ := coordCurve w x⁻¹ (h.inv (by decide)) i j
      refine ⟨p,hp,fun s => ?_⟩
      change _ = ((diag w s * x * (diag w s)⁻¹)⁻¹).val i j
      simp [hq,mul_assoc]
    · exact coordCurve w x h i j
  unfold ev
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by rw [eval_C,MvPolynomial.eval₂_C];rfl,fun _ => by rw [eval_C,MvPolynomial.eval₂_C];rfl⟩
  | add f g hf hg =>
    obtain ⟨p,hp,hp'⟩ := hf
    obtain ⟨q,hq,hq'⟩ := hg
    exact ⟨p+q,by simp [hp,hq],fun s => by simp [hp',hq']⟩
  | mul_X f i hf =>
    obtain ⟨p,hp,hp'⟩ := hf
    obtain ⟨q,hq,hq'⟩ := hc i
    exact ⟨p*q,by simp [hp,hq],fun s => by simp [hp',hq']⟩

theorem depthMap [Infinite E] (w : I → ℤ) (v : J → ℤ)
    {A : Subgroup (G I E)} {D : Subgroup (G J E)} (t : A ≃* D) (f : Pol I J)
    (hf : ∀ x, coord (t x).val = applyP f x.val)
    (ht : ∀ s : Eˣ, ∃ a : A, a.val = diag w s ∧ (t a).val = diag v s)
    (x : A) (h : depth w 1 x.val) : depth v 1 (t x).val := by
  intro i j l
  obtain ⟨p,hp,hp'⟩ := polyCurve w x.val h (f (true,i,j))
  let c := (1 : TMA.M J E) i j
  have h0 : p.eval 0 = c := by
    rw [hp]
    change applyP f (1 : A).val (true,i,j) = _
    rw [←hf,map_one]
    rfl
  let n := (v j - v i).toNat
  have hn : v i - v j = -(n:ℤ) := by unfold n;omega
  have eq : X^n * (p - C c) = C (dif (t x).val i j) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : E))).mono
    intro z hz
    let s : Eˣ := Units.mk0 z hz.2
    change s.val ∈ _
    obtain ⟨a,ha,hta⟩ := ht s
    rw [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_X,eval_sub,eval_C,eval_C,hp',←ha]
    change s.val^n * (applyP f (a*x*a⁻¹).val (true,i,j) - c) = _
    rw [←hf,map_mul,map_mul,map_inv]
    change s.val^n * dif ((t a).val * (t x).val * (t a).val⁻¹) i j = _
    rw [twistDeg (w := v) (s := s) (y := (t a).val) (congrArg (fun z : G J E => z.val) hta),hn,zpow_neg,zpow_natCast,←mul_assoc,
      ←Units.val_pow_eq_pow_val,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]
  have ez := congrArg (Polynomial.eval 0) eq
  rw [eval_mul,eval_sub,eval_C,eval_C,h0,sub_self,mul_zero] at ez
  exact ez.symm
#print axioms depthMap
end LiuGlobalTransfer.Extension
