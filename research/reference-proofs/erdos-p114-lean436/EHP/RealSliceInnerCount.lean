module

public import EHP.FiniteProductPhase
public import EHP.MonicIteratedDerivative
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

noncomputable section

open Polynomial Complex Real Set
open scoped BigOperators

namespace EHP

theorem monic_eval_on_rotated_line (G:ℂ[X]) (hG:G.Monic)
    (ξ:Fin G.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=G.roots)
    (u z:ℂ) (hu:u≠0) :
    G.eval (u*z)=u^G.natDegree*∏ i,(z-u⁻¹*ξ i) := by
  classical
  rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hG,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,
    List.prod_ofFn,Function.comp_apply]
  calc
    _=∏ i,u*(z-u⁻¹*ξ i) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _=_ := by rw [Finset.prod_mul_distrib]; simp

theorem realSlice_iterated_derivative_nonzero (F:ℂ[X]) (hF:F.Monic)
    (u:ℂ) (hu:u≠0) (h:ℝ) (k:ℕ) (hk:k≤F.natDegree)
    (hdir:(u^F.natDegree).im≠0) :
    derivative^[k] (realSlice F u h)≠0 := by
  have hc : (derivative^[k] (realSlice F u h)).coeff (F.natDegree-k)≠0 := by
    rw [coeff_iterate_derivative,Nat.sub_add_cancel hk,nsmul_eq_mul,
      realSlice_top_coeff F hF hu h]
    apply mul_ne_zero
    · exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
    · exact hdir
  exact ne_of_apply_ne (fun P:ℝ[X] => P.coeff (F.natDegree-k)) (by simpa using hc)

/-- The pointwise count on a horizontal segment after source rotation.
Only the finite exceptional directions and heights are excluded. -/
theorem real_slice_inner_root_lower_bound (F G:ℂ[X]) (hF:F.Monic) (hG:G.Monic)
    (k:ℕ) (hk:k≤F.natDegree)
    (L:ℝ) (hderiv:derivative^[k] F=C (L:ℂ)*G)
    (ξ:Fin G.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=G.roots)
    (u:ℂ) (hu:‖u‖=1) (s h:ℝ) (hs:0<s) (hh:0<h)
    (hdir:(u^F.natDegree).im≠0) (hheight:∀ i,(u⁻¹*ξ i).im≠h) :
    (G.natDegree:ℝ)*(2/Real.pi)*Real.arctan (s/h)-(k:ℝ)-
      (∑ i,‖ξ i‖)/s-1-
      (2*(Finset.univ.filter (fun i => h<(u⁻¹*ξ i).im)).card+
        (F.natDegree:ℝ)-(realSlice F u h).roots.toFinset.card) ≤
      (realRootCountIn (realSlice F u h) (Icc (-s) s):ℝ) := by
  classical
  have hu0:u≠0:=norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let P:=derivative^[k] (realSlice F u h)
  have hP:P≠0:=realSlice_iterated_derivative_nonzero F hF u hu0 h k hk hdir
  have heval (x:ℝ) : P.eval x=
      (((L:ℂ)*u^(k+G.natDegree))*∏ i,((x:ℂ)+(h:ℂ)*I-u⁻¹*ξ i)).im := by
    dsimp [P]
    rw [realSlice_iterated_derivative,hderiv,imaginaryPart_eval]
    simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X]
    have harg:u*(x:ℂ)+u*(h:ℂ)*I=u*((x:ℂ)+(h:ℂ)*I):=by ring
    rw [harg,monic_eval_on_rotated_line G hG ξ hξ u _ hu0,pow_add]
    congr 1
    ring
  have hcount:=horizontal_product_real_root_count P hP ((L:ℂ)*u^(k+G.natDegree))
    (fun i => u⁻¹*ξ i) h s hs hh hheight heval
  simp only [Fintype.card_fin,norm_mul,norm_inv,hu,inv_one,one_mul] at hcount
  have hrolle:=real_root_count_middle_lower_bound (realSlice F u h) k F.natDegree
    (realSlice_natDegree_le F u h) hk (-s) s (by linarith)
  have hrolleR : (realRootCountIn P (Icc (-s) s):ℝ)+
      ((realSlice F u h).roots.toFinset.card:ℝ) ≤
      (realRootCountIn (realSlice F u h) (Icc (-s) s):ℝ)+F.natDegree+k := by
    exact_mod_cast hrolle
  linarith only [hcount,hrolleR]

end EHP
