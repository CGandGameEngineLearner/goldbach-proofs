import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

noncomputable section
open WeierstrassCurve NumberField
open scoped Classical
namespace RealSel

open Polynomial Filter

def F (a b x : ℝ) := x^3+a*x+b
def N (a b x : ℝ) := x^4-2*a*x^2-8*b*x+a^2
lemma dominates {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (hp : p.degree < n) :
    ∀ᶠ x in atTop, 0 < x^n + p.eval x := by
  have hm := monic_X_pow_add hp
  have hd : 0 < (X^n+p).degree := by
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow];exact hp),degree_X_pow]
    exact_mod_cast hn
  have h := (tendsto_atTop_of_leadingCoeff_nonneg hd (hm.symm ▸ zero_le_one)).eventually
    (eventually_gt_atTop 0)
  simpa using h

lemma F_pos (a b : ℝ) : ∀ᶠ x in atTop, 0 < F a b x := by
  have h := dominates (n:=3) (p:=C a * X + C b) (by decide) (by compute_degree; norm_num)
  simpa [F,add_assoc] using h

lemma right_nonneg {f : ℝ → ℝ} {r : ℝ} (hf : Continuous f)
    (h : ∀ x : ℝ, r < x → 0 < f x) : 0 ≤ f r := by
  have hc : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
  have hs : closure (Set.Ioi r) ⊆ {x | 0 ≤ f x} :=
    closure_minimal (fun x hx => (h x hx).le) hc
  exact hs (by rw [closure_Ioi];exact Set.self_mem_Ici)

lemma right_root (a b : ℝ) :
    ∃ r, F a b r = 0 ∧ (∀ x, r < x → 0 < F a b x) ∧ 0 ≤ 3*r^2 + a := by
  let s := {x : ℝ | F a b x ≤ 0}
  obtain ⟨x,hx⟩ := (F_pos a (-b)).exists
  have hs : s.Nonempty := ⟨-x,by change F a b (-x) ≤ 0;unfold F at *;nlinarith⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (F_pos a b)
  have hb : BddAbove s := ⟨m,fun y hy => le_of_not_gt fun h => (hm y h.le).not_ge hy⟩
  let r := sSup s
  have hc : Continuous (F a b) := by unfold F;fun_prop
  have hu : F a b r ≤ 0 := (isClosed_le hc continuous_const).csSup_mem hs hb
  have h (y : ℝ) (hy : r < y) : 0 < F a b y := lt_of_not_ge fun hf =>
    hy.not_ge (le_csSup hb hf)
  have he : F a b r = 0 := hu.antisymm (right_nonneg hc h)
  refine ⟨r,he,h,?_⟩
  have hz := right_nonneg (r:=r) (f:=fun z => z^2+z*r+r^2+a) (by fun_prop) (by
    intro y hy
    apply pos_of_mul_pos_right _ (show 0 ≤ y-r by linarith)
    have ht := h y hy
    unfold F at he ht
    nlinarith)
  linarith

lemma high (a b t : ℝ) : ∀ᶠ x in atTop, 0 < N a b x - t * (4 * F a b x) := by
  have h := dominates (n:=4)
    (p:=(C (-2*a) * X^2 - C (8*b) * X + C (a^2)) -
      C (4*t) * (X^3+C a * X+C b)) (by decide) (by compute_degree; norm_num)
  filter_upwards [h] with x hx
  simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_C,eval_X] at hx
  unfold F N;linarith

lemma identity {a b r : ℝ} (hr : F a b r = 0) (x : ℝ) :
    N a b x - r * (4 * F a b x) = ((x-r)^2 - (3*r^2+a))^2 := by
  unfold N F at *
  linear_combination (-4*r-8*x)*hr

lemma over_right {a b r : ℝ} (hr : F a b r = 0) (hp : 0 < 3*r^2+a)
    (h : ∀ x : ℝ, r < x → 0 < F a b x) {t : ℝ} (ht : r ≤ t) :
    ∃ x, r < x ∧ N a b x / (4*F a b x) = t := by
  let x := r + Real.sqrt (3*r^2+a)
  have hx : r < x := lt_add_of_pos_right _ (Real.sqrt_pos.mpr hp)
  have hx' : (x-r)^2 = 3*r^2+a := by rw [show x-r = _ from add_sub_cancel_left _ _,Real.sq_sqrt hp.le]
  let g := fun u => N a b u - t*(4*F a b u)
  have h0 : g x ≤ 0 := by
    have e := identity hr x
    rw [hx',sub_self,zero_pow (by decide : 2 ≠ 0)] at e
    unfold g
    nlinarith [h x hx]
  obtain ⟨y,h1,hy⟩ := ((high a b t).and (eventually_ge_atTop x)).exists
  have hc : Continuous g := by unfold g N F;fun_prop
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc hy hc.continuousOn (Set.mem_Icc.mpr ⟨h0,h1.le⟩)
  have hxz := hx.trans_le hz.1
  exact ⟨z,hxz,(div_eq_iff (mul_pos (by norm_num) (h z hxz)).ne').mpr (sub_eq_zero.mp e)⟩

end RealSel
end
