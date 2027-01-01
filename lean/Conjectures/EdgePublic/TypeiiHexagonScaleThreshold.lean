import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Filter Topology Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiHexagonScaleThreshold : (by
  classical
  exact (∀ (c : Fin 6 → ℝ) (d : ℝ), (∀ i, 0 < c i) → 0 < d →
  let g := Real.exp ((∑ i, Real.log (c i)) / 6)
  let P := fun z : ℝ × (Fin 6 → ℝ) × (Fin 6 → ℝ) =>
    0 < z.1 ∧ (∑ i, z.2.1 i) = 0 ∧ (∑ i, z.2.2 i) = 0 ∧
    ∃ U : ℝ, 0 < U ∧ ∀ i,
      c i * c (i + 1) * (1 - Real.exp (-z.1)) * Real.exp (-(z.2.1 i)) = U ∧
      d * c i * (1 + Real.exp (-z.1)) * Real.exp (-(z.2.2 i)) = U
  ((∃ z, P z) ↔ d < g) ∧
    ∀ z, P z → z.1 = Real.log ((g + d) / (g - d)) ∧ ∀ y, P y → y = z)) := by
  intro c d hc hd g P
  let L (i : Fin 6) := Real.log (c i)
  let m := (∑ i, L i)/6
  let X (i : Fin 6) := L i + L (i+1) - 2*m
  let Y (i : Fin 6) := L i - m
  have hg : 0 < g := Real.exp_pos _
  have sx : ∑ i, X i = 0 := by
    have e : ∑ i, L (i+1) = ∑ i, L i := Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) L
    simp [X,m,sum_sub_distrib,sum_add_distrib,e]
    ring
  have sy : ∑ i, Y i = 0 := by
    simp [Y,m,sum_sub_distrib]
    ring
  have ax (i) : c i * c (i+1) * Real.exp (-X i) = g*g := by
    rw [show -X i = m+m-L i-L (i+1) by unfold X; ring, Real.exp_sub, Real.exp_sub,
      Real.exp_add,show Real.exp (L i) = c i from Real.exp_log (hc i),
      show Real.exp (L (i+1)) = c (i+1) from Real.exp_log (hc _)]
    change c i * c (i+1) * (g*g/c i/c (i+1)) = _
    field_simp [(hc i).ne',(hc (i+1)).ne']
  have ay (i) : c i * Real.exp (-Y i) = g := by
    rw [show -Y i = m-L i by unfold Y; ring,Real.exp_sub,
      show Real.exp (L i) = c i from Real.exp_log (hc i)]
    exact mul_div_cancel₀ _ (hc i).ne'
  let r := Real.log ((g+d)/(g-d))
  have uniq (f x y : Fin 6 → ℝ) (u v : ℝ) (hv : 0 < v)
      (h₁ : ∑ i, x i = 0) (h₂ : ∑ i, y i = 0)
      (a : ∀ i, f i * Real.exp (-x i) = u)
      (b : ∀ i, f i * Real.exp (-y i) = v) : x = y ∧ u = v := by
    have e (i) : y i - x i = Real.log (u/v) := by
      have hh : u = v * Real.exp (y i - x i) := by
        rw [← b i,mul_assoc,← Real.exp_add,show -y i + (y i - x i) = -x i by ring,a]
      rw [hh,mul_div_cancel_left₀ _ hv.ne',Real.log_exp]
    have eq : Real.log (u/v) = 0 := by
      have s := sum_congr (s₁:=univ) rfl (fun i _ => e i)
      simp only [sum_sub_distrib,h₁,h₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at s
      linarith
    have xy : x = y := funext fun i => (sub_eq_zero.mp ((e i).trans eq)).symm
    exact ⟨xy,by rw [← a 0,xy,b]⟩
  have only (z) (hz : P z) : d < g ∧ z = (r,X,Y) := by
    obtain ⟨ht,hx,hy,U,_,hu⟩ := hz
    let q := Real.exp (-z.1)
    have qp : 0 < q := Real.exp_pos _
    have qm : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    obtain ⟨xf,hU⟩ := uniq _ _ _ _ (g*g*(1-q)) (by positivity) hx sx
      (fun i => (hu i).1) (fun i => by rw [mul_right_comm,ax])
    obtain ⟨yf,hV⟩ := uniq _ _ _ _ (d*g*(1+q)) (by positivity) hy sy
      (fun i => (hu i).2) (fun i => by rw [mul_right_comm,mul_assoc d (c i) (Real.exp (-Y i)),ay])
    have key : g-d = (g+d)*q := by
      apply mul_left_cancel₀ hg.ne'
      linarith only [hU,hV]
    have dg : d < g := sub_pos.mp (by rw [key];positivity)
    have er : z.1 = r := by
      have s : (g+d)/(g-d) = Real.exp z.1 := by
        rw [key,show q = (Real.exp z.1)⁻¹ from Real.exp_neg _]
        field_simp
      unfold r
      rw [s,Real.log_exp]
    exact ⟨dg,Prod.ext er (Prod.ext xf yf)⟩
  refine ⟨⟨fun ⟨z,h⟩ => (only z h).1, fun h => ?_⟩,
    fun z h => ⟨congrArg Prod.fst (only z h).2,fun y hy => (only y hy).2.trans (only z h).2.symm⟩⟩
  have rp : 0 < r := Real.log_pos ((one_lt_div (sub_pos.mpr h)).mpr (by linarith))
  let q := Real.exp (-r)
  have qe : q = (g-d)/(g+d) := by
    unfold q r
    rw [Real.exp_neg,Real.exp_log (div_pos (by positivity) (sub_pos.mpr h)),inv_div]
  have eq : g*g*(1-q) = d*g*(1+q) := by
    rw [qe]
    field_simp
    ring
  refine ⟨(r,X,Y),rp,sx,sy,d*g*(1+q),by unfold q; positivity,fun i => ⟨?_,?_⟩⟩
  · change c i * c (i+1) * (1-q) * Real.exp (-X i) = _
    rw [mul_right_comm,ax,eq]
  · change d * c i * (1+q) * Real.exp (-Y i) = _
    rw [mul_right_comm,mul_assoc d (c i) (Real.exp (-Y i)),ay]
