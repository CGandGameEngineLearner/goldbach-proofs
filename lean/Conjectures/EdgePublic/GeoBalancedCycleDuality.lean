import Mathlib

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 3000000 in
theorem Conjectures.EdgePublic.GeoBalancedCycleDuality : (by
  classical
  exact (let R := fun t : ℝ => (Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ)
∀ n : ℕ, 0 < n → ∀ (w : Fin n → ℂ) (s : Fin n → ℝ), (∀ i, 0 < s i) →
 let v := fun j : Fin 6 => R ((j.val:ℝ)*Real.pi/3)
 let P := {r : ℝ | ∃ (t : ℝ) (a : Fin 6 → Fin n → ℝ), (∀ i j, 0 ≤ a i j) ∧
  (∑ i, ∑ j, (a i j:ℂ)*v i) = 0 ∧ (∑ i, ∑ j, s j*a i j) = 1 ∧
  r = ∑ i, ∑ j, a i j*(starRingEnd ℂ (R t*v i)*w j).re}
 let Q := {r : ℝ | ∃ k : ℕ, (k=2 ∨ k=3) ∧ ∃ x : Fin k → Fin n,
  r = ‖∑ j, R (-2*Real.pi*j.val/k)*w (x j)‖/(∑ j, s (x j))}
 ∃ m, IsGreatest P m ∧ IsGreatest Q m)) := by
  classical
  intro R n hn w s hs v P Q
  let _ : NeZero n := ⟨by omega⟩
  have normR (u : ℝ) : ‖R u‖ = 1 := by
    have he : R u = Complex.exp (u * Complex.I) := by
      apply Complex.ext <;> simp [R,-Complex.ofReal_cos,-Complex.ofReal_sin,
        Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    rw [he,Complex.norm_exp_ofReal_mul_I]
  have normv (i) : ‖v i‖ = 1 := normR _
  have negR (u : ℝ) : R (-u) = conj (R u) := by
    simp [R,-Complex.ofReal_cos,-Complex.ofReal_sin]
  have piR (u : ℝ) : R (u + Real.pi) = - R u := by
    simp [R,-Complex.ofReal_cos,-Complex.ofReal_sin,Real.cos_add_pi,Real.sin_add_pi,add_comm]
  have R0 : R 0 = 1 := by simp [R]
  have v0 : v 0 = 1 := by norm_num [v,R0]
  have v1 : v 1 = (1:ℂ)/2 + Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
    norm_num [v,R,-Complex.ofReal_cos,-Complex.ofReal_sin,Real.cos_pi_div_three,Real.sin_pi_div_three]
  have v2 : v 2 = -(1:ℂ)/2 + Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
    norm_num [v,R,-Complex.ofReal_cos,-Complex.ofReal_sin,
      show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring, Real.cos_pi_sub,Real.sin_pi_sub,
      Real.cos_pi_div_three,Real.sin_pi_div_three]
    <;> ring
  have v3 : v 3 = -v 0 := by
    unfold v
    norm_num
    convert piR 0 using 2
    ring
  have v4 : v 4 = -v 1 := by
    unfold v
    norm_num
    convert piR (Real.pi/3) using 2
    ring
  have v5 : v 5 = -v 2 := by
    unfold v
    norm_num
    convert piR (2*Real.pi/3) using 2
    ring
  have tri : (1:ℂ) + v 2 + v 4 = 0 := by rw [v4,v1,v2]; ring
  let q2 := fun i j => ‖w i - w j‖ / (s i + s j)
  let q3 := fun i j k => ‖w i + conj (v 2) * w j + conj (v 4) * w k‖ / (s i + s j + s k)
  have hQ : Q = Set.range (fun p : Fin n × Fin n => q2 p.1 p.2) ∪
      Set.range (fun p : Fin n × Fin n × Fin n => q3 p.1 p.2.1 p.2.2) := by
    let f := fun {k : ℕ} (x : Fin k → Fin n) =>
      ‖∑ j, R (-2*Real.pi*j.val/k)*w (x j)‖/(∑ j, s (x j))
    have e2 (x : Fin 2 → Fin n) : f x = q2 (x 0) (x 1) := by
      norm_num [f,q2,Fin.sum_univ_succ,R0,show R (-(2*Real.pi)/2) = -1 by rw [show -(2*Real.pi)/2 = -(0 + Real.pi) by ring,negR,piR,R0];simp,
        negR,piR, sub_eq_add_neg]
    have e3 (x : Fin 3 → Fin n) : f x = q3 (x 0) (x 1) (x 2) := by
      have a : R (-(2*Real.pi)/3) = conj (v 2) := by
        rw [show -(2*Real.pi)/3 = -(2*Real.pi/3) by ring, negR]; norm_num [v]
      have b : R (-(2*Real.pi*2)/3) = conj (v 4) := by
        rw [show -(2*Real.pi*2)/3 = -(4*Real.pi/3) by ring, negR]; norm_num [v]
      norm_num [f,q3,Fin.sum_univ_succ,R0,a,b,add_assoc]
    ext r
    constructor
    · rintro ⟨k,hk,x,rfl⟩
      rcases hk with rfl | rfl
      · exact Or.inl ⟨(x 0,x 1),(e2 x).symm⟩
      · exact Or.inr ⟨(x 0,x 1,x 2),(e3 x).symm⟩
    · rintro (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j,k⟩,rfl⟩)
      · exact ⟨2,Or.inl rfl,![i,j],(e2 ![i,j]).symm⟩
      · exact ⟨3,Or.inr rfl,![i,j,k],(e3 ![i,j,k]).symm⟩
  have qfin : Q.Finite := by rw [hQ]; exact (Set.finite_range _).union (Set.finite_range _)
  have qmem (i j) : q2 i j ∈ Q := by rw [hQ]; exact Or.inl ⟨(i,j),rfl⟩
  have tmem (i j k) : q3 i j k ∈ Q := by rw [hQ]; exact Or.inr ⟨(i,j,k),rfl⟩
  obtain ⟨m,hm0,hmax⟩ := qfin.toFinset.exists_max_image id ⟨_,qfin.mem_toFinset.mpr (qmem 0 0)⟩
  have hm : IsGreatest Q m :=
    ⟨qfin.mem_toFinset.mp hm0,fun x hx => hmax x (qfin.mem_toFinset.mpr hx)⟩
  refine ⟨m,⟨?_,?_⟩,hm⟩
  · have achieve (x : Fin 6 → Fin n) (b : Fin 6 → ℝ)
        (hb : ∀ i, 0 ≤ b i) (hbal : ∑ i, (b i:ℂ) * v i = 0)
        (hd : 0 < ∑ i, b i * s (x i)) :
        ‖∑ i, (b i:ℂ) * (conj (v i) * w (x i))‖ / (∑ i, b i * s (x i)) ∈ P := by
      let D := ∑ i, b i * s (x i)
      let U := ∑ i, (b i:ℂ) * (conj (v i) * w (x i))
      let t := U.arg
      have hphase : (conj (R t) * U).re = ‖U‖ := by
        simp [R,t,-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.mul_re,Complex.mul_im]
        linear_combination
          Real.cos U.arg * (Complex.norm_mul_cos_arg U).symm +
          Real.sin U.arg * (Complex.norm_mul_sin_arg U).symm +
          ‖U‖ * Real.sin_sq_add_cos_sq U.arg
      refine ⟨t,fun i j => if j = x i then b i / D else 0,?_,?_,?_,?_⟩
      · intro i j
        dsimp only
        split
        · exact div_nonneg (hb i) hd.le
        · exact le_rfl
      · simp only [apply_ite Complex.ofReal, Complex.ofReal_div,Complex.ofReal_zero,
          ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,div_mul_eq_mul_div,← sum_div,hbal,zero_div]
      · simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,mul_div_assoc',← sum_div]
        rw [show ∑ i, s (x i) * b i = D by unfold D; simp [mul_comm],div_self hd.ne']
      · simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,div_mul_eq_mul_div,← sum_div]
        congr 1
        rw [← hphase]
        unfold U
        rw [mul_sum, Complex.re_sum]
        apply sum_congr rfl
        intro i _
        rw [map_mul,show conj (R t) * ((b i:ℂ) * (conj (v i) * w (x i))) =
          (b i:ℂ) * (conj (R t) * conj (v i) * w (x i)) by ring, Complex.re_ofReal_mul]
    have h := hm.1
    rw [hQ] at h
    rcases h with (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j,k⟩,rfl⟩)
    · have h := achieve ![i,i,i,j,i,i] ![1,0,0,1,0,0]
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_succ,v3])
        (by norm_num [Fin.sum_univ_succ]; exact add_pos (hs i) (hs j))
      simpa [q2,Fin.sum_univ_succ,v0,v3,sub_eq_add_neg] using h
    · have h := achieve ![i,i,j,i,k,i] ![1,0,1,0,1,0]
        (by intro i; fin_cases i <;> norm_num)
        (by simpa [Fin.sum_univ_succ,v0,add_assoc] using tri)
        (by norm_num [Fin.sum_univ_succ]; exact add_pos (hs i) (add_pos (hs j) (hs k)))
      simpa [q3,Fin.sum_univ_succ,v0,add_assoc] using h
  · rintro r ⟨t,a,ha,hbal,hnorm,rfl⟩
    let G := fun i j => (conj (R t * v i) * w j).re - m * s j
    have hx : ∀ i, ∃ j, ∀ k, G i k ≤ G i j := by
      intro i
      obtain ⟨j,_,hj⟩ := exists_max_image univ (G i) univ_nonempty
      exact ⟨j,fun k => hj k (mem_univ _)⟩
    choose x hx using hx
    let g := fun i => G i (x i)
    let b := fun i => ∑ j, a i j
    have hb (i) : 0 ≤ b i := sum_nonneg (fun j _ => ha i j)
    have hpair (i j : Fin 6) (hij : v j = - v i) : g i + g j ≤ 0 := by
      have hq := (div_le_iff₀ (add_pos (hs (x i)) (hs (x j)))).mp (hm.2 (qmem (x i) (x j)))
      have he := Complex.re_le_norm (conj (R t * v i) * (w (x i) - w (x j)))
      rw [norm_mul,Complex.norm_conj,norm_mul,normR,normv,one_mul,one_mul,mul_sub,Complex.sub_re] at he
      unfold g G
      rw [hij,mul_neg,map_neg,neg_mul,Complex.neg_re]
      linarith
    have htri (i j k : Fin 6) (z : ℂ) (hz : ‖z‖ = 1) (hi : v i = z)
        (hj : v j = z * v 2) (hk : v k = z * v 4) : g i + g j + g k ≤ 0 := by
      have hq := (div_le_iff₀ (add_pos (add_pos (hs (x i)) (hs (x j))) (hs (x k)))).mp
        (hm.2 (tmem (x i) (x j) (x k)))
      have he := Complex.re_le_norm (conj (R t * z) *
        (w (x i) + conj (v 2) * w (x j) + conj (v 4) * w (x k)))
      rw [norm_mul,Complex.norm_conj,norm_mul,normR,hz,one_mul,one_mul,mul_add,mul_add,
        Complex.add_re,Complex.add_re] at he
      unfold g G
      rw [hi,hj,hk]
      simp only [map_mul,mul_assoc] at he ⊢
      linarith
    have h03 := hpair 0 3 v3
    have h14 := hpair 1 4 v4
    have h25 := hpair 2 5 v5
    have h024 := htri 0 2 4 1 (by simp) v0 (one_mul _).symm (one_mul _).symm
    have h351 := htri 3 5 1 (-1) (by simp) (by rw [v3,v0]) (by rw [v5,neg_one_mul])
      (by rw [v4,neg_one_mul,neg_neg])
    have hh : (∑ i, (b i : ℂ) * v i) = 0 := by
      simpa only [b, Complex.ofReal_sum,sum_mul] using hbal
    have hre := congrArg Complex.re hh
    have him := congrArg Complex.im hh
    norm_num [Fin.sum_univ_succ,v0,v3,v4,v5,v1,v2,Complex.mul_re,Complex.mul_im] at hre him
    have hdiff : b 1 + b 2 - b 4 - b 5 = 0 := by
      apply (mul_eq_zero.mp (show (b 1 + b 2 - b 4 - b 5) * Real.sqrt 3 = 0 by
        linarith only [him])).resolve_right
      positivity
    have hsum : ∑ i, b i * g i ≤ 0 := by
      norm_num [Fin.sum_univ_succ]
      rcases le_total (b 3) (b 0) with h | h
      · have e1 : b 2 = b 5 + (b 0 - b 3) := by linarith only [hdiff,hre]
        have e2 : b 4 = b 1 + (b 0 - b 3) := by linarith only [hdiff,hre]
        rw [e1,e2]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (hb 3) h03,
          mul_nonpos_of_nonneg_of_nonpos (hb 5) h25,mul_nonpos_of_nonneg_of_nonpos (hb 1) h14,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h024]
      · have e1 : b 5 = b 2 + (b 3 - b 0) := by linarith only [hdiff,hre]
        have e2 : b 1 = b 4 + (b 3 - b 0) := by linarith only [hdiff,hre]
        rw [e1,e2]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (hb 0) h03,
          mul_nonpos_of_nonneg_of_nonpos (hb 2) h25,mul_nonpos_of_nonneg_of_nonpos (hb 4) h14,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h351]
    have hle : (∑ i, ∑ j, a i j * G i j) ≤ 0 := by
      refine le_trans ?_ hsum
      apply sum_le_sum
      intro i _
      unfold b
      rw [sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx i j) (ha i j)
    have hmul (i j) : a i j * (m * s j) = m * (s j * a i j) := by ring
    simp only [G,mul_sub,hmul,sum_sub_distrib,← mul_sum,hnorm,mul_one] at hle
    exact sub_nonpos.mp hle
