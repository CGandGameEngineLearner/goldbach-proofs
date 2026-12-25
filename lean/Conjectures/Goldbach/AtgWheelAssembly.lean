import Mathlib

open Finset Real intervalIntegral
noncomputable section
namespace AtgWheel

def pr (x : ℕ) := if x.Prime then Real.log x else 0
def model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
def err (x : ℕ) := pr x - model x
def wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
def J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
  (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
def r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
def arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
def freq (n x y : ℕ) : ℝ := 2*π*((x:ℝ)+y-n)

lemma expand (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    J n f g t = ∑ x ∈ Icc 3 (n-3), ∑ y ∈ Icc 3 (n-3),
      (f x*g y)*Real.cos (freq n x y*t) := by
  unfold J wave
  rw [sum_mul,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro y _
  have eq : ((f x:ℂ)*Complex.exp (2*Real.pi*Complex.I*x*t)) *
        ((g y:ℂ)*Complex.exp (2*Real.pi*Complex.I*y*t)) *
        Complex.exp (-2*Real.pi*Complex.I*n*t) =
      (↑(f x*g y):ℂ)*Complex.exp (↑(freq n x y*t)*Complex.I) := by
    rw [show (↑(freq n x y*t):ℂ)*Complex.I =
        2*Real.pi*Complex.I*x*t + 2*Real.pi*Complex.I*y*t + -2*Real.pi*Complex.I*n*t by
          unfold freq;push_cast;ring,Complex.exp_add,Complex.exp_add,Complex.ofReal_mul]
    ring
  rw [eq,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

lemma cont (n : ℕ) (f g : ℕ → ℝ) : Continuous (J n f g) := by
  simp_rw [funext (expand n f g)]
  fun_prop

lemma split (n : ℕ) :
    arc n pr pr = arc n model model + 2*arc n model err + arc n err err := by
  have hw (t : ℝ) : wave n pr t = wave n model t + wave n err t := by
    unfold wave err
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by push_cast;ring)
  have eq : J n pr pr = fun t => J n model model t + 2*J n model err t + J n err err t := by
    ext t
    unfold J
    rw [hw]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    ring
  unfold arc
  have a := (cont n model model).intervalIntegrable (r₀ n) (1/4)
    (μ:=MeasureTheory.volume)
  have b := (show Continuous (fun t => 2*J n model err t) from continuous_const.mul
    (cont n model err)).intervalIntegrable (r₀ n) (1/4) (μ:=MeasureTheory.volume)
  have c := (cont n err err).intervalIntegrable (r₀ n) (1/4)
    (μ:=MeasureTheory.volume)
  rw [eq,integral_add (a.add b) c,integral_add a b,integral_const_mul]

lemma nn (x : ℕ) : 0 ≤ pr x := by
  unfold pr
  split
  next h => exact log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma quarter (n : ℕ) (he : Even n)
    (no : ¬∃ x ∈ Icc 3 (n-3), x.Prime ∧ (n-x).Prime) :
    (∫ t in (0:ℝ)..1/4, J n pr pr t) = 0 := by
  simp_rw [expand]
  have u (x y : ℕ) : Continuous fun t => pr x * pr y * Real.cos (freq n x y*t) := by fun_prop
  rw [integral_finsetSum (fun x _ =>
    (continuous_finsetSum _ (fun y _ => u x y)).intervalIntegrable _ _)]
  apply sum_eq_zero
  intro x hx
  rw [integral_finsetSum (fun y _ => (u x y).intervalIntegrable _ _)]
  apply sum_eq_zero
  intro y hy
  by_cases xp : x.Prime
  · by_cases yp : y.Prime
    · have nz : (x:ℝ)+y-n ≠ 0 := by
        intro hz
        have h : x+y=n := by exact_mod_cast (sub_eq_zero.mp hz)
        exact no ⟨x,hx,xp,by rwa [show n-x=y by omega]⟩
      have fq : freq n x y ≠ 0 := mul_ne_zero (by positivity) nz
      have xo := (mem_Icc.mp hx).1
      have yo := (mem_Icc.mp hy).1
      obtain ⟨i,hi⟩ := xp.odd_of_ne_two (by omega)
      obtain ⟨j,hj⟩ := yp.odd_of_ne_two (by omega)
      obtain ⟨k,hk⟩ := he
      have e : freq n x y * (1/4) = ((((i:ℤ)+j+1-k:ℤ):ℝ))*π := by
        unfold freq
        rw [hi,hj,hk]
        push_cast
        ring
      rw [integral_const_mul,integral_comp_mul_left Real.cos fq,integral_cos,e,
        Real.sin_int_mul_pi,mul_zero,Real.sin_zero,sub_zero,smul_zero,mul_zero]
    · simp [pr,yp]
  · simp [pr,xp]

lemma bottom {n : ℕ} (hn : 40003 ≤ n) :
    r₀ n / 2 * (∑ x ∈ Icc 3 (n-3), pr x)^2 ≤ ∫ t in (0:ℝ)..r₀ n, J n pr pr t := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < r₀ n := by unfold r₀;positivity
  let S := Icc 3 (n-3)
  let B := (∑ x ∈ S, pr x)^2 / 2
  have lo (t : ℝ) (ht : t ∈ Set.Icc 0 (r₀ n)) : B ≤ J n pr pr t := by
    have b : B = ∑ x ∈ S, ∑ y ∈ S, (pr x * pr y)*(1/2) := by
      simp only [← sum_mul,← mul_sum,B,sq]
      ring
    rw [b,expand]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    have h : |(x:ℝ)+y-n| ≤ n := by
      have fx : (x:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hx).2.trans (Nat.sub_le _ _)
      have fy : (y:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hy).2.trans (Nat.sub_le _ _)
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y],
        by linarith⟩
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn x) (nn y))
    rw [← Real.cos_pi_div_three,← Real.cos_abs (freq n x y*t)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [freq,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),abs_of_nonneg ht.1]
    calc
      _ ≤ 2*π*(n:ℝ)*r₀ n := by have := ht.1;gcongr;exact ht.2
      _ = _ := by unfold r₀;field_simp;ring
  have a := integral_mono_on (μ:=MeasureTheory.volume) hp.le
    (intervalIntegrable_const (c:=B)) ((cont n pr pr).intervalIntegrable _ _) lo
  rw [integral_const, sub_zero, smul_eq_mul] at a
  exact le_trans (le_of_eq (by unfold B S;ring)) a

lemma heavy (n : ℕ) (hn : 40003 ≤ n)
    (pre : ∀ u ≤ n, ∀ b ∈ range 30, |∑ x ∈ (Icc 3 u).filter (fun x => x % 30=b), err x| ≤
      (n:ℝ)/Real.log n^4) :
    7*(n:ℝ)/10 ≤ ∑ x ∈ Icc 3 (n-3), pr x := by
  let S := Icc 3 (n-3)
  let B : Finset ℕ := {7,11,13,17,19,23,29}
  have cnt : B.card = 7 := by decide
  have ok : ∀ b ∈ B, 3 ≤ b ∧ b < 30 ∧ Nat.Coprime b 30 := by decide
  have big : (40003:ℝ) ≤ n := by exact_mod_cast hn
  have lg : 3 ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < (n:ℝ))).mpr
    calc
      _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul];norm_num
      _ ≤ (3:ℝ)^3 := by gcongr;linarith [Real.exp_one_lt_d9]
      _ ≤ _ := by linarith
  have small : (n:ℝ)/Real.log n^4 ≤ n/81 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact le_trans (by norm_num : (81:ℝ) ≤ 3^4) (by gcongr)
  let F (b : ℕ) := S.filter (fun x => x % 30=b)
  have col (b : ℕ) (hb : b ∈ B) : (n:ℝ)/10 ≤ ∑ x ∈ F b, pr x := by
    obtain ⟨lo,hi,unit⟩ := ok b hb
    let m := (n-3)/30
    have inj : Set.InjOn (fun i : ℕ => 30*i+b) ↑(range m) := by
      intro i _ j _ h
      dsimp at h
      omega
    have sub : (range m).image (fun i => 30*i+b) ⊆ F b := by
      intro x hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      have l := mem_range.mp hi'
      unfold m at l
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
    have hcnt := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at hcnt
    have a : (n:ℝ) ≤ 30*(F b).card + 32 := by
      exact_mod_cast (by unfold m at hcnt;omega : n ≤ 30*(F b).card+32)
    have eq : ∑ x ∈ F b, model x = (F b).card * (15/4:ℝ) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro x hx
      have cp : Nat.Coprime x 30 := by
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,(mem_filter.mp hx).2]
        exact unit.gcd_eq_one
      exact if_pos cp
    have g : |∑ x ∈ F b, err x| ≤ (n:ℝ)/81 :=
      (pre (n-3) (by omega) b (mem_range.mpr hi)).trans small
    unfold err at g
    rw [sum_sub_distrib,eq] at g
    linarith only [(abs_le.mp g).1,a,big]
  have h := sum_le_sum col
  rw [sum_const,nsmul_eq_mul,cnt,Nat.cast_ofNat] at h
  apply le_trans (le_of_eq (by ring : 7*(n:ℝ)/10 = 7*((n:ℝ)/10)))
  apply h.trans
  unfold F
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  simpa using (show (if x % 30 ∈ B then pr x else 0) ≤ pr x by split <;> first | exact le_rfl | exact nn x)

end AtgWheel
end

theorem Conjectures.Goldbach.AtgWheelAssembly : (
by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let raw (x : ℕ) := err x / l x
  let flat (n : ℕ) := l n ^ 2 * ∫ t in r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n raw raw t)
  let Q23 : Prop := Ev fun n => ∀ u ≤ n, ∀ b ∈ Finset.range 30, |∑ x ∈ (Finset.Icc 3 u).filter (fun x => x % 30 = b), err x| ≤ n / l n ^ 4
  let Q24 : Prop := Ev fun n => (18/100:ℝ) * n ≤ arc n model model
  let Q25 : Prop := Q23 → Ev fun n => |arc n model err| ≤ (n:ℝ)/200
  let Q26 : Prop := Ev fun n => -(8/100:ℝ)*n ≤ arc n err err - cutArc n
  let Q28 : Prop := Ev fun n => -(9/100:ℝ)*n ≤ flat n
  let Q29 : Prop := Ev fun n => |cutArc n - flat n| ≤ (n:ℝ)/40
  exact Q23 → Q24 → Q25 → Q26 → Q28 → Q29 → ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → (-(1082*(n:ℝ)/30000) < arc n pr pr ∧ ∃ x ∈ Finset.Icc 3 (n-3), x.Prime ∧ (n-x).Prime)
) := by
  classical
  intro Ev l pr model err wave J r₀ arc major minor cutArc raw flat
    Q23 Q24 Q25 Q26 Q28 Q29 h3 h4 h5 h6 h8 h9
  specialize h5 h3
  obtain ⟨N3,b3,u3⟩ := h3
  obtain ⟨N4,_,u4⟩ := h4
  obtain ⟨N5,_,u5⟩ := h5
  obtain ⟨N6,_,u6⟩ := h6
  obtain ⟨N8,_,u8⟩ := h8
  obtain ⟨N9,_,u9⟩ := h9
  refine ⟨N3+N4+N5+N6+N8+N9,by omega,?_⟩
  intro n hn he
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have eq : arc n pr pr = arc n model model + 2*arc n model err + arc n err err :=
    AtgWheel.split n
  have bound : -(1082*(n:ℝ)/30000) < arc n pr pr := by
    linarith only [np,eq,u4 n (by omega) he,(abs_le.mp (u5 n (by omega) he)).1,
      u6 n (by omega) he,u8 n (by omega) he,(abs_le.mp (u9 n (by omega) he)).1]
  refine ⟨bound,?_⟩
  by_contra no
  have q : (∫ t in (0:ℝ)..1/4, J n pr pr t) = 0 := AtgWheel.quarter n he no
  have w : Continuous (J n pr pr) := AtgWheel.cont n pr pr
  have z : (∫ t in (0:ℝ)..r₀ n, J n pr pr t) + arc n pr pr = 0 := by
    unfold arc
    rw [integral_add_adjacent_intervals (w.intervalIntegrable _ _) (w.intervalIntegrable _ _),q]
  have p : 7*(n:ℝ)/10 ≤ ∑ x ∈ Icc 3 (n-3), pr x :=
    AtgWheel.heavy n (by omega) (u3 n (by omega) he)
  have b : r₀ n / 2 * (∑ x ∈ Icc 3 (n-3), pr x)^2 ≤ ∫ t in (0:ℝ)..r₀ n, J n pr pr t :=
    AtgWheel.bottom (by omega)
  have u : 49*(n:ℝ)/1200 ≤ ∫ t in (0:ℝ)..r₀ n, J n pr pr t := by
    calc
      _ = r₀ n/2 * (7*(n:ℝ)/10)^2 := by unfold r₀;field_simp;ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 2)
        (by unfold r₀;positivity : 0 ≤ r₀ n/2)).trans b
  linarith only [np,u,z,bound]
