import Conjectures.CenterManuscripts.PlaneMazurBound.Trace19
import Conjectures.CenterManuscripts.PlaneMazurBound.Orbit

namespace Plane19
def Distances (z : ℕ → ℚ) (d : ℤ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ 9 → 1 ≤ j → j ≤ 9 → i ≠ j →
    z i ≠ z j ∧ padicValRat 5 (z i - z j) = ((min i j : ℕ) - 1 : ℤ)*d

theorem trace_pole {z : ℕ → ℚ} {d : ℤ} (hd : 0 < d) (h : Distances z d) :
    traceX z - 14 ≠ 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  let good := fun a : ℚ => -(2*d) < padicValRat 5 a
  have add {a b : ℚ} (ha : good a) (hb : good b) : good (a+b) := by
    by_cases hh : a + b = 0
    · unfold good
      rw [hh,padicValRat.zero]
      omega
    exact (lt_min ha hb).trans_le (padicValRat.min_le_padicValRat_add hh)
  have neg {a : ℚ} (ha : good a) : good (-a) := by
    unfold good
    rw [padicValRat.neg]
    exact ha
  have aux (i j k : ℕ) (hi : 1 ≤ i ∧ i ≤ 9) (hj : 1 ≤ j ∧ j ≤ 9)
      (hk : 1 ≤ k ∧ k ≤ 9) (hij : i ≠ j) (hik : i ≠ k) :
      padicValRat 5 ((z i - z j) / (z i - z k)) =
      ((min i j : ℕ) - 1 : ℤ)*d - ((min i k : ℕ) - 1 : ℤ)*d := by
    obtain ⟨h1,e⟩ := h i j hi.1 hi.2 hj.1 hj.2 hij
    obtain ⟨h2,f⟩ := h i k hi.1 hi.2 hk.1 hk.2 hik
    rw [padicValRat.div (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2),e,f]
  have h1 : good ((z 1 - z 4) / (z 1 - z 8)) := by
    unfold good
    rw [aux 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h2 : good ((z 2 - z 8) / (z 2 - z 3)) := by
    unfold good
    rw [aux 2 8 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h3 : good ((z 3 - z 7) / (z 3 - z 5)) := by
    unfold good
    rw [aux 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h4 : good ((z 4 - z 3) / (z 4 - z 6)) := by
    unfold good
    rw [aux 4 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h5 : good ((z 5 - z 1) / (z 5 - z 2)) := by
    unfold good
    rw [aux 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h6 : good ((z 6 - z 5) / (z 6 - z 9)) := by
    unfold good
    rw [aux 6 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h7 : good ((z 7 - z 9) / (z 7 - z 1)) := by
    unfold good
    rw [aux 7 9 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h8 : good ((z 8 - z 6) / (z 8 - z 7)) := by
    unfold good
    rw [aux 8 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h9 : ¬ good ((z 9 - z 2) / (z 9 - z 4)) := by
    unfold good
    rw [aux 9 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have bad : ¬good (traceX z) := by
    intro ht
    have hh := add ht (neg (add (add (add (add (add (add (add h1 h2) h3) h4) h5) h6) h7) h8))
    unfold traceX at hh
    apply h9
    convert hh using 1
    ring
  intro e
  apply bad
  have hv : 0 ≤ padicValRat 5 (14:ℚ) := zero_le_padicValRat_of_nat 14
  unfold good
  rw [sub_eq_zero.mp e]
  omega

end Plane19

namespace Plane19
open PlaneWard WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

/-- Normalize relative to a generator selected at five. -/
theorem prepare {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 19 →+ E.toAffine.Point) (hf : Function.Injective f) :
    letI : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
    ∃ g : ZMod 19 →+ E.toAffine.Point, Function.Injective g ∧
    ∃ d : ℤ, 0 < d ∧ Distances (normalized g) d := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter (n := 19) (by decide) (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  have he (i j) (h : Valid i j) : ((x i - x j : ℤ) : ℚ) = a * diff f i j :=
    hx i j h.1 h.2.1
  have hn (i j) (h : Valid i j) : x i - x j ≠ 0 := by
    intro e
    have hm := he i j h
    rw [e,Int.cast_zero] at hm
    exact mul_ne_zero ha (diff_ne f hf h) hm.symm
  obtain ⟨u,hu,d,hd⟩ := progression (by decide) f hf x ha he 5 (h0 5 (by decide))
  have hdpos := step_pos (by decide : 7 ≤ 19) hn (by decide : 2*5+1 < 19) hu hd
  let g : ZMod 19 →+ E.toAffine.Point :=
    ⟨⟨fun i => f (i*u),by simp⟩,fun i j => by simp [add_mul]⟩
  have hg : Function.Injective g := by
    intro i j heq
    exact mul_right_cancel₀ hu (hf heq)
  refine ⟨g,hg,d,by exact_mod_cast hdpos,?_⟩
  have pair (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 9) :
      diff g i j ≠ 0 ∧ padicValRat 5 (diff g i j) = ((i:ℤ)-1)*d - padicValRat 5 a := by
    have h := Spectrum.pair hu hi hij (by omega)
    have e := congrArg (padicValRat 5) (he _ _ h)
    have nz := diff_ne f hf h
    rw [padicValRat.of_int,hd i j hi hij (by omega),padicValRat.mul ha nz] at e
    simp only [nsmul_eq_mul] at nz e
    change diff f ((i : ZMod 19)*u) ((j : ZMod 19)*u) ≠ 0 ∧
      padicValRat 5 (diff f ((i : ZMod 19)*u) ((j : ZMod 19)*u)) = _
    rw [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_one] at e
    exact ⟨nz, by linarith only [e]⟩
  have base : diff g 2 1 ≠ 0 ∧ padicValRat 5 (diff g 2 1) = -padicValRat 5 a := by
    have h := pair 1 2 (by decide) (by decide) (by decide)
    rw [show diff g 2 1 = -diff g 1 2 by unfold diff; ring,neg_ne_zero,padicValRat.neg]
    norm_num at h
    exact h
  have inc (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 9) :
      normalized g i ≠ normalized g j ∧
        padicValRat 5 (normalized g i - normalized g j) = ((i:ℤ)-1)*d := by
    obtain ⟨h1,h2⟩ := pair i j hi hij hj
    have e : normalized g i - normalized g j = diff g i j / diff g 2 1 := by
      unfold normalized
      rw [← sub_div]
      unfold diff
      ring
    rw [← sub_ne_zero,e,padicValRat.div h1 base.1,h2,base.2]
    exact ⟨div_ne_zero h1 base.1,by ring⟩
  intro i j hi hi' hj hj' h
  rcases lt_or_gt_of_ne h with h | h
  · rw [min_eq_left h.le]
    exact inc i j hi h hj'
  · rw [min_eq_right h.le,← neg_sub (normalized g j),padicValRat.neg]
    exact ⟨(inc j i hj h hi').1.symm,(inc j i hj h hi').2⟩

def Constraints (z : ℕ → ℚ) (C : ℚ) : Prop :=
  z 1 = 0 ∧ z 2 = 1 ∧ z 10 = z 9 ∧
  (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → z i ≠ z j) ∧
  (∀ i : ℕ, 3 ≤ i → i ≤ 9 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))

theorem short_data {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 19 →+ E.toAffine.Point) (hf : Function.Injective f) :
    ∃ (z : ℕ → ℚ) (C : ℚ) (d : ℤ), 0 < d ∧ Distances z d ∧ Constraints z C := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
  obtain ⟨g,hg,d,hd,hdist⟩ := prepare f hf
  have hd0 : diff g 2 1 ≠ 0 := by
    intro e
    have ht := (hdist 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    simp [normalized,e] at ht
  refine ⟨normalized g,4 * (Y (g 1))^2 / diff g 2 1 ^ 3,d,hd,hdist,?_,?_,?_,?_,?_⟩
  · simp [normalized,diff]
  · simpa only [normalized,Nat.cast_ofNat] using div_self hd0
  · have eq : X (-(g 9)) = X (g 9) := by
      cases g 9 with
      | zero => rfl
      | some x y h => simp [Point.neg_some,X]
    unfold normalized diff
    rw [show ((10 : ℕ) : ZMod 19) = -((9 : ℕ) : ZMod 19) by decide +kernel, map_neg]
    norm_num only [Nat.cast_ofNat]
    rw [eq]
  · intro i j ha hb hc
    exact (hdist i j ha (by omega) (by omega) hc hb.ne).1
  · intro i ha hb
    have good : ∀ j ∈ Finset.Icc (3:ℕ) 9, Valid (j : ZMod 19) 1 := by
      unfold Valid
      decide +kernel
    exact recurrence g hg hd0 (by decide +kernel) i (by omega)
      (good i (Finset.mem_Icc.mpr ⟨ha,hb⟩))

end Plane19
namespace Plane19
open PlaneWard WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem necessary (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 19) : ∃ (z : ℕ → ℚ) (C : ℚ),
    Constraints z C ∧ traceX z - 14 ≠ 0 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = 19 := (e.addOrderOf_eq P).trans ho
  obtain ⟨z,C,d,hd,hz,h⟩ := short_data (orbitMap (e P) hq) (orbit_injective _ hq)
  exact ⟨z,C,h,trace_pole hd hz⟩

end Plane19

namespace Level19.Eis
open QuadraticAlgebra
abbrev R := QuadraticAlgebra ℤ (-1) (-1)
variable {x y : R}

lemma norm_id (x : R) : 4*norm x = (2*x.re - x.im)^2 + 3*x.im^2 := by
  rw [norm_def]
  ring

lemma npos (h : x ≠ 0) : 0 < norm x := by
  by_contra! hn
  have hi : x.im = 0 := by
    by_contra hh
    nlinarith [norm_id x, sq_nonneg (2*x.re-x.im),sq_pos_of_ne_zero hh]
  have hr : x.re = 0 := by
    by_contra hh
    nlinarith [norm_id x, sq_pos_of_ne_zero hh]
  exact h (by ext <;> simp [hr,hi])

lemma approx (a n : ℤ) (hn : 0 < n) : ∃ q : ℤ, (2*(a-q*n))^2 ≤ n^2 := by
  let q := (2*a+n)/(2*n)
  refine ⟨q,?_⟩
  have h1 : q*(2*n) ≤ 2*a+n := Int.ediv_mul_le _ (by omega)
  have h2 : 2*a+n < (q+1)*(2*n) := by
    rw [mul_comm]
    have h := Int.mul_ediv_add_emod (2*a+n) (2*n)
    have hi := Int.emod_lt_of_pos (2*a+n) (show 0 < 2*n by omega)
    unfold q
    linarith
  have h3 : 2*(a-q*n) ≤ n := by linarith
  have h4 : -n ≤ 2*(a-q*n) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)]

lemma small (x : R) {n : ℤ} (hn : 0 < n) : ∃ q : R, norm (x-q*(n:R)) < n^2 := by
  obtain ⟨a,ha⟩ := approx x.re n hn
  obtain ⟨b,hb⟩ := approx x.im n hn
  refine ⟨⟨a,b⟩,?_⟩
  simp [norm_def]
  nlinarith [sq_nonneg (x.re-a*n+(x.im-b*n)), sq_pos_of_pos hn]

lemma nc (x : R) : ((norm x:ℤ) : R) = x * star x := by
  simpa using (algebraMap_norm_eq_mul_star x)

lemma erem (x y : R) (hy : y ≠ 0) : ∃ q : R, norm (x-q*y) < norm y := by
  obtain ⟨q,hq⟩ := small (x*star y) (npos hy)
  refine ⟨q,?_⟩
  rw [nc,← mul_assoc,← sub_mul,map_mul,QuadraticAlgebra.norm_star,pow_two] at hq
  exact lt_of_mul_lt_mul_right hq (npos hy).le

lemma gcdaux (x y : R) : ∃ b : R, b ∣ x ∧ b ∣ y ∧ ∃ u v : R, b = u*x+v*y := by
  by_cases hy : y = 0
  · exact ⟨x,dvd_refl _,by rw [hy]; exact dvd_zero _,1,0,by ring⟩
  obtain ⟨q,hq⟩ := erem x y hy
  obtain ⟨b,hb,hr,u,v,hu⟩ := gcdaux y (x-q*y)
  refine ⟨b,?_,hb,v,u-v*q,?_⟩
  · simpa using dvd_add hr (dvd_mul_of_dvd_right hb q)
  · rw [hu]; ring
termination_by (norm y).toNat
decreasing_by have := npos hy; omega

lemma nc_div {z : R} {a : ℤ} (hz : norm z = a^3) {b u v : R}
    (hb : b = u*a+v*z) : a ∣ norm b := by
  have he : (a:R) ∣ ((norm b:ℤ) : R) := by
    have hq : z * star z = (a:R)^3 := by rw [← nc,hz,Int.cast_pow]
    rw [nc,hb,star_add,star_mul,star_mul,star_intCast]
    refine ⟨u*star u*a+u*star v*star z+v*star u*z+v*star v*a^2,?_⟩
    linear_combination (v*star v)*hq
  obtain ⟨w,hw⟩ := he
  refine ⟨w.re,?_⟩
  simpa using congrArg (fun t : R => t.re) hw

lemma cube_fac {z : R} {a : ℤ} (ha : 0 < a)
    (hz : norm z = a^3) (hcop : IsCoprime a (2*z.re-z.im)) :
    ∃ b w : R, norm b = a ∧ norm w = 1 ∧ z = b^3*w := by
  obtain ⟨b,hba,hbz,u,v,hb⟩ := gcdaux (a:R) z
  have hbc : IsCoprime b (star z) := by
    have hmap : IsCoprime (a:R) (z+star z) := by
      have he : ((2*z.re-z.im:ℤ):R) = z + star z := by
        ext <;> simp; ring
      rw [← he]
      exact hcop.map (Int.castRingHom R)
    obtain ⟨s,t,hst⟩ := hmap
    obtain ⟨c,hc⟩ := hba
    obtain ⟨d,hd⟩ := hbz
    refine ⟨s*c+t*d,t,?_⟩
    rw [hc, mul_add, ← add_assoc] at hst
    rw [← hst]
    linear_combination -t*hd
  have hc : b^3 ∣ z*star z := by
    rw [← nc,hz,Int.cast_pow]
    exact pow_dvd_pow_of_dvd hba _
  obtain ⟨w,hw⟩ := hbc.pow_left.dvd_of_dvd_mul_right hc
  have hn : norm b ^ 3 * norm w = a^3 := by
    rw [← map_pow,← map_mul,← hw,hz]
  have hbn : norm b ≠ 0 := by
    intro he
    rw [he] at hn
    have := pow_pos ha 3
    linarith
  have hwpos := npos (x := w) (by
    intro he
    rw [he,QuadraticAlgebra.norm_zero] at hn
    have := pow_pos ha 3
    linarith)
  have hbp := npos (x := b) (by intro he; exact hbn (by rw [he,QuadraticAlgebra.norm_zero]))
  have hle := Int.le_of_dvd hbp (nc_div hz hb)
  have he : norm b = a := by
    by_contra hne
    have hlt : a < norm b := by omega
    have hl := pow_lt_pow_left₀ hlt ha.le (by decide : 3 ≠ 0)
    have hh : 1 ≤ norm w := by omega
    nlinarith [mul_le_mul_of_nonneg_left hh (pow_pos hbp 3).le]
  rw [he] at hn
  exact ⟨b,w,he,mul_left_cancel₀ (pow_pos ha 3).ne' (hn.trans (mul_one _).symm),hw⟩

lemma clean {b w : R} (hw : norm w = 1) (hn : ¬ (3:ℤ) ∣ norm b)
    (hd : (3:ℤ) ∣ (b^3*w).im) : w = 1 ∨ w = -1 := by
  have hp : Prime (3:ℤ) := by simpa using Nat.prime_iff_prime_int.1 Nat.prime_three
  have hi : (3:ℤ) ∣ (b^3).im := by
    refine ⟨b.re*b.im*(b.re-b.im),?_⟩
    simp [pow_succ]; ring
  have hr : ¬ (3:ℤ) ∣ (b^3).re := by
    intro he
    apply hn
    apply hp.dvd_of_dvd_pow (n := 3)
    rw [← map_pow,norm_def]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left he _)
      (dvd_mul_of_dvd_right hi _)) (dvd_mul_of_dvd_right hi _)
  rw [im_mul] at hd
  have hg : (3:ℤ) ∣ (b^3).re*w.im := by
    obtain ⟨k,hk⟩ := hi
    obtain ⟨l,hl⟩ := hd
    refine ⟨l-k*w.re+k*w.im,?_⟩
    rw [hk] at hl
    linear_combination hl
  have hwi := (hp.dvd_or_dvd hg).resolve_left hr
  have h0 : w.im = 0 := by
    obtain ⟨k,hk⟩ := hwi
    by_contra hh
    have hk0 : k ≠ 0 := by omega
    have ht := norm_id w
    rw [hw,hk] at ht
    nlinarith [sq_nonneg (2*w.re-3*k),sq_pos_of_ne_zero hk0]
  rw [norm_def,h0] at hw
  have ht : (w.re-1)*(w.re+1) = 0 := by linarith
  rcases mul_eq_zero.mp ht with ht | ht
  · left
    have : w.re = 1 := by linarith
    ext <;> simp [h0,this]
  · right
    have : w.re = -1 := by linarith
    ext <;> simp [h0,this]

lemma representation {a m d : ℤ} (ha : 0 < a) (hn : ¬(3:ℤ) ∣ a)
    (hc : IsCoprime a m) (hd : (3:ℤ) ∣ d) (h : 4*a^3 = m^2+3*d^2) :
    ∃ u v : ℤ, 4*a = u^2+3*v^2 ∧ m = u^3-3*a*u ∧ d = (u^2-a)*v := by
  have hpar : (2:ℤ) ∣ m+d := by
    have hp : Prime (2:ℤ) := by simpa using Nat.prime_iff_prime_int.1 Nat.prime_two
    apply hp.dvd_of_dvd_pow (n := 2)
    exact ⟨2*a^3 + m*d - d^2, by linear_combination -h⟩
  obtain ⟨r,hr⟩ := hpar
  let z : R := ⟨r,d⟩
  have hz : norm z = a^3 := by
    have hh : m = 2*r-d := by linarith
    rw [hh] at h
    simp [z,norm_def]
    linarith
  have hm : 2*z.re-z.im = m := by change 2*r-d = m; linarith
  obtain ⟨b,w,hb,hw,he⟩ := cube_fac ha hz (by rwa [hm])
  have hh : ∃ c : R, norm c = a ∧ z = c^3 := by
    rcases clean hw (by rwa [hb]) (by rw [← he]; exact hd) with hu | hu
    · exact ⟨b,hb,by rw [he,hu,mul_one]⟩
    exact ⟨-b, by rw [QuadraticAlgebra.norm_neg,hb],by rw [he,hu]; ring⟩
  obtain ⟨c,hc1,hc2⟩ := hh
  refine ⟨2*c.re-c.im,c.im,by rw [← hc1]; exact norm_id c,?_,?_⟩
  · rw [← hm,hc2,← hc1]
    simp [pow_succ,norm_def]
    ring
  · change z.im = _
    rw [hc2,← hc1]
    simp [pow_succ,norm_def]
    ring

end Level19.Eis

namespace Level19
variable {x y : ℚ} {p : ℕ} [Fact p.Prime]

lemma vconst (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    padicValRat p q = 0 := by rw [padicValRat.of_nat,multiplicity_primes h]; simp

lemma v2 (p : ℕ) [Fact p.Prime] : 0 ≤ padicValRat p 2 ∧ padicValRat p 2 ≤ 1 := by
  by_cases he : p = 2
  · subst p
    have h : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
    omega
  have h : padicValRat p 2 = 0 := by simpa using vconst p 2 he
  omega

lemma v3s : padicValRat 3 3 = 1 := by simpa using padicValRat.self (p := 3) (by decide)

lemma v4 : padicValRat p 4 = 2 * padicValRat p 2 := by
  rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow]; norm_num

lemma v27 : padicValRat p 27 = 3 * padicValRat p 3 := by
  rw [show (27:ℚ)=3^3 by norm_num,padicValRat.pow]; norm_num

lemma v24 : padicValRat p 24 = 3 * padicValRat p 2 + padicValRat p 3 := by
  rw [show (24:ℚ)=2^3*3 by norm_num,padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.pow]
  norm_num

lemma vden (hx : 0 < x) (he : 4*x^3=(24*x+1)^2+27*y^2)
    (hv : padicValRat p x < 0) :
    2*padicValRat p 2+3*padicValRat p x = 3*padicValRat p 3 + 2*padicValRat p y := by
  have hp := v2 p
  have hp3 : 0 ≤ padicValRat p 3 := by simpa using zero_le_padicValRat_of_nat (p := p) 3
  have hl := padicValRat.min_le_padicValRat_add (p := p) (q := 24*x) (r := 1) (by positivity)
  rw [padicValRat.mul (by norm_num) hx.ne',padicValRat.one,v24] at hl
  have ht : padicValRat p (4*x^3) < padicValRat p ((24*x+1)^2) := by
    rw [padicValRat.mul (by norm_num) (by positivity), v4, padicValRat.pow,padicValRat.pow]
    omega
  have hn : 4*x^3 + -((24*x+1)^2) ≠ 0 := by
    intro hh
    have hq : 4*x^3 = (24*x+1)^2 := by linarith
    rw [hq] at ht
    omega
  have hy : y ≠ 0 := by intro hh; rw [hh] at he; apply hn; linarith
  have hi := padicValRat.add_eq_of_lt (p := p) hn (by positivity)
    (neg_ne_zero.mpr (by positivity)) (by rw [padicValRat.neg]; exact ht)
  rw [show 4*x^3 + -((24*x+1)^2) = 27*y^2 by linarith,
    padicValRat.mul (by norm_num) (by positivity), padicValRat.mul (by norm_num) (by positivity),
    v27,v4,padicValRat.pow,padicValRat.pow] at hi
  omega

lemma vbound (hx : 0 < x) (he : 4*x^3=(24*x+1)^2+27*y^2) :
    padicValRat 3 x ≤ 0 := by
  by_contra! hg
  have h2 : padicValRat 3 2 = 0 := by simpa using vconst 3 2 (by decide)
  have h1 : padicValRat 3 (24*x+1) = 0 := by
    rw [add_comm,padicValRat.add_eq_of_lt (p := 3) (by positivity) (by norm_num) (by positivity)
      (by rw [padicValRat.mul (by norm_num) hx.ne',v24,v3s,h2,padicValRat.one]; omega),
      padicValRat.one]
  have hm : padicValRat 3 (4*x^3) = 3*padicValRat 3 x := by
    rw [padicValRat.mul (by norm_num) (by positivity), v4,h2,padicValRat.pow]
    norm_num
  have hs : padicValRat 3 ((24*x+1)^2) = 0 := by rw [padicValRat.pow,h1,mul_zero]
  have hy : y ≠ 0 := by
    intro hh
    have ht : 4*x^3 = (24*x+1)^2 := by rw [he,hh]; ring
    rw [ht] at hm
    omega
  have hg' : 0 < y^2 := sq_pos_of_ne_zero hy
  have hw : padicValRat 3 (27*y^2) = 3+2*padicValRat 3 y := by
    rw [padicValRat.mul (by norm_num) (by positivity), v27,v3s,padicValRat.pow]
    norm_num
  have hi := padicValRat.add_eq_min (p := 3) (q := (24*x+1)^2) (r := 27*y^2)
    (by positivity) (by positivity) (by positivity) (by omega)
  rw [← he] at hi
  omega

lemma integral_square (h : ∃ n : ℤ, x^2 = n) : ∃ n : ℤ, x = n := by
  obtain ⟨n,hn⟩ := h
  have hi : x.den^2=1 := by rw [← Rat.den_pow,hn]; simp
  have hc : x.den = 1 := by nlinarith [x.den_pos]
  exact ⟨_, ((Rat.den_eq_one_iff x).mp hc).symm⟩

lemma normalize (hx : 0 < x) (hv : padicValRat 3 x ≤ 0)
    (he : ∀ p : ℕ, p.Prime → padicValRat p x < 0 → Even (padicValRat p x)) :
    ∃ a c : ℤ, 0 < a ∧ 0 < c ∧ IsCoprime a c ∧ ¬ (3:ℤ) ∣ a ∧ x*(c:ℚ)^2 = a := by
  have hs : IsSquare x.den := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    rw [Nat.factorization_def _ hp]
    by_cases h : multiplicity p x.den = 0
    · rw [h]; exact ⟨0,rfl⟩
    have hz := (x.num_or_den_zero_padicVal hp).resolve_right h
    have hr : padicValRat p x = - (multiplicity p x.den : ℤ) := by
      rw [padicValRat_def,hz]; simp
    have hg := he p hp (by omega)
    rw [Int.even_iff] at hg
    rw [Nat.even_iff]
    omega
  obtain ⟨c,hc⟩ := hs
  have hcn : 0 < c := by by_contra! hh; have := x.den_pos; rw [hc] at this; nlinarith
  have hcop := x.isCoprime_num_den
  rw [hc,Nat.cast_mul] at hcop
  refine ⟨x.num,c,Rat.num_pos.mpr hx,by exact_mod_cast hcn,
    hcop.of_isCoprime_of_dvd_right (dvd_mul_right _ _),?_,?_⟩
  · have h0 := x.num_or_den_zero_padicVal Nat.prime_three
    rw [padicValRat_def] at hv
    have ht : padicValInt 3 x.num = 0 := by omega
    simpa [ne_of_gt (Rat.num_pos.mpr hx)] using padicValInt.eq_zero_iff.mp ht
  · have hq := x.num_div_den
    rw [hc,Nat.cast_mul] at hq
    push_cast
    rw [← pow_two] at hq
    exact (eq_div_iff (by positivity)).mp hq.symm

lemma cop {a c : ℤ} (hc : IsCoprime a c) (k : ℤ) : IsCoprime a (k*a*c+c^3) := by
  have h : IsCoprime a (c^3) := hc.pow_right
  obtain ⟨r,s,he⟩ := h
  exact ⟨r-s*k*c,s,by linear_combination he⟩

lemma threePrime : Prime (3:ℤ) := by simpa using Nat.prime_iff_prime_int.1 Nat.prime_three

lemma three_co {a : ℤ} (ha : ¬ (3:ℤ) ∣ a) : IsCoprime a 3 := by
  by_cases h : a = 3*(a / 3) + 1
  · exact ⟨1,-(a / 3),by linarith⟩
  exact ⟨-1,a / 3 + 1,by omega⟩

lemma coeff {a c d : ℤ} (h : 4*a^3 = (24*a*c+c^3)^2+3*d^2) : (3:ℤ) ∣ d := by
  have hv : (3:ℤ) ∣ a-c^2 := by
    apply threePrime.dvd_of_dvd_pow (n := 3)
    exact ⟨-a^3+191*a^2*c^2+17*a*c^4+d^2,by linear_combination h⟩
  obtain ⟨k,hk⟩ := hv
  rw [show a = c^2+3*k by linarith] at h
  apply threePrime.dvd_of_dvd_pow (n := 2)
  refine ⟨-69*c^6-396*k*c^4-564*k^2*c^2+12*k^3,?_⟩
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by norm_num)
  linear_combination -h

lemma arith {a m d : ℤ} (ha : 0 < a) (hn : ¬(3:ℤ) ∣ a)
    (hc : IsCoprime a m) (hd : (3:ℤ) ∣ d) (h : 4*a^3=m^2+3*d^2) :
    ∃ u v : ℚ, 4*(a:ℚ)=u^2+3*v^2 ∧ (m:ℚ) = u^3-3*a*u ∧ (d:ℚ) = (u^2-a)*v := by
  obtain ⟨u,v,h1,h2,h3⟩ := Eis.representation ha hn hc hd h
  exact ⟨u,v,by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3⟩

lemma norm_pos (he : 4*x^3=(24*x+1)^2+27*y^2)
    {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (hcop : IsCoprime a c)
    (hn : ¬(3:ℤ) ∣ a) (hx : x*(c:ℚ)^2=a) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ 24*x+1 = u^3-3*x*u := by
  let m := 24*a*c+c^3
  have hh : (9*y*(c:ℚ)^3)^2 = ((3*(4*a^3-m^2):ℤ) : ℚ) := by
    unfold m
    push_cast
    rw [← hx]
    linear_combination -3*(c:ℚ)^6*he
  obtain ⟨w,hw⟩ := integral_square ⟨_,hh⟩
  rw [hw] at hh
  have hi : w^2 = 3*(4*a^3-m^2) := by exact_mod_cast hh
  have hd := threePrime.dvd_of_dvd_pow (n := 2) (a := w) (by rw [hi]; exact dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hd
  have he' : 4*a^3=m^2+3*d^2 := by rw [hd] at hi; linarith
  obtain ⟨u,v,h1,h2,_⟩ := arith ha hn (cop hcop 24) (coeff he') he'
  push_cast at h2
  rw [← hx] at h1 h2
  refine ⟨u/c,v/c,?_,?_⟩
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination h2

lemma norm_neg (he : 4*x^3=(24*x+1)^2+27*y^2)
    {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (hcop : IsCoprime a c)
    (hn : ¬(3:ℤ) ∣ a) (hx : 3*x*(c:ℚ)^2=a) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ 24*x+1 = u^3-3*x*u := by
  let d := 3*(-(8*a*c+c^3))
  have hh : (27*y*(c:ℚ)^3)^2 = ((4*a^3-3*d^2:ℤ) : ℚ) := by
    unfold d
    push_cast
    rw [← hx]
    linear_combination -27*(c:ℚ)^6*he
  obtain ⟨m,hm⟩ := integral_square ⟨_,hh⟩
  rw [hm] at hh
  have hi : m^2 = 4*a^3-3*d^2 := by exact_mod_cast hh
  have he' : 4*a^3=m^2+3*d^2 := by linarith
  have hcd : IsCoprime a (3*d^2) := by
    have h1 := three_co hn
    have h2 : IsCoprime a d := h1.mul_right (cop hcop 8).neg_right
    exact h1.mul_right h2.pow_right
  obtain ⟨r,s,hrs⟩ := hcd
  have hcm : IsCoprime a m := by
    exact ⟨r+4*s*a^2,-s*m,by linear_combination hrs+s*he'⟩
  obtain ⟨u,v,h1,_,h2⟩ := arith ha hn hcm (dvd_mul_right _ _) he'
  push_cast at h2
  rw [← hx] at h1 h2
  refine ⟨v/c,u/(3*c),?_,?_⟩
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination (-h2+v*h1)/3

lemma rep (hx : 0 < x) (he : 4*x^3=(24*x+1)^2+27*y^2) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ 24*x+1 = u^3-3*x*u := by
  have hv := vbound hx he
  by_cases hh : padicValRat 3 x = 0
  · have he' (p : ℕ) (hp : p.Prime) (hl : padicValRat p x < 0) : Even (padicValRat p x) := by
      have hf := Fact.mk hp
      have hn : p ≠ 3 := by intro h; rw [h] at hl; omega
      have ht : padicValRat p 3 = 0 := by simpa using vconst p 3 hn
      have hw := vden hx he hl
      rw [Int.even_iff]
      omega
    obtain ⟨a,c,ha,hc,hcop,hn,hx⟩ := normalize hx hv he'
    exact norm_pos he ha hc hcop hn hx
  have h3 : padicValRat 3 (3*x) ≤ 0 := by
    rw [padicValRat.mul (by norm_num) hx.ne',v3s]
    omega
  have he' (p : ℕ) (hp : p.Prime) (hl : padicValRat p (3*x) < 0) :
      Even (padicValRat p (3*x)) := by
    have hf := Fact.mk hp
    rw [padicValRat.mul (by norm_num) hx.ne'] at hl ⊢
    have ht : 0 ≤ padicValRat p 3 := by simpa using zero_le_padicValRat_of_nat (p := p) 3
    have hw := vden (p := p) hx he (by omega)
    rw [Int.even_iff]
    omega
  obtain ⟨a,c,ha,hc,hcop,hn,hx⟩ := normalize (by positivity) h3 he'
  exact norm_neg he ha hc hcop hn hx

end Level19

namespace Level19

variable {x y z : ℚ} {p : ℕ} [Fact p.Prime]

def Q (x : ℚ) := 4*x^3+(8*x+19)^2
def C (x : ℚ) := 3*x+64+456/x+1083/x^2
def d (X : ℚ) := (X-192-24/X-1/X^2)/27
def F (x : ℚ) := d (C x)

structure Pt (x : ℚ) : Prop where
  nz : x ≠ 0
  sq : ∃ y : ℚ, y^2 = Q x

lemma e_to_q (h : y*(y+8*x+19) = x^3) : (2*y+8*x+19)^2=Q x := by
  unfold Q
  linear_combination 4*h

lemma natCube {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → 3 ∣ multiplicity p n) :
    ∃ a : ℕ, n=a^3 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 3), ?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hn).trans (Finset.prod_congr rfl ?_)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hh : 3 ∣ n.factorization p := by rw [Nat.factorization_def _ pp]; exact h p pp
  rw [← pow_mul, Nat.div_mul_cancel hh]

lemma ratCube (hx : x ≠ 0) (h : ∀ p : ℕ, p.Prime → (3:ℤ) ∣ padicValRat p x) :
    ∃ a : ℚ, x=a^3 := by
  have hs (p : ℕ) (hp : p.Prime) :
      3 ∣ multiplicity p x.num.natAbs ∧ 3 ∣ multiplicity p x.den := by
    have hc := x.num_or_den_zero_padicVal hp
    have hv := h p hp
    rw [padicValRat_def] at hv
    unfold padicValInt at hv hc
    omega
  have hn : x.num.natAbs ≠ 0 := fun he => Rat.num_ne_zero.mpr hx (Int.natAbs_eq_zero.mp he)
  obtain ⟨a,ha⟩ := natCube hn (fun p hp => (hs p hp).1)
  obtain ⟨b,hb⟩ := natCube x.den_nz (fun p hp => (hs p hp).2)
  have hq := x.num_div_den
  rw [hb] at hq
  have hu : |x.num| = (a:ℤ)^3 := by simpa using congrArg (Nat.cast : ℕ → ℤ) ha
  rcases le_total 0 x.num with h' | h'
  · rw [abs_of_nonneg h'] at hu
    exact ⟨a/b,by rw [← hq,hu]; push_cast; ring⟩
  rw [abs_of_nonpos h'] at hu
  exact ⟨-(a:ℚ)/b,by rw [← hq,show x.num = -(a:ℤ)^3 by linarith]; push_cast; ring⟩

lemma vother (hp : p ≠ 19) (hx : x ≠ 0) (he : y*(y+8*x+19)=x^3) :
    (3:ℤ) ∣ padicValRat p y := by
  let z := y+8*x+19
  have hn : y*z ≠ 0 := by rw [show y*z=x^3 from he]; positivity
  have hy : y ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hv := congrArg (padicValRat p) (show y*z=x^3 from he)
  rw [padicValRat.mul hy hz,padicValRat.pow] at hv
  by_cases heq : padicValRat p y = padicValRat p z
  · omega
  have hq : 8*x+19 ≠ 0 := by
    intro hh
    have ht : y=z := by unfold z; linarith
    exact heq (congrArg (padicValRat p) ht)
  have hd : z + -y = 8*x+19 := by unfold z; ring
  have hd' : z + -y ≠ 0 := by rwa [hd]
  have ht := padicValRat.add_eq_min (p := p) hd' hz (neg_ne_zero.mpr hy)
    (by rw [padicValRat.neg]; omega)
  rw [hd,padicValRat.neg] at ht
  have h19 : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h19' : padicValRat p 19 = 0 := by simpa using vconst p 19 hp
  have h8 : 0 ≤ padicValRat p 8 := by simpa using zero_le_padicValRat_of_nat (p := p) 8
  have h8' := padicValRat.mul (p := p) (q := 8) (by norm_num) hx
  have hl := padicValRat.min_le_padicValRat_add (p := p) hq
  by_cases hg : 0 < padicValRat p x
  · have hw := padicValRat.add_eq_min (p := p) hq (by positivity) (by norm_num) (by omega)
    omega
  omega

lemma translate (hx : x ≠ 0) (he : y*(y+8*x+19)=x^3) :
    ∃ u v : ℚ, u ≠ 0 ∧ v*(v+8*u+19)=u^3 ∧ C u=C x ∧
      padicValRat 19 v = 2 + padicValRat 19 y - 3 * padicValRat 19 x := by
  have hy : y ≠ 0 := by intro hh; rw [hh] at he; simp at he; exact pow_ne_zero 3 hx he.symm
  have h19 : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine ⟨-19*y/x^2,-361*y/x^3,by positivity,?_,?_,?_⟩
  · field_simp
    ring_nf
    linear_combination 6859*he
  · unfold C
    field_simp
    ring_nf
    linear_combination 361*(-3*x^3-57*y)*he
  · have h361 : padicValRat 19 (-361) = 2 := by
      have hh : padicValRat 19 19 = 1 := by simpa using padicValRat.self (p := 19) (by decide)
      rw [padicValRat.neg,show (361:ℚ)=19^2 by norm_num,padicValRat.pow,hh]
      norm_num
    rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (by norm_num) hy,h361,padicValRat.pow]
    norm_num

lemma Pt.choose_cube (h : Pt x) : ∃ u r : ℚ,
    u ≠ 0 ∧ r^3*(r^3+8*u+19)=u^3 ∧ C u=C x := by
  obtain ⟨b,hb⟩ := h.sq
  let y := (b-8*x-19)/2
  have he : y*(y+8*x+19)=x^3 := by
    unfold Q at hb
    unfold y
    linear_combination hb/4
  have pick (u v : ℚ) (hu : u ≠ 0) (hv : v*(v+8*u+19)=u^3)
      (hc : C u=C x) (hw : (3:ℤ) ∣ padicValRat 19 v) :
      ∃ a r : ℚ, a ≠ 0 ∧ r^3*(r^3+8*a+19)=a^3 ∧ C a=C x := by
    have hn : v ≠ 0 := by intro hh; rw [hh] at hv; simp at hv; exact pow_ne_zero 3 hu hv.symm
    obtain ⟨r,hr⟩ := ratCube hn (by
      intro p hp
      have hf := Fact.mk hp
      by_cases hn' : p=19
      · rwa [hn']
      exact vother hn' hu hv)
    exact ⟨u,r,hu,by rw [← hr]; exact hv,hc⟩
  by_cases hh : (3:ℤ) ∣ padicValRat 19 y
  · exact pick x y h.nz he rfl hh
  obtain ⟨u,v,hu,hv,hc,hw⟩ := translate h.nz he
  by_cases hh' : (3:ℤ) ∣ padicValRat 19 v
  · exact pick u v hu hv hc hh'
  obtain ⟨a,b,ha,hb,hc',hw'⟩ := translate hu hv
  exact pick a b ha hb (hc'.trans hc) (by omega)

lemma inv_pt {X Y : ℚ} (hp : 0 < X) (he : 4*X^3=(24*X+1)^2+27*Y^2) :
    ∃ w : ℚ, Pt w ∧ C w = X := by
  obtain ⟨u,v,h1,h2⟩ := rep hp he
  have hu : u+8 ≠ 0 := by
    intro hh
    rw [show u = -8 by linarith] at h2
    linarith
  refine ⟨-57/(u+8),⟨by positivity,57*v/(u+8),?_⟩,?_⟩
  · unfold Q
    field_simp
    linear_combination 361*(-3*(u+8)*h1+4*h2)
  have hi : C (-57/(u+8)) = (u^3-1)/(3*(u+8)) := by unfold C; field_simp; ring
  rw [hi]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -h2

lemma pre_aux {r : ℚ} (hx : x ≠ 0) (hr : r^3*(r^3+8*x+19)=x^3) :
    ∃ w : ℚ, Pt w ∧ F w = x := by
  have hr0 : r ≠ 0 := by intro hh; rw [hh] at hr; simp at hr; exact pow_ne_zero 3 hx hr.symm
  let s := x/r
  have hxs : x=r*s := by unfold s; field_simp
  have he : s^3-r^3-8*r*s=19 := by
    rw [hxs,mul_pow] at hr
    have hi := mul_left_cancel₀ (pow_ne_zero 3 hr0) hr
    linarith
  let t := 3*(s-r)-8
  have ht : t*((t+24)^2+27*(s+r)^2)=4 := by
    unfold t
    linear_combination 108*he
  have ht0 : 0 < t := by
    exact pos_of_mul_pos_left (show 0 < t*((t+24)^2+27*(s+r)^2) by rw [ht]; norm_num)
      (by positivity)
  have hh : 4*(1/t)^3=(24*(1/t)+1)^2+27*((s+r)/t)^2 := by
    field_simp
    linear_combination -ht
  obtain ⟨w,hw,hw'⟩ := inv_pt (by positivity) hh
  refine ⟨w,hw,?_⟩
  unfold F d
  rw [hw',hxs]
  field_simp
  unfold t
  linear_combination -27*he

lemma Pt.lift (h : Pt x) : ∃ w : ℚ, Pt w ∧ F (F w) = F x := by
  obtain ⟨u,r,hu,hr,hc⟩ := h.choose_cube
  obtain ⟨w,hw,he⟩ := pre_aux hu hr
  exact ⟨w,hw,by rw [he]; exact congrArg d hc⟩

end Level19

namespace Level19
variable {x y : ℚ}

def U (x : ℚ) := 0 ≤ padicValRat 3 x
def B (x : ℚ) := x=0 ∨ 0 < padicValRat 3 x

lemma U.add (h : U x) (k : U y) : U (x+y) := by
  by_cases hz : x+y=0
  · rw [hz]; exact le_of_eq (padicValRat.zero (p := 3)).symm
  exact le_trans (le_min h k) (padicValRat.min_le_padicValRat_add hz)

lemma U.mul (h : U x) (k : U y) : U (x*y) := by
  by_cases hz : x*y=0
  · rw [hz]; exact le_of_eq (padicValRat.zero (p := 3)).symm
  unfold U
  rw [padicValRat.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
  exact add_nonneg h k

lemma U.pow (h : U x) (n : ℕ) : U (x^n) := by
  unfold U
  rw [padicValRat.pow]
  exact mul_nonneg (by positivity) h

lemma un (n : ℕ) : U n := zero_le_padicValRat_of_nat n

lemma B.add (h : B x) (k : B y) : B (x+y) := by
  rcases h with rfl|h
  · rwa [zero_add]
  rcases k with rfl|k
  · rw [add_zero]; exact Or.inr h
  by_cases hz : x+y=0
  · exact Or.inl hz
  exact Or.inr (lt_of_lt_of_le (lt_min h k) (padicValRat.min_le_padicValRat_add hz))

lemma B.mul (h : B x) (k : U y) : B (x*y) := by
  by_cases hz : x*y=0
  · exact Or.inl hz
  right
  have hx := left_ne_zero_of_mul hz
  rw [padicValRat.mul hx (right_ne_zero_of_mul hz)]
  exact add_pos_of_pos_of_nonneg (h.resolve_left hx) k

lemma B.div (h : B x) (k : padicValRat 3 y = 0) : B (x/y) := by
  by_cases hz : y=0
  · left; rw [hz,div_zero]
  rcases h with rfl|h
  · left; rw [zero_div]
  right
  have hn : x ≠ 0 := by intro he; rw [he,padicValRat.zero] at h; omega
  rw [padicValRat.div hn hz,k,sub_zero]
  exact h

lemma B.neg (h : B x) : B (-x) := by simpa [B,padicValRat.neg] using h

lemma B.nz (h : B (x-1)) : x ≠ 0 := by
  intro he
  rw [he,zero_sub] at h
  rcases h with h|h
  · norm_num at h
  rw [padicValRat.neg,padicValRat.one] at h
  omega

lemma B.one (h : B (x-1)) : padicValRat 3 x = 0 := by
  by_cases hx : x=0
  · rw [hx,padicValRat.zero]
  rcases h with h | h
  · rw [sub_eq_zero.mp h,padicValRat.one]
  have ht : x-1 ≠ 0 := by intro he; rw [he,padicValRat.zero] at h; omega
  have he : 1+(x-1)=x := by ring
  have hw := padicValRat.add_eq_of_lt (p := 3) (show 1+(x-1) ≠ 0 by rwa [he])
    (by norm_num) ht (by rw [padicValRat.one]; exact h)
  rwa [he,padicValRat.one] at hw

lemma b3 : B 3 := Or.inr (by rw [v3s]; decide)

lemma B.of_int {a : ℤ} (ha : (3:ℤ) ∣ a) : B a := by
  obtain ⟨k,hk⟩ := ha
  rw [hk]
  push_cast
  exact b3.mul (show U (k:ℚ) by unfold U; rw [padicValRat.of_int]; positivity)

lemma U.neg (h : U x) : U (-x) := by simpa [U,padicValRat.neg] using h

lemma U.sub (h : U x) (k : U y) : U (x-y) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma int3 {a : ℤ} (h : ¬(3:ℤ) ∣ a) : (3:ℤ) ∣ a^2-1 := by
  have he : (3:ℤ) ∣ a-1 ∨ (3:ℤ) ∣ a+1 := by omega
  rw [show a^2-1=(a-1)*(a+1) by ring]
  exact he.elim (fun k => dvd_mul_of_dvd_left k _) (fun k => dvd_mul_of_dvd_right k _)

lemma usq (hx : x ≠ 0) (hv : padicValRat 3 x = 0) : B (x^2-1) := by
  have hn := Rat.num_ne_zero.mpr hx
  have hd := x.den_nz
  have hc := x.num_or_den_zero_padicVal Nat.prime_three
  rw [padicValRat_def] at hv
  have hn' : padicValInt 3 x.num = 0 := by omega
  have hd' : multiplicity 3 x.den = 0 := by omega
  have hu : ¬(3:ℤ) ∣ x.num := by simpa [hn] using padicValInt.eq_zero_iff.mp hn'
  have hw : ¬(3:ℤ) ∣ (x.den:ℤ) := by
    have : ¬3 ∣ x.den := mt (dvd_iff_multiplicity_ne_zero hd).mp (not_not.mpr hd')
    exact_mod_cast this
  have hh := B.of_int (dvd_sub (int3 hu) (int3 hw))
  push_cast at hh
  have hq : (x.den:ℚ) ≠ 0 := by exact_mod_cast hd
  have he : x^2-1 = ((x.num:ℚ)^2-1-((x.den:ℚ)^2-1))/(x.den:ℚ)^2 := by
    conv_lhs => rw [← x.num_div_den]
    field_simp
    ring
  rw [he]
  exact hh.div (by rw [padicValRat.pow,padicValRat.of_nat,hd']; simp)

def R (x : ℚ) := x+21+152/x+361/x^2
def S (r : ℚ) := r^3-63*r^2-45*r-8
def D (r : ℚ) := 1+3*r+r^2+r^3

lemma r_unit (hx : x ≠ 0) (hv : padicValRat 3 x = 0) : B (R x-1) := by
  have hu : U x := hv.ge
  have h1 := (usq hx hv).mul (hu.add (show U 20 from un 20))
  have h2 := b3.mul (((show U 51 from un 51).mul hu).add (show U 127 from un 127))
  have he : R x-1=((x^2-1)*(x+20)+3*(51*x+127))/x^2 := by
    unfold R
    field_simp
    ring
  rw [he]
  exact (h1.add h2).div (by rw [padicValRat.pow,hv,mul_zero])

lemma sd_unit (hr : B (x-1)) : S x ≠ 0 ∧ padicValRat 3 (S x) = 0 ∧ B (D x) := by
  have hu : U x := hr.one.ge
  have hs : B (-S x-1) := by
    have hh := (hr.mul (((hu.pow 2).add hu).add (show U 1 from un 1))).neg
    have hk := b3.mul ((((show U 21 from un 21).mul (hu.pow 2)).add
      ((show U 15 from un 15).mul hu)).add (show U 2 from un 2))
    rw [show -S x-1 = -((x-1)*(x^2+x+1))+3*(21*x^2+15*x+2) by unfold S; ring]
    exact hh.add hk
  refine ⟨neg_ne_zero.mp hs.nz,by rw [← padicValRat.neg]; exact hs.one,?_⟩
  · have hh := hr.mul (((hu.pow 2).add ((show U 2 from un 2).mul hu)).add
      (show U 5 from un 5))
    rw [show D x=(x-1)*(x^2+2*x+5)+3*2 by unfold D; ring]
    exact hh.add (b3.mul (show U 2 from un 2))

lemma cr (x : ℚ) : C x = 1+3*R x := by unfold C R; ring

lemma ds (x : ℚ) (h : 1+3*x ≠ 0) : d (1+3*x)=S x/(1+3*x)^2 := by
  unfold d S
  field_simp
  ring

set_option maxHeartbeats 600000 in
lemma cq (hx : x ≠ 0) : 4*(C x)^3-(24*C x+1)^2 =
    27*Q x*((x^3-152*x-722)/x^3)^2 := by
  unfold C Q
  field_simp
  ring

set_option maxHeartbeats 600000 in
lemma dq (x : ℚ) (h : 1+3*x ≠ 0) :
    27*Q (d (1+3*x))*(1+3*x)^6 =
      (4*(1+3*x)^3-(24*(1+3*x)+1)^2)*(D x)^2 := by
  have hq (a b : ℚ) : 27*Q a*b^6 =
      27*(4*(a*b^2)^3+(8*(a*b^2)+19*b^2)^2*b^2) := by unfold Q; ring
  have hd : d (1+3*x)*(1+3*x)^2 = S x := (eq_div_iff (by positivity)).mp (ds x h)
  rw [hq,hd]
  unfold S D
  ring

lemma qnz (x : ℚ) : Q x ≠ 0 := by
  intro he
  unfold Q at he
  by_cases hx : x=0
  · rw [hx] at he; norm_num at he
  have ht : 8*x+19 ≠ 0 := by
    intro hh
    rw [hh] at he
    exact mul_ne_zero (show (4:ℚ) ≠ 0 by norm_num) (pow_ne_zero 3 hx) (by linarith)
  have hh : 4*x^3 = -((8*x+19)^2) := by linarith
  have h2 : padicValRat 2 2 = 1 := by simpa using (padicValRat.self (p := 2) (by decide))
  have h8 : padicValRat 2 8 = 3 := by
    rw [show (8:ℚ)=2^3 by norm_num,padicValRat.pow,h2]; norm_num
  have hf : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h19 : padicValRat 2 19 = 0 := by simpa using vconst 2 19 (by decide)
  have hm := padicValRat.mul (p := 2) (q := 8) (by norm_num) hx
  have hv := congrArg (padicValRat 2) hh
  rw [padicValRat.mul (by norm_num) (by positivity),v4,padicValRat.pow,
    padicValRat.neg,padicValRat.pow] at hv
  have hl := padicValRat.min_le_padicValRat_add (p := 2) ht
  have hu := padicValRat.add_eq_min (p := 2) ht (by positivity) (by norm_num) (by omega)
  omega

lemma vadd (x y : ℚ) : min 0 (min (padicValRat 3 x) (padicValRat 3 y)) ≤
    padicValRat 3 (x+y) := by
  by_cases hz : x+y=0
  · rw [hz,padicValRat.zero]; exact min_le_left _ _
  exact le_trans (min_le_right _ _) (padicValRat.min_le_padicValRat_add hz)

lemma vmin (hx : padicValRat 3 x < 0) (hy : padicValRat 3 x < padicValRat 3 y) :
    padicValRat 3 (x+y) = padicValRat 3 x := by
  by_cases hz : y=0
  · rw [hz,add_zero]
  have hn : x+y ≠ 0 := by
    intro hh
    have he : x = -y := by linarith
    rw [he,padicValRat.neg] at hy
    omega
  exact padicValRat.add_eq_of_lt hn (by intro he; rw [he,padicValRat.zero] at hx; omega) hz hy

lemma Pt.vxn (h : Pt x) (hv : padicValRat 3 x < 0) : padicValRat 3 x ≤ -2 := by
  have hx := h.nz
  have h4 : padicValRat 3 4 = 0 := by
    have h2 : padicValRat 3 2 = 0 := by simpa using vconst 3 2 (by decide)
    rw [v4,h2,mul_zero]
  have hh : padicValRat 3 (4*x^3) = 3 * padicValRat 3 x := by
    rw [padicValRat.mul (by norm_num) (by positivity),padicValRat.pow,h4]; norm_num
  have hl := vadd (8*x) 19
  rw [padicValRat.mul (by norm_num) hx] at hl
  have h8 : 0 ≤ padicValRat 3 8 := un 8
  have h19 : 0 ≤ padicValRat 3 19 := un 19
  have hq : padicValRat 3 (Q x)=padicValRat 3 (4*x^3) :=
    vmin (by omega) (by rw [padicValRat.pow]; omega)
  obtain ⟨y,hy⟩ := h.sq
  rw [← hy,padicValRat.pow] at hq
  omega

lemma vc_const : padicValRat 3 456 = 1 ∧ padicValRat 3 1083 = 1 := by
  have h1 := padicValRat.of_int (p := 3) (z := 152)
  have h2 := padicValRat.of_int (p := 3) (z := 361)
  rw [padicValInt.eq_zero_of_not_dvd (by norm_num)] at h1 h2
  have he1 : padicValRat 3 152 = 0 := by simpa using h1
  have he2 : padicValRat 3 361 = 0 := by simpa using h2
  rw [show (456:ℚ)=3*152 by norm_num,show (1083:ℚ)=3*361 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num),v3s,he1,he2]
  norm_num

lemma vc (hx : x ≠ 0) (hv : padicValRat 3 x ≤ -2 ∨ 0 < padicValRat 3 x) :
    padicValRat 3 (C x) = min (1+padicValRat 3 x) (1-2*padicValRat 3 x) := by
  have h1 := padicValRat.mul (p := 3) (q := 3) (by norm_num) hx
  have h2 := padicValRat.div (p := 3) (q := 456) (by norm_num) hx
  have h3 := padicValRat.div (p := 3) (q := 1083) (r := x^2) (by norm_num) (by positivity)
  rw [v3s] at h1
  rw [vc_const.1] at h2
  rw [vc_const.2,padicValRat.pow] at h3
  have h64 : 0 ≤ padicValRat 3 64 := un 64
  rcases hv with hv | hv
  · have hl := vadd 64 (456/x)
    have hm := vadd (64+456/x) (1083/x^2)
    rw [show C x = 3*x+(64+456/x+1083/x^2) by unfold C; ring,
      vmin (by omega) (by omega)]
    omega
  have hl := vadd (3*x) 64
  have hm := vadd (3*x+64) (456/x)
  unfold C
  rw [add_comm,vmin (by omega) (by omega)]
  omega

lemma vd (hv : padicValRat 3 x < 0) : padicValRat 3 (d x) = padicValRat 3 x-3 := by
  have hx : x ≠ 0 := by intro hh; rw [hh,padicValRat.zero] at hv; omega
  have h1 := padicValRat.div (p := 3) (q := 24) (by norm_num) hx
  have h2 := padicValRat.div (p := 3) (q := 1) (r := x^2) (by norm_num) (by positivity)
  rw [padicValRat.one,padicValRat.pow] at h2
  have h24 : 0 ≤ padicValRat 3 24 := un 24
  have h192 : 0 ≤ padicValRat 3 192 := un 192
  have hh : U (-(192+24/x+1/x^2)) :=
    ((U.add h192 (show U (24/x) by unfold U; omega)).add
      (show U (1/x^2) by unfold U; omega)).neg
  have hr := vmin hv (lt_of_lt_of_le hv hh)
  rw [show x + -(192+24/x+1/x^2) = x-192-24/x-1/x^2 by ring] at hr
  have hz : x-192-24/x-1/x^2 ≠ 0 := by intro he; rw [he,padicValRat.zero] at hr; omega
  unfold d
  rw [padicValRat.div hz (by norm_num),hr,v27,v3s]
  norm_num

set_option maxHeartbeats 600000 in
lemma unit_inc (hx : x ≠ 0) (hv : padicValRat 3 x = 0) :
    F x ≠ 0 ∧ padicValRat 3 (F x) = 0 ∧ padicValRat 3 (Q x) < padicValRat 3 (Q (F x)) := by
  have hr := r_unit hx hv
  obtain ⟨hs0,hs,hd⟩ := sd_unit hr
  have hc : B (C x-1) := by
    rw [cr,add_comm,add_sub_cancel_right]
    exact b3.mul (show U (R x) from hr.one.ge)
  have hvC := hc.one
  have hc0 := hc.nz
  have hc1 : 1+3*R x ≠ 0 := by rwa [← cr]
  have hf := ds (R x) hc1
  rw [← cr] at hf
  change F x = _ at hf
  have hq := dq (R x) hc1
  rw [← cr,cq hx] at hq
  change 27*Q (F x)*C x^6 = _ at hq
  have hg : 27*Q (F x)*C x^6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (qnz _)) (by positivity)
  have hz : D (R x) ≠ 0 := by intro he; apply hg; rw [hq,he]; ring
  have hu : (x^3-152*x-722)/x^3 ≠ 0 := by intro he; apply hg; rw [hq,he]; ring
  have hu' : 0 ≤ padicValRat 3 ((x^3-152*x-722)/x^3) := by
    have hh : U (x^3-152*x-722) := (((show U x from hv.ge).pow 3).sub
      ((show U 152 from un 152).mul (show U x from hv.ge))).sub (show U 722 from un 722)
    have hn := (div_ne_zero_iff.mp hu).1
    rw [padicValRat.div hn (by positivity),padicValRat.pow,hv,mul_zero,sub_zero]
    exact hh
  have hh := congrArg (padicValRat 3) hq
  rw [padicValRat.mul (mul_ne_zero (by norm_num) (qnz _)) (by positivity),
    padicValRat.mul (by norm_num) (qnz _),
    padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) (qnz _)) (pow_ne_zero 2 hu))
      (pow_ne_zero 2 hz),
    padicValRat.mul (mul_ne_zero (by norm_num) (qnz _)) (pow_ne_zero 2 hu),
    padicValRat.mul (by norm_num) (qnz _),padicValRat.pow,padicValRat.pow,padicValRat.pow] at hh
  have hd' := hd.resolve_left hz
  refine ⟨by rw [hf]; positivity,?_,by omega⟩
  rw [hf,padicValRat.div hs0 (by positivity),padicValRat.pow,hvC,hs]
  norm_num

def Good (x : ℚ) := x ≠ 0 ∧ (padicValRat 3 x = 0 ∨ padicValRat 3 x ≤ -2)
noncomputable def height (x : ℚ) := if padicValRat 3 x = 0 then (padicValRat 3 (Q x)).toNat
    else (-padicValRat 3 x).toNat

lemma Pt.good (h : Pt x) : Good (F x) := by
  by_cases he : padicValRat 3 x = 0
  · obtain ⟨hn,hu,_⟩ := unit_inc h.nz he
    exact ⟨hn,.inl hu⟩
  have hv : padicValRat 3 x ≤ -2 ∨ 0 < padicValRat 3 x := by
    rcases lt_or_gt_of_ne he with hl|hl
    · exact .inl (h.vxn hl)
    exact .inr hl
  have hc := vc h.nz hv
  have hf : padicValRat 3 (F x) ≤ -2 := by
    unfold F
    rw [vd (by omega)]
    omega
  exact ⟨by intro hh; rw [hh,padicValRat.zero] at hf; omega, .inr hf⟩

lemma higher (h : Good x) : height x < height (F x) := by
  obtain ⟨hx,hv|hv⟩ := h
  · obtain ⟨_,hn,hh⟩ := unit_inc hx hv
    have hu : U (Q x) := by
      have he : U x := hv.ge
      exact ((show U 4 from un 4).mul (he.pow 3)).add
        ((((show U 8 from un 8).mul he).add (show U 19 from un 19)).pow 2)
    unfold U at hu
    unfold height
    rw [ite_eq_left hv,ite_eq_left hn]
    omega
  have hc := vc hx (.inl hv)
  have hf : padicValRat 3 (F x) = padicValRat 3 x-2 := by
    unfold F
    rw [vd (by omega)]
    omega
  unfold height
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  omega

theorem classify (x y : ℚ) (h : y^2+8*x*y+19*y=x^3) : x=0 := by
  classical
  by_contra hx
  have he : y*(y+8*x+19)=x^3 := by linear_combination h
  have hp : Pt x := ⟨hx,_,e_to_q he⟩
  let P (n : ℕ) := ∃ a : ℚ, Pt a ∧ height (F a) = n
  have hP : ∃ n, P n := ⟨_,x,hp,rfl⟩
  obtain ⟨a,ha,heq⟩ := Nat.find_spec hP
  obtain ⟨w,hw,hw'⟩ := ha.lift
  have hm := Nat.find_min' hP (m := height (F w)) ⟨w,hw,rfl⟩
  have hi := higher hw.good
  rw [hw'] at hi
  omega

end Level19

namespace PlaneReduction

theorem no_nineteen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) : addOrderOf P ≠ 19 := by
  intro he
  obtain ⟨z,C,⟨h1,h2,h10,hz,hr⟩,h0⟩ := Plane19.necessary E P he
  obtain ⟨B,hB⟩ := Plane19.model z C h1 h2 h10 hz hr
  exact h0 (Level19.classify _ B hB)

end PlaneReduction
