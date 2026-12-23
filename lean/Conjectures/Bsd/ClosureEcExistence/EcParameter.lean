import Conjectures.Bsd.LfunctionRational.Part59

/-!
# Local parameter and torsion separation
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Parameter blob 61e53b57ab8aaf554091b816468e5b42dda3a2ac.
-- Explicit ultrametric and real-power proofs; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

private lemma param_key {a b : ℤ} {x y u v X Y m t : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y) (ht : t = y-m*x) :
    -(x*v*Y + u*y*Y - X*y*v) = 2*a*m*t - 3*b*m^2 := by
  have dy : y = m*x + t := by rw [ht]; ring
  have dv : v = m*u + t := by linear_combination h.slope - ht
  have dY : Y = -(m*X + t) := by linear_combination h.last + ht
  have prod := h.prod hxy
  have pair := h.pair
  rw [←ht] at prod pair
  rw [dy,dv,dY]
  linear_combination 3*m^2*prod + 2*m*t*pair + t^2*h.sum

private lemma small_power {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (k : ℕ) :
    r^(k+1) < 1 := by
  calc
    _ = r * r^k := by rw [pow_succ,mul_comm]
    _ ≤ r*1 := mul_le_mul_of_nonneg_left
      (by simpa only [one_pow] using pow_le_pow_left₀ hr0 hr.le k) hr0
    _ < 1 := by simpa only [mul_one] using hr

private lemma close_norm_eq (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V]
    {a b : ℂ} (hd : V (a-b) < V a) : V a = V b := by
  rcases (Mist.Ultra.sub V a b).2.1 with hb|he
  · have h : V (a-b+b) ≤ max (V (a-b)) (V b) := Mist.Ultra.na _ _
    rw [sub_add_cancel,max_eq_left hb] at h
    exact ((not_lt_of_ge h) hd).elim
  · exact he

private lemma param_bound {a b : ℤ} {x y u v X Y m : ℂ}
    (h : Chord a x y u v X Y m) (hxy : On a b x y)
    (V : AbsoluteValue ℂ ℝ) [Mist.Ultra V] (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hx : 1 ≤ r^2 * V x) (hu : 1 ≤ r^2 * V u) (hX : 1 ≤ r^2 * V X)
    (hy : V y ^2 = V x^3) (hv : V v ^2 = V u^3) (hY : V Y ^2 = V X^3) :
    V (x/y + u/v - X/Y) ≤ r^5 := by
  have r2lt : r^2 < 1 := small_power hr0 hr 1
  have large {z : ℂ} (hz : 1 ≤ r^2*V z) : 1 < V z := by
    by_contra! h
    have hle := mul_le_mul_of_nonneg_left h (sq_nonneg r)
    rw [mul_one] at hle
    exact (not_lt_of_ge (hz.trans hle)) r2lt
  have nonzero_y {z t : ℂ} (hz : 1 ≤ r^2*V z)
      (ht : V t^2 = V z^3) : t ≠ 0 := by
    intro he
    have ht' : (0:ℝ) = V z^3 := by simpa [he] using ht
    exact (ne_of_gt (pow_pos (zero_lt_one.trans (large hz)) 3)) ht'.symm
  obtain ⟨ny,nv,nY⟩ : y ≠ 0 ∧ v ≠ 0 ∧ Y ≠ 0 :=
    ⟨nonzero_y hx hy,nonzero_y hu hv,nonzero_y hX hY⟩
  obtain ⟨t,ht⟩ : ∃ t, t = y-m*x := ⟨_,rfl⟩
  rw [show x/y + u/v - X/Y = -(2*a*m*t - 3*b*m^2)/(y*v*Y) by
    rw [←param_key h hxy ht]
    field_simp]
  have prod := h.prod hxy
  rw [←ht] at prod
  have largeProd : 1 < V (x*u*X) := by
    rw [map_mul,map_mul]
    calc
      1 < V x := large hx
      _ = V x*1 := by rw [mul_one]
      _ ≤ V x*V u := mul_le_mul_of_nonneg_left (large hu).le (V.nonneg _)
      _ = V x*V u*1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (large hX).le (mul_nonneg (V.nonneg _) (V.nonneg _))
  have tt : t^2 = x*u*X + (b:ℂ) := by linear_combination -prod
  have q0 := (Mist.Ultra.add V (x*u*X) (b:ℂ)).2.2.resolve_left
    (not_le_of_gt ((Mist.Ultra.int V b).trans_lt largeProd))
  rw [←tt,map_pow,map_mul,map_mul] at q0
  have q : V t^2 = V x*V u*V X := q0
  have p : V (y*v*Y) = V t^3 := by
    apply (pow_left_inj₀ (V.nonneg _) (pow_nonneg (V.nonneg _) 3) (by decide : 2 ≠ 0)).mp
    calc
      _ = V y^2 * V v^2 * V Y^2 := by rw [map_mul,map_mul]; ring
      _ = (V x*V u*V X)^3 := by rw [hy,hv,hY]; ring
      _ = _ := by rw [←q]; ring
  have pairBound {z z' : ℂ} (hz : 1 ≤ r^2*V z) (hz' : 1 ≤ r^2*V z') :
      1 ≤ r^4*V z*V z' := by
    calc
      _ ≤ (r^2*V z)*(r^2*V z') := by
        simpa only [one_mul] using mul_le_mul hz hz' zero_le_one (zero_le_one.trans hz)
      _ = _ := by ring
  have bx : V x ≤ (r^2*V t)^2 := by
    calc
      V x = V x*1 := by rw [mul_one]
      _ ≤ V x*(r^4*V u*V X) := mul_le_mul_of_nonneg_left (pairBound hu hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bu : V u ≤ (r^2*V t)^2 := by
    calc
      V u = V u*1 := by rw [mul_one]
      _ ≤ V u*(r^4*V x*V X) := mul_le_mul_of_nonneg_left (pairBound hx hX) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have bX : V X ≤ (r^2*V t)^2 := by
    calc
      V X = V X*1 := by rw [mul_one]
      _ ≤ V X*(r^4*V x*V u) := mul_le_mul_of_nonneg_left (pairBound hx hu) (V.nonneg _)
      _ = _ := by rw [mul_pow,q]; ring
  have sm : m^2 = X+x+u := by linear_combination -h.sum
  have hm : V m^2 ≤ max (max (V X) (V x)) (V u) := by
    rw [←map_pow,sm]
    have hinner : V (X+x) ≤ max (V X) (V x) := Mist.Ultra.na _ _
    have hout : V (X+x+u) ≤ max (V (X+x)) (V u) := Mist.Ultra.na _ _
    exact hout.trans (max_le_max hinner le_rfl)
  have b1 : V m ≤ r^2*V t :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (sq_nonneg r) (V.nonneg t)) (hm.trans (max_le (max_le bX bx) bu))
  have triple : 1 ≤ (r^2*V x)*(r^2*V u)*(r^2*V X) := by
    have hxu : 1 ≤ (r^2*V x)*(r^2*V u) := by
      simpa only [one_mul] using mul_le_mul hx hu zero_le_one (zero_le_one.trans hx)
    simpa only [one_mul] using mul_le_mul hxu hX zero_le_one (zero_le_one.trans hxu)
  have hs : (1:ℝ)^2 ≤ (r^3*V t)^2 := by
    rw [one_pow,mul_pow,q]
    convert triple using 1
    ring
  have b2 : 1 ≤ r^3*V t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (pow_nonneg hr0 3) (V.nonneg t)) hs
  have tpos : 0 < V t := by
    apply lt_of_le_of_ne (V.nonneg _)
    intro he
    rw [←he,mul_zero] at b2
    norm_num at b2
  have hAc : V ((2:ℂ)*a) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 2) (Mist.Ultra.int V a) (V.nonneg _) zero_le_one
  have hBc : V ((3:ℂ)*b) ≤ 1 := by
    rw [map_mul]
    simpa using mul_le_mul (Mist.Ultra.num V 3) (Mist.Ultra.int V b) (V.nonneg _) zero_le_one
  have hmT : V m ≤ V t := b1.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right r2lt.le (V.nonneg t))
  have hm1 : V m*V t ≤ r^2*(V t)^2 := by
    calc
      _ ≤ (r^2*V t)*V t := mul_le_mul_of_nonneg_right b1 (V.nonneg _)
      _ = _ := by ring
  have hm2 : V m^2 ≤ r^2*(V t)^2 := by
    calc
      _ = V m*V m := sq _
      _ ≤ V m*V t := mul_le_mul_of_nonneg_left hmT (V.nonneg _)
      _ ≤ _ := hm1
  have hA : V (2*a*m*t) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_mul]
    calc
      _ ≤ (1*V m)*V t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAc (V.nonneg m)) (V.nonneg t)
      _ ≤ _ := by simpa only [one_mul] using hm1
  have hB : V (3*b*m^2) ≤ r^2*(V t)^2 := by
    rw [map_mul,map_pow]
    calc
      _ ≤ 1*V m^2 := mul_le_mul_of_nonneg_right hBc (sq_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hm2
  have hnum : V (2*a*m*t - 3*b*m^2) ≤ max (V (2*a*m*t)) (V (3*b*m^2)) := by
    simpa only [sub_eq_add_neg,V.map_neg] using
      (show V (2*a*m*t + -(3*b*m^2)) ≤
        max (V (2*a*m*t)) (V (-(3*b*m^2))) from Mist.Ultra.na _ _)
  rw [map_div₀,V.map_neg,p]
  apply (div_le_iff₀ (pow_pos tpos 3)).mpr
  calc
    _ ≤ _ := hnum
    _ ≤ r^2*(V t)^2 := max_le hA hB
    _ = r^2*(V t)^2 * 1 := by rw [mul_one]
    _ ≤ r^2*(V t)^2 * (r^3*V t) :=
      mul_le_mul_of_nonneg_left b2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

variable (E : Model) (w : World)

def param (P) := E.T.x P / E.T.y P

@[simp] lemma param_zero : E.param 0 = 0 := by simp [param]
@[simp] lemma param_neg (P) : E.param (-P) = -E.param P := by simp [param,div_neg]

section

variable [Mist.Ultra w.v]

private lemma small_coords {P : Pt} (ne : P ≠ 0) (hp : E.rho w P < 1) :
    E.rho w P^2 * w.v (E.T.x P) = 1 ∧ E.rho w P^3 * w.v (E.T.y P) = 1 := by
  have hx := E.rho_x w ne
  have hy := E.rho_y w ne
  have h2 : E.rho w P^2 < 1 := small_power (E.rho_nonneg w P) hp 1
  have h3 : E.rho w P^3 < 1 := small_power (E.rho_nonneg w P) hp 2
  have xgt : 1 < w.v (E.T.x P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hx
    exact h2.ne hx
  have ygt : 1 < w.v (E.T.y P) := by
    by_contra! h
    rw [max_eq_left h,mul_one] at hy
    exact h3.ne hy
  exact ⟨by simpa only [max_eq_right xgt.le] using hx,
    by simpa only [max_eq_right ygt.le] using hy⟩

lemma v_param {P} (hp : E.rho w P < 1) : w.v (E.param P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  obtain ⟨hx,hy⟩ := small_coords E w ne hp
  have hy0 : w.v (E.T.y P) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hy
    norm_num at hy
  rw [param,map_div₀]
  apply (div_eq_iff hy0).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 (E.rho_pos w ne).ne')
  calc
    _ = 1 := hx
    _ = _ := by rw [←hy]; ring

lemma param_add {P Q} {r : ℝ} (hp : E.rho w P ≤ r) (hq : E.rho w Q ≤ r) (hr : r < 1) :
    w.v (E.param P + E.param Q - E.param (P+Q)) ≤ r^5 := by
  have hr0 := (E.rho_nonneg w P).trans hp
  rcases eq_or_ne P 0 with rfl|np
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne Q 0 with rfl|nq
  · simpa using pow_nonneg hr0 5
  rcases eq_or_ne (P+Q) 0 with e|ne
  · rw [e,eq_neg_of_add_eq_zero_left e]
    simpa using pow_nonneg hr0 5
  have bounds {S} (h : E.rho w S ≤ r) (n : S ≠ 0) :
      1 ≤ r^2 * w.v (E.T.x S) ∧ w.v (E.T.y S)^2 = w.v (E.T.x S)^3 := by
    obtain ⟨hx,hy⟩ := small_coords E w n (h.trans_lt hr)
    have hs := pow_le_pow_left₀ (E.rho_nonneg w S) h 2
    refine ⟨hx.symm.trans_le (mul_le_mul_of_nonneg_right hs (w.v.nonneg _)),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 6 (E.rho_pos w n).ne')
    calc
      _ = (E.rho w S^3 * w.v (E.T.y S))^2 := by ring
      _ = 1 := by rw [hy,one_pow]
      _ = (E.rho w S^2 * w.v (E.T.x S))^3 := by rw [hx,one_pow]
      _ = _ := by ring
  obtain ⟨x,y⟩ := bounds hp np
  obtain ⟨u,v⟩ := bounds hq nq
  obtain ⟨X,Y⟩ := bounds ((E.rho_ultra w P Q).trans (max_le hp hq)) ne
  exact param_bound (E.chord np nq ne) (E.on np) _ _ hr0 hr x u X y v Y

lemma param_nsmul {P} (hp : E.rho w P < 1) (n : ℕ) :
    w.v (n * E.param P - E.param (n • P)) ≤ E.rho w P ^ 5 := by
  induction n with
  | zero => simpa using pow_nonneg (E.rho_nonneg w P) 5
  | succ n ih =>
    have b := E.param_add w (E.rho_nsmul_le w n P) le_rfl hp
    rw [Nat.cast_succ,succ_nsmul]
    rw [show (n+1)*E.param P - E.param (n • P+P) =
      (n * E.param P - E.param (n • P)) +
        (E.param (n • P) + E.param P - E.param (n • P+P)) by ring]
    exact (Mist.Ultra.na _ _).trans (max_le ih b)

lemma rho_exact {P} (n : ℕ) (h : E.rho w P ^ 4 < w.v (n:ℂ)) :
    E.rho w (n • P) = w.v (n:ℂ) * E.rho w P := by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have hp : E.rho w P < 1 := by
    by_contra! hp
    have h4 : 1 ≤ E.rho w P ^ 4 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hp 4
    exact (not_lt_of_ge ((Mist.Ultra.nat w.v n).trans h4)) h
  have herr := E.param_nsmul w hp n
  have hv : E.rho w P ^ 5 < w.v ((n:ℂ)*E.param P) := by
    rw [map_mul,E.v_param w hp]
    calc
      _ = E.rho w P^4 * E.rho w P := by ring
      _ < _ := mul_lt_mul_of_pos_right h (E.rho_pos w ne)
  have he := close_norm_eq w.v (herr.trans_lt hv)
  rw [map_mul,E.v_param w hp,E.v_param w ((E.rho_nsmul_le w n P).trans_lt hp)] at he
  exact he.symm

lemma rho_unit {P} (hp : E.rho w P < 1) {n : ℕ} (hn : w.v (n:ℂ) = 1) :
    E.rho w (n • P) = E.rho w P := by
  have h4 : E.rho w P ^ 4 < w.v (n:ℂ) := by
    rw [hn]
    exact small_power (E.rho_nonneg w P) hp 3
  rw [E.rho_exact w n h4,hn,one_mul]

lemma rho_grid_unit {P} {n : ℕ} (hn : w.v (n:ℂ) = 1) (h : P ∈ grid n) (ne : P ≠ 0) :
    E.rho w P = 1 := by
  by_contra b
  have hp := (E.rho_le_one w P).lt_of_ne b
  have he := E.rho_unit w hp hn
  rw [mem_grid.mp h,rho_zero] at he
  exact (E.rho_pos w ne).ne' he.symm

end

lemma rho_grid {P} {n : ℕ} (hn : 0 < n) (h : P ∈ grid n) (ne : P ≠ 0) :
    1 ≤ n * E.rho w P := by
  cases w with
  | inf g =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [rho_inf]
    exact norm_grid (mem_grid.mpr (by rw [← map_nsmul,mem_grid.mp h,map_zero])) (by simpa)
  | fin e =>
    by_contra b
    have unit := (World.fin e).v_nat_both n hn.ne'
    have npos : 0 < (n:ℝ) := by exact_mod_cast hn
    have hr : E.rho (.fin e) P < (n:ℝ)⁻¹ := by
      rw [←one_div]
      apply (lt_div_iff₀ npos).mpr
      simpa only [mul_comm] using lt_of_not_ge b
    have hpow : E.rho (.fin e) P ^ 4 ≤ E.rho (.fin e) P := by
      have h3 : E.rho (.fin e) P ^ 3 ≤ 1 := by
        simpa only [one_pow] using
          pow_le_pow_left₀ (E.rho_nonneg (.fin e) P) (E.rho_le_one (.fin e) P) 3
      calc
        _ = E.rho (.fin e) P * E.rho (.fin e) P^3 := by ring
        _ ≤ E.rho (.fin e) P * 1 := mul_le_mul_of_nonneg_left h3 (E.rho_nonneg (.fin e) P)
        _ = _ := mul_one _
    have hstrict := hpow.trans_lt (hr.trans_le unit.2.1)
    have he := E.rho_exact (.fin e) n hstrict
    rw [mem_grid.mp h,rho_zero] at he
    have hvpos := (inv_pos.mpr npos).trans_le unit.2.1
    exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') he.symm

variable {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma rho_exact_deep {P} (hp : E.rho (.fin e) P ^ 4 < (p.val:ℝ)⁻¹) (n : ℕ) :
    E.rho (.fin e) (n • P) = (World.fin e).v (n:ℂ) * E.rho (.fin e) P := by
  have pp := p.prop.one_lt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    by_cases d : p.val ∣ n
    · obtain ⟨m,rfl⟩ := d
      have lt : m < p.val*m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) pp
      have hdeepm : E.rho (.fin e) (m • P)^4 < (World.fin e).v (p.val:ℂ) := by
        rw [World.v_p]
        exact (pow_le_pow_left₀ (E.rho_nonneg (.fin e) (m • P))
          (E.rho_nsmul_le (.fin e) m P) 4).trans_lt hp
      rw [mul_smul,E.rho_exact (.fin e) p.val hdeepm,ih m lt,Nat.cast_mul,map_mul,mul_assoc]
    · apply E.rho_exact
      rw [(World.v_nat_unit e n).mpr d]
      have pp' : 1 < (p.val:ℝ) := by exact_mod_cast pp
      exact hp.trans_le (by
        rw [←one_div]
        exact (div_le_one (zero_lt_one.trans pp')).mpr pp'.le)

lemma rho_tors {P} (ne : P ≠ 0) (ht : IsOfFinAddOrder P) :
    (p.val:ℝ)⁻¹ ≤ E.rho (.fin e) P ^ 4 := by
  by_contra! lt
  have h := E.rho_exact_deep e lt (addOrderOf P)
  rw [addOrderOf_nsmul_eq_zero,rho_zero] at h
  have unit := (World.fin e).v_nat_both _ ht.addOrderOf_pos.ne'
  have npos : 0 < (addOrderOf P:ℝ) := by exact_mod_cast ht.addOrderOf_pos
  have hvpos := (inv_pos.mpr npos).trans_le unit.2.1
  exact (mul_ne_zero hvpos.ne' (E.rho_pos (.fin e) ne).ne') h.symm

end OAI.NumberTheory.RankCircuits.EC.Model
