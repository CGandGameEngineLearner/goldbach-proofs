import Conjectures.CenterManuscripts.PlaneMazurBound.Trace17
import Conjectures.CenterManuscripts.PlaneMazurBound.Orbit

namespace Plane17
def Distances (z : ℕ → ℚ) (d : ℤ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ 8 → 1 ≤ j → j ≤ 8 → i ≠ j →
    z i ≠ z j ∧ padicValRat 5 (z i - z j) = ((min i j : ℕ) - 1 : ℤ)*d

theorem trace_pole {z : ℕ → ℚ} {d : ℤ} (hd : 0 < d) (h : Distances z d) :
    4 * (traceX z - 8) - 11 ≠ 0 ∧ 4 * (traceX z - 8) - 11 ≠ 17 := by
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
  have aux (i j k : ℕ) (hi : 1 ≤ i ∧ i ≤ 8) (hj : 1 ≤ j ∧ j ≤ 8)
      (hk : 1 ≤ k ∧ k ≤ 8) (hij : i ≠ j) (hik : i ≠ k) :
      padicValRat 5 ((z i - z j) / (z i - z k)) =
      ((min i j : ℕ) - 1 : ℤ)*d - ((min i k : ℕ) - 1 : ℤ)*d := by
    obtain ⟨h1,e⟩ := h i j hi.1 hi.2 hj.1 hj.2 hij
    obtain ⟨h2,f⟩ := h i k hi.1 hi.2 hk.1 hk.2 hik
    rw [padicValRat.div (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2),e,f]
  have h1 : good ((z 1 - z 5) / (z 1 - z 2)) := by
    unfold good
    rw [aux 1 5 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h2 : good ((z 2 - z 7) / (z 2 - z 4)) := by
    unfold good
    rw [aux 2 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h3 : good ((z 3 - z 2) / (z 3 - z 6)) := by
    unfold good
    rw [aux 3 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h4 : good ((z 4 - z 3) / (z 4 - z 8)) := by
    unfold good
    rw [aux 4 3 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h5 : good ((z 5 - z 8) / (z 5 - z 7)) := by
    unfold good
    rw [aux 5 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h6 : good ((z 6 - z 4) / (z 6 - z 5)) := by
    unfold good
    rw [aux 6 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have h7 : ¬ good ((z 7 - z 1) / (z 7 - z 3)) := by
    unfold good
    rw [aux 7 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  have h8 : good ((z 8 - z 6) / (z 8 - z 1)) := by
    unfold good
    rw [aux 8 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
    omega
  have bad : ¬good (traceX z) := by
    intro ht
    have hh := add (add ht (neg h8)) (neg (add (add (add (add (add h1 h2) h3) h4) h5) h6))
    unfold traceX at hh
    apply h7
    convert hh using 1
    ring
  have sub (m : ℕ) (hm : 0 < m) : good (m / (4:ℚ)) := by
    have he : padicValRat 5 (4:ℚ) = 0 := by
      have e := @padicValRat.of_nat 5 4
      norm_num only [Nat.cast_ofNat] at e
      rw [e,multiplicity_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ (4:ℕ)),Nat.cast_zero]
    unfold good
    rw [padicValRat.div (by positivity) (by norm_num),he,sub_zero]
    exact lt_of_lt_of_le (by omega : -(2*d) < 0) (zero_le_padicValRat_of_nat m)
  constructor
  · intro h0
    apply bad
    rw [show traceX z = ((43:ℕ) : ℚ) / 4 by norm_num; linarith only [h0]]
    exact sub 43 (by decide)
  · intro h0
    apply bad
    rw [show traceX z = ((60:ℕ) : ℚ) / 4 by norm_num; linarith only [h0]]
    exact sub 60 (by decide)

end Plane17

namespace Plane17
open PlaneWard WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

/-- Normalize relative to a generator selected at five. -/
theorem prepare {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 17 →+ E.toAffine.Point) (hf : Function.Injective f) :
    letI : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
    ∃ g : ZMod 17 →+ E.toAffine.Point, Function.Injective g ∧
    ∃ d : ℤ, 0 < d ∧ Distances (normalized g) d := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter (n := 17) (by decide) (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  have he (i j) (h : Valid i j) : ((x i - x j : ℤ) : ℚ) = a * diff f i j :=
    hx i j h.1 h.2.1
  have hn (i j) (h : Valid i j) : x i - x j ≠ 0 := by
    intro e
    have hm := he i j h
    rw [e,Int.cast_zero] at hm
    exact mul_ne_zero ha (diff_ne f hf h) hm.symm
  obtain ⟨u,hu,d,hd⟩ := progression (by decide) f hf x ha he 5 (h0 5 (by decide))
  have hdpos := step_pos (by decide : 7 ≤ 17) hn (by decide : 2*5+1 < 17) hu hd
  let g : ZMod 17 →+ E.toAffine.Point :=
    ⟨⟨fun i => f (i*u),by simp⟩,fun i j => by simp [add_mul]⟩
  have hg : Function.Injective g := by
    intro i j heq
    exact mul_right_cancel₀ hu (hf heq)
  refine ⟨g,hg,d,by exact_mod_cast hdpos,?_⟩
  have pair (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) :
      diff g i j ≠ 0 ∧ padicValRat 5 (diff g i j) = ((i:ℤ)-1)*d - padicValRat 5 a := by
    have h := Spectrum.pair hu hi hij (by omega)
    have e := congrArg (padicValRat 5) (he _ _ h)
    have nz := diff_ne f hf h
    rw [padicValRat.of_int,hd i j hi hij (by omega),padicValRat.mul ha nz] at e
    simp only [nsmul_eq_mul] at nz e
    change diff f ((i : ZMod 17)*u) ((j : ZMod 17)*u) ≠ 0 ∧
      padicValRat 5 (diff f ((i : ZMod 17)*u) ((j : ZMod 17)*u)) = _
    rw [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_one] at e
    exact ⟨nz, by linarith only [e]⟩
  have base : diff g 2 1 ≠ 0 ∧ padicValRat 5 (diff g 2 1) = -padicValRat 5 a := by
    have h := pair 1 2 (by decide) (by decide) (by decide)
    rw [show diff g 2 1 = -diff g 1 2 by unfold diff; ring,neg_ne_zero,padicValRat.neg]
    norm_num at h
    exact h
  have inc (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) :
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
  z 1 = 0 ∧ z 2 = 1 ∧ z 9 = z 8 ∧
  (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 8 → z i ≠ z j) ∧
  (∀ i : ℕ, 3 ≤ i → i ≤ 8 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))

theorem short_data {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 17 →+ E.toAffine.Point) (hf : Function.Injective f) :
    ∃ (z : ℕ → ℚ) (C : ℚ) (d : ℤ), 0 < d ∧ Distances z d ∧ Constraints z C := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  obtain ⟨g,hg,d,hd,hdist⟩ := prepare f hf
  have hd0 : diff g 2 1 ≠ 0 := by
    intro e
    have ht := (hdist 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    simp [normalized,e] at ht
  refine ⟨normalized g,4 * (Y (g 1))^2 / diff g 2 1 ^ 3,d,hd,hdist,?_,?_,?_,?_,?_⟩
  · simp [normalized,diff]
  · simpa only [normalized,Nat.cast_ofNat] using div_self hd0
  · have eq : X (-(g 8)) = X (g 8) := by
      cases g 8 with
      | zero => rfl
      | some x y h => simp [Point.neg_some,X]
    unfold normalized diff
    rw [show ((9 : ℕ) : ZMod 17) = -((8 : ℕ) : ZMod 17) by decide +kernel, map_neg]
    norm_num only [Nat.cast_ofNat]
    rw [eq]
  · intro i j ha hb hc
    exact (hdist i j ha (by omega) (by omega) hc hb.ne).1
  · intro i ha hb
    have good : ∀ j ∈ Finset.Icc (3:ℕ) 8, Valid (j : ZMod 17) 1 := by
      unfold Valid
      decide +kernel
    exact recurrence g hg hd0 (by decide +kernel) i (by omega)
      (good i (Finset.mem_Icc.mpr ⟨ha,hb⟩))

end Plane17

namespace Plane17
open PlaneWard WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem necessary (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 17) : ∃ (z : ℕ → ℚ) (C : ℚ),
    Constraints z C ∧ 4 * (traceX z - 8) - 11 ≠ 0 ∧ 4 * (traceX z - 8) - 11 ≠ 17 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = 17 := (e.addOrderOf_eq P).trans ho
  obtain ⟨z,C,d,hd,hz,h⟩ := short_data (orbitMap (e P) hq) (orbit_injective _ hq)
  exact ⟨z,C,h,trace_pole hd hz⟩

end Plane17

namespace Level17

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

-- Duplication on the x coordinate factors through the two maps C and d.
def q (x : ℚ) := x^2 + 30*x + 289
def C (x : ℚ) := q x / x
def d (c : ℚ) := (c^2 - 60*c - 256) / (4*c)
def F (x : ℚ) := d (C x)

structure Pt (x : ℚ) : Prop where
  pos : 0 < x
  ne : x ≠ 17
  eqn : ∃ y : ℚ, y^2 = x * q x

structure SP (x : ℚ) : Prop where
  pos : 0 < x
  sq : IsSquare x
  sqQ : IsSquare (q x)

lemma as_sq {a : ℚ} (h : IsSquare a) : ∃ t : ℚ, a = t^2 := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by rw [pow_two, ← ht]⟩

lemma qid (x : ℚ) : q x = (x+15)^2 + 64 := by unfold q; ring

lemma qpos (x : ℚ) : 0 < q x := by rw [qid]; positivity

lemma cv (h : 0 < x) : 0 < C x := div_pos (qpos x) h

lemma fval (h : 0 < x) : F x = (x^2 - 289)^2 / (4*x*q x) := by
  have hq := qpos x
  unfold F d C
  field_simp
  unfold q
  ring

lemma v17 {p : ℕ} [Fact p.Prime] (hp : p ≠ 17) : padicValRat p 17 = 0 := by
  have h17f : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hi := multiplicity_primes hp
  have hh := padicValRat.of_nat (n := 17) (p := p)
  rw [hi] at hh
  simpa using hh

lemma v17s : padicValRat 17 17 = 1 := by
  simpa using (padicValRat.self (p := 17) (by decide))

lemma n17 (h : IsSquare x) : x ≠ 17 := by
  rintro rfl
  have hv := (Rat.isSquare_iff_even_factorization.mp h).2 17 (by decide)
  rw [v17s,Int.even_iff] at hv
  omega

lemma SP.pt (h : SP x) : Pt x := by
  obtain ⟨a,ha⟩ := as_sq h.sq
  obtain ⟨b,hb⟩ := as_sq h.sqQ
  refine ⟨h.pos, n17 h.sq, a*b, ?_⟩
  rw [mul_pow, ← ha, ← hb]

lemma Pt.nz (h : Pt x) : x^2 - 289 ≠ 0 := by
  intro he
  have : (x-17)*(x+17) = 0 := by linear_combination he
  exact h.ne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith [h.pos])))

lemma Pt.image (h : Pt x) : SP (F x) := by
  obtain ⟨y,hy⟩ := h.eqn
  have hp := h.pos
  have hq := qpos x
  have hn := h.nz
  refine ⟨?_,?_,?_⟩
  · rw [fval hp]
    exact div_pos (sq_pos_of_ne_zero hn) (by positivity)
  · refine ⟨(x^2-289)/(2*y), ?_⟩
    rw [fval hp, ← pow_two, div_pow, mul_pow, hy]
    ring
  · have hc := cv hp
    refine ⟨((C x)^2+256)/(4*C x), ?_⟩
    rw [qid]
    unfold F d
    field_simp
    ring

lemma Pt.of_sq (h : Pt x) (hx : IsSquare x) : SP x := by
  obtain ⟨y,hy⟩ := h.eqn
  obtain ⟨r,hr⟩ := as_sq hx
  have hr0 : r ≠ 0 := by intro h0; rw [h0] at hr; linarith [h.pos]
  refine ⟨h.pos,hx,y/r,?_⟩
  rw [← pow_two, div_pow, hy, ← hr]
  have hp := h.pos
  field_simp

lemma v2 (hp : p ≠ 2) : padicValRat p 2 = 0 := by
  have hi := multiplicity_primes hp
  have hh := padicValRat.of_nat (n := 2) (p := p)
  rw [hi] at hh
  simpa using hh

lemma v2s : padicValRat 2 2 = 1 := by
  simpa using (padicValRat.self (p := 2) (by decide))

omit [Fact p.Prime] in
lemma vpn (a : ℕ) : 0 ≤ padicValRat p a := zero_le_padicValRat_of_nat a

lemma v289 (hp : p ≠ 17) : padicValRat p 289 = 0 := by
  rw [show (289:ℚ) = 17^2 by norm_num, padicValRat.pow, v17 hp, mul_zero]

lemma vq (hp : p ≠ 17) (hx : 0 < x) (hn : padicValRat p x ≠ 0) :
    padicValRat p (q x) = min (2 * padicValRat p x) 0 := by
  have hv := v289 hp
  have hl : 0 ≤ padicValRat p 30 := by simpa using vpn (p := p) 30
  have hm : padicValRat p (30*x) = padicValRat p 30 + padicValRat p x :=
    padicValRat.mul (by norm_num) hx.ne'
  have hs : padicValRat p (x^2) = 2 * padicValRat p x := by rw [padicValRat.pow]; norm_num
  unfold q
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hf := padicValRat.add_eq_of_lt (p := p) (q := x^2) (r := 30*x)
      (by positivity) (by positivity) (by positivity) (by omega)
    rw [padicValRat.add_eq_of_lt (p := p) (by positivity) (by positivity)
      (by positivity) (by omega), hf, hs]
    omega
  · have hf := padicValRat.min_le_padicValRat_add (p := p) (q := x^2) (r := 30*x)
      (by positivity)
    rw [add_comm, padicValRat.add_eq_of_lt (p := p) (by positivity) (by positivity)
      (by positivity) (by omega)]
    omega

lemma Pt.sc (h : Pt x) : IsSquare x ∨ IsSquare (x/17) := by
  obtain ⟨y,hy⟩ := h.eqn
  have hev (p : ℕ) (hp : p.Prime) (h17 : p ≠ 17) : Even (padicValRat p x) := by
    have hfact := Fact.mk hp
    by_cases h0 : padicValRat p x = 0
    · rw [h0]; exact ⟨0,by norm_num⟩
    have hh := congrArg (padicValRat p) hy
    rw [padicValRat.pow, padicValRat.mul h.pos.ne' (qpos x).ne', vq h17 h.pos h0] at hh
    rw [Int.even_iff]
    omega
  by_cases h17 : Even (padicValRat 17 x)
  · left
    refine Rat.isSquare_iff_even_factorization.mpr ⟨h.pos.le,fun p hp => ?_⟩
    by_cases he : p = 17
    · rwa [he]
    exact hev p hp he
  right
  refine Rat.isSquare_iff_even_factorization.mpr ⟨div_nonneg h.pos.le (by norm_num),fun p hp => ?_⟩
  have hfact := Fact.mk hp
  rw [padicValRat.div h.pos.ne' (by norm_num)]
  by_cases he : p = 17
  · rw [he,v17s,Int.even_iff]
    rw [Int.even_iff] at h17
    omega
  rw [v17 he, sub_zero]
  exact hev p hp he

lemma odd_square {a : ℤ} (ha : ¬2 ∣ a) : ∃ k : ℤ, a^2 = 1 + 8*k := by
  have hh : Odd a := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp ha)
  obtain ⟨b,rfl⟩ := hh
  rcases Int.even_or_odd b with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨k*(2*k+1), by ring⟩
  · exact ⟨(k+1)*(2*k+1), by ring⟩

lemma unit_square (h : padicValRat 2 x = 0) (hn : x ≠ 0) : 3 ≤ padicValRat 2 (x^2+15) := by
  have hn' : x.num ≠ 0 := Rat.num_ne_zero.mpr hn
  have hd : x.den ≠ 0 := x.den_nz
  have hc := x.num_or_den_zero_padicVal Nat.prime_two
  rw [padicValRat_def] at h
  have hu : padicValInt 2 x.num = 0 := by omega
  have hv : multiplicity 2 x.den = 0 := by omega
  have ho : ¬2 ∣ x.num := by
    simpa [hn'] using (padicValInt.eq_zero_iff.mp hu)
  have ho' : ¬2 ∣ (x.den : ℤ) := by
    have : ¬2 ∣ x.den := mt (dvd_iff_multiplicity_ne_zero hd).mp (not_not.mpr hv)
    exact_mod_cast this
  obtain ⟨k,hk⟩ := odd_square ho
  obtain ⟨l,hl⟩ := odd_square ho'
  let a := x.num^2 + 15*(x.den : ℤ)^2
  have hdv : (↑(2:ℕ) : ℤ)^3 ∣ a := by
    refine ⟨2+k+15*l, ?_⟩
    dsimp [a]
    rw [hk,hl]
    ring
  have ha : a ≠ 0 := by
    unfold a
    have ht : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
    positivity
  have ht := ((padicValInt_dvd_iff (p := 2) 3 a).mp hdv).resolve_left ha
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hd' : (x.den:ℚ) ≠ 0 := by exact_mod_cast hd
  have e : x^2+15 = (a:ℚ)/(x.den:ℚ)^2 := by
    conv_lhs => rw [← x.num_div_den]
    dsimp [a]
    push_cast
    field_simp
  rw [e,padicValRat.div ha' (by positivity),padicValRat.pow,padicValRat.of_nat,
    padicValRat.of_int,hv]
  omega

lemma sunit (hx : IsSquare x) (hn : 0 < x) (h : padicValRat 2 x = 0) :
    3 ≤ padicValRat 2 (x+15) := by
  obtain ⟨r,rfl⟩ := as_sq hx
  rw [padicValRat.pow] at h
  exact unit_square (by omega) (by intro e; rw [e] at hn; norm_num at hn)

lemma vv4 : padicValRat p 4 = 2 * padicValRat p 2 := by
  rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow]
  norm_num

lemma vv256 : padicValRat p 256 = 8 * padicValRat p 2 := by
  rw [show (256:ℚ) = 2^8 by norm_num,padicValRat.pow]
  norm_num

lemma v15 : padicValRat 2 15 = 0 := by
  have hh := padicValRat.of_int (p := 2) (z := 15)
  rw [padicValInt.eq_zero_of_not_dvd (by norm_num)] at hh
  simpa using hh

-- A positive preimage under d has even valuation at every prime.
lemma SP.scaux (h : SP x) (p : ℕ) (hp : p.Prime)
    (c : ℚ) (hc : 0 < c) (he : c - 256/c = 4*(x+15)) :
    Even (padicValRat p c) := by
  have hfact := Fact.mk hp
  have hf := (Rat.isSquare_iff_even_factorization.mp h.sq).2 p hp
  rw [Int.even_iff] at hf
  rw [Int.even_iff]
  by_contra ho
  have hx := h.pos
  have hw : 0 < x+15 := by positivity
  have hz : c + -(256/c) ≠ 0 := by rw [← sub_eq_add_neg, he]; positivity
  have hv : padicValRat p (-(256/c)) = 8 * padicValRat p 2 - padicValRat p c := by
    rw [padicValRat.neg, padicValRat.div (by norm_num) hc.ne', vv256]
  have hr := padicValRat.add_eq_min (p := p) hz hc.ne' (by exact neg_ne_zero.mpr (by positivity))
    (by omega)
  rw [← sub_eq_add_neg,he,padicValRat.mul (by norm_num) hw.ne',vv4,hv] at hr
  by_cases hp2 : p = 2
  · subst p
    rw [v2s] at hr
    by_cases h0 : padicValRat 2 x = 0
    · have := sunit h.sq hx h0
      omega
    have hl := v15
    have hq := padicValRat.add_eq_min (p := 2) hw.ne' hx.ne' (by norm_num) (by omega)
    rw [v15] at hq
    omega
  rw [v2 hp2] at hr
  have hv15 : 0 ≤ padicValRat p 15 := by simpa using vpn (p := p) 15
  have hl := padicValRat.min_le_padicValRat_add (p := p) hw.ne'
  have hlt : padicValRat p x < padicValRat p 15 := by omega
  have hq := padicValRat.add_eq_of_lt (p := p) hw.ne' hx.ne' (by norm_num) hlt
  omega

lemma SP.pre (h : SP x) : ∃ u : ℚ, Pt u ∧ F u = x := by
  obtain ⟨a,ha⟩ := as_sq h.sq
  obtain ⟨b,hb⟩ := as_sq h.sqQ
  let c := 2*(x+15+|b|)
  have hx := h.pos
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 - (4*x+60)*c - 256 = 0 := by
    unfold c
    have hbs : |b|^2 = q x := by rw [sq_abs, hb]
    unfold q at hbs
    linear_combination 4*hbs
  have he : c - 256/c = 4*(x+15) := by
    field_simp
    linear_combination hc2
  have hh : IsSquare c := Rat.isSquare_iff_even_factorization.mpr
    ⟨hc.le,fun p hp => h.scaux p hp c hc he⟩
  obtain ⟨t,ht⟩ := as_sq hh
  let u := (c-30)/2+a*t
  have hu : q u = c*u := by
    unfold q u
    have hs : a^2*t^2 = x*c := by rw [← ha, ← ht]
    linear_combination hs - hc2/4
  have hu' : 0 < u := pos_of_mul_pos_right (hu ▸ qpos u : 0 < c*u) hc.le
  have hcu : C u = c := by unfold C; rw [hu, mul_div_cancel_right₀ _ hu'.ne']
  have heq : F u = x := by
    unfold F d
    rw [hcu]
    field_simp
    linear_combination hc2
  refine ⟨u,⟨hu',?_,t*u,?_⟩,heq⟩
  · intro e
    rw [e,fval (by norm_num)] at heq
    norm_num [q] at heq
    linarith
  · rw [mul_pow,← ht,hu]; ring

lemma ffid {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (he : (C a-64)*(C b-64) = 17*256) : F (F a) = F (F b) := by
  have hca := cv ha
  have hcb := cv hb
  have hk : F a*F b = 289 := by
    unfold F d
    field_simp
    linear_combination (C a*C b+4*C a+4*C b-256)*he
  apply congrArg d
  have ha' : F a ≠ 0 := by intro hh; rw [hh] at hk; norm_num at hk
  have hb' : F b ≠ 0 := by intro hh; rw [hh] at hk; norm_num at hk
  unfold C q
  field_simp
  linear_combination (F a-F b)*hk

-- Moving to a square x coordinate preserves the second iterate of F.
lemma Pt.shift (h : Pt x) : ∃ a : ℚ, SP a ∧ F (F a) = F (F x) := by
  rcases h.sc with hs | hs
  · exact ⟨x,h.of_sq hs,rfl⟩
  obtain ⟨r,hr⟩ := as_sq hs
  have he : x = 17*r^2 := by linarith
  have hr0 : r ≠ 0 := by intro hh; rw [hh] at he; linarith [h.pos]
  have hz : r^2-1 ≠ 0 := by intro hh; exact h.ne (by linarith)
  obtain ⟨y,hy⟩ := h.eqn
  let s := y/(17*r)
  have hss : s^2 = 17*(r^2-1)^2 + 64*r^2 := by
    rw [he] at hy
    unfold q at hy
    unfold s
    rw [div_pow,hy]
    field_simp
    ring
  let w := (s-8*r)/(r^2-1)
  have hw : (w^2-17)*(r^2-1) = -16*r*w := by
    unfold w
    field_simp
    linear_combination hss
  have hw0 : w ≠ 0 := by
    intro hh
    rw [hh] at hw
    apply hz
    linarith
  have hq : q (w^2) = (8*w*(r^2+1)/(r^2-1))^2 := by
    have hh := congrArg (fun t : ℚ => t^2) hw
    unfold q
    field_simp
    linear_combination hh
  have hp : 0 < w^2 := by positivity
  refine ⟨w^2,⟨hp,⟨w, pow_two w⟩,8*w*(r^2+1)/(r^2-1), by rw [hq,pow_two (8*w*(r^2+1)/(r^2-1))]⟩,
    ffid hp h.pos ?_⟩
  unfold C
  rw [hq,he]
  field_simp
  unfold q
  ring

lemma SP.lift (h : SP x) : ∃ a : ℚ, SP a ∧ F (F (F a)) = F (F x) := by
  obtain ⟨u,hu,he⟩ := h.pre
  obtain ⟨a,ha,hh⟩ := hu.shift
  exact ⟨a,ha,by rw [hh,he]⟩

lemma Pt.vF (h : Pt x) : padicValRat 2 (F x) =
    2*padicValRat 2 (x^2-289) - (2+padicValRat 2 x+padicValRat 2 (q x)) := by
  have hp := h.pos
  have hn := h.nz
  have hq := qpos x
  rw [fval hp, padicValRat.div (by positivity) (by positivity),padicValRat.pow,
    padicValRat.mul (by positivity) hq.ne', padicValRat.mul (by norm_num) hp.ne',
    vv4, v2s]
  norm_num

lemma Pt.vFn (h : Pt x) (hv : padicValRat 2 x ≠ 0) :
    padicValRat 2 (F x) = min (padicValRat 2 x) (-padicValRat 2 x) - 2 := by
  have hp := h.pos
  have hs : padicValRat 2 (x^2) = 2 * padicValRat 2 x := by rw [padicValRat.pow]; norm_num
  have hn : x^2 + -289 ≠ 0 := by rw [← sub_eq_add_neg]; exact h.nz
  have ht : padicValRat 2 (-289) = 0 := by rw [padicValRat.neg,v289 (by decide)]
  have hh := padicValRat.add_eq_min (p := 2) hn (by positivity) (by norm_num) (by omega)
  rw [h.vF,vq (by decide) hp hv,sub_eq_add_neg (x^2) 289,hh]
  omega

lemma v14 : padicValRat 2 14 = 1 := by
  have hh := padicValRat.of_int (p := 2) (z := 7)
  rw [padicValInt.eq_zero_of_not_dvd (by norm_num)] at hh
  have h7 : padicValRat 2 7 = 0 := by simpa using hh
  rw [show (14:ℚ) = 2*7 by norm_num,padicValRat.mul (by norm_num) (by norm_num),h7,v2s]
  norm_num

lemma v64 : padicValRat 2 64 = 6 := by
  rw [show (64:ℚ) = 2^6 by norm_num,padicValRat.pow,v2s]; norm_num

lemma vq7 (h : padicValRat 2 (x+15) = 3) (hx : 0 < x) :
    padicValRat 2 (q x) = 7 := by
  let z := (x+15)/8
  have hz : 0 < z := by unfold z; positivity
  have hv : padicValRat 2 z = 0 := by
    unfold z
    rw [padicValRat.div (by positivity) (by positivity),h, show (8:ℚ) = 2^3 by norm_num,
      padicValRat.pow,v2s]
    norm_num
  have hu := unit_square hv hz.ne'
  have hn : padicValRat 2 (-14) = 1 := by rw [padicValRat.neg,v14]
  have hr : -14 + (z^2+15) ≠ 0 := by nlinarith [sq_nonneg z]
  have hs := padicValRat.add_eq_of_lt (p := 2) hr (by norm_num) (by positivity) (by omega)
  have he : q x = 64 * (-14 + (z^2+15)) := by unfold q z; ring
  rw [he,padicValRat.mul (by norm_num) hr,v64,hs,hn]
  norm_num

lemma SP.vFu (h : SP x) (hv : padicValRat 2 x = 0) :
    0 < padicValRat 2 (F x) := by
  have hp := h.pos
  have hu := sunit h.sq hp hv
  have h3 : padicValRat 2 (x+15) ≠ 3 := by
    intro hh
    have he := (Rat.isSquare_iff_even_factorization.mp h.sqQ).2 2 Nat.prime_two
    rw [vq7 hh hp,Int.even_iff] at he
    omega
  have hq : padicValRat 2 (q x) = 6 := by
    rw [qid, add_comm,padicValRat.add_eq_of_lt (p := 2) (by positivity)
      (by positivity) (by positivity) (by rw [v64,padicValRat.pow]; omega),v64]
  have h32 : padicValRat 2 (-32) = 5 := by
    rw [padicValRat.neg, show (32:ℚ) = 2^5 by norm_num, padicValRat.pow,v2s]
    norm_num
  have hm : x+15 + -32 ≠ 0 := by intro he; exact h.pt.ne (by linarith)
  have hl := padicValRat.min_le_padicValRat_add (p := 2) hm
  have ha : padicValRat 2 (2+(x+15)) = 1 := by
    rw [padicValRat.add_eq_of_lt (p := 2) (by positivity) (by norm_num)
      (by positivity) (by rw [v2s]; omega),v2s]
  have hb : x^2-289 = (x+15 + -32)*(2+(x+15)) := by ring
  rw [h.pt.vF,hq,hb,padicValRat.mul hm (by positivity),ha]
  omega

lemma SP.neg (h : SP x) : padicValRat 2 (F (F x)) < 0 := by
  have hn : padicValRat 2 (F x) ≠ 0 := by
    by_cases hv : padicValRat 2 x = 0
    · exact (h.vFu hv).ne'
    rw [h.pt.vFn hv]
    omega
  rw [h.pt.image.pt.vFn hn]
  omega

-- At the second iterate the 2-adic valuation is negative. Each lift raises it by two.
lemma noSP (h : SP x) : False := by
  classical
  let P (n : ℕ) := ∃ a : ℚ, SP a ∧ (-padicValRat 2 (F (F a))).toNat = n
  have hP : ∃ n, P n := ⟨_,x,h,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hP
  obtain ⟨b,hb,hb'⟩ := ha.lift
  have hmin := Nat.find_min' hP (m := (-padicValRat 2 (F (F b))).toNat) ⟨b,hb,rfl⟩
  have hv := hb.neg
  have hs := hb.pt.image.pt.image.pt.vFn hv.ne
  rw [hb'] at hs
  omega

theorem classify (A B : ℚ) (h : B^2 = A*(A^2+30*A+289)) : A = 0 ∨ A = 17 := by
  by_contra hn
  have h0 : A ≠ 0 := fun he => hn (.inl he)
  have h17 : A ≠ 17 := fun he => hn (.inr he)
  have hp : 0 < A := by
    by_contra! hh
    have hi := mul_neg_of_neg_of_pos (lt_of_le_of_ne hh h0) (qpos A)
    change B^2 = A*q A at h
    nlinarith [sq_nonneg B]
  exact noSP (Pt.image (x := A) ⟨hp,h17,B,h⟩)

end Level17

namespace PlaneReduction

theorem no_seventeen (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) : addOrderOf P ≠ 17 := by
  intro he
  obtain ⟨z,C,⟨h1,h2,h9,hz,hr⟩,h0,h17⟩ := Plane17.necessary E P he
  obtain ⟨B,hB⟩ := Plane17.model z C h1 h2 h9 hz hr
  exact (Level17.classify _ B hB).elim h0 h17

end PlaneReduction
