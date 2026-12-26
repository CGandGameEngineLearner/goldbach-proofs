import Conjectures.CenterManuscripts.PlaneMazurBound.Trace23
import Conjectures.CenterManuscripts.PlaneMazurBound.Orbit
import Conjectures.CenterManuscripts.PlaneMazurBound.Squares23

namespace Plane23

def Distances (z : ℕ → ℚ) (d : ℤ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ 11 → 1 ≤ j → j ≤ 11 → i ≠ j →
    z i ≠ z j ∧ padicValRat 2 (z i - z j) = ((min i j : ℕ) - 1 : ℤ)*d

theorem dominant {a b : ℚ} {t : ℤ} (ht : t < 0)
    (ha : padicValRat 2 a = t) (hb : t < padicValRat 2 b) :
    padicValRat 2 (a+b) = t := by
  have hn : a ≠ 0 := fun e => by rw [e,padicValRat.zero] at ha; omega
  by_cases h : b = 0
  · rwa [h, add_zero]
  have hsum : a+b ≠ 0 := by
    intro eq
    rw [eq_neg_of_add_eq_zero_left eq, padicValRat.neg] at ha
    omega
  rw [padicValRat.add_eq_min hsum hn h (by omega),ha,min_eq_left hb.le]

set_option maxHeartbeats 1800000 in
theorem trace_pole {z : ℕ → ℚ} {d : ℤ} (hd : 0 < d) (h : Distances z d) :
    padicValRat 2 (traceY z + 32) = -(4*d) ∧
    (traceX z ≠ 22 → padicValRat 2 (coord z) < 0) := by
  let good := fun a : ℚ => -(4*d) < padicValRat 2 a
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
  have aux (i j k : ℕ) (hi : 1 ≤ i ∧ i ≤ 11) (hj : 1 ≤ j ∧ j ≤ 11)
      (hk : 1 ≤ k ∧ k ≤ 11) (hij : i ≠ j) (hik : i ≠ k) :
      padicValRat 2 ((z i - z j) / (z i - z k)) =
      ((min i j : ℕ) - 1 : ℤ)*d - ((min i k : ℕ) - 1 : ℤ)*d := by
    obtain ⟨h1,e⟩ := h i j hi.1 hi.2 hj.1 hj.2 hij
    obtain ⟨h2,f⟩ := h i k hi.1 hi.2 hk.1 hk.2 hik
    rw [padicValRat.div (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2),e,f]
  have hX1 : good ((z 1 - z 5) / (z 1 - z 3)) := by
    unfold good
    rw [aux 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX2 : good ((z 2 - z 10) / (z 2 - z 6)) := by
    unfold good
    rw [aux 2 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX3 : good ((z 3 - z 8) / (z 3 - z 9)) := by
    unfold good
    rw [aux 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX4 : good ((z 4 - z 3) / (z 4 - z 11)) := by
    unfold good
    rw [aux 4 3 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX5 : good ((z 5 - z 2) / (z 5 - z 8)) := by
    unfold good
    rw [aux 5 2 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX6 : good ((z 6 - z 7) / (z 6 - z 5)) := by
    unfold good
    rw [aux 6 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX7 : good ((z 7 - z 11) / (z 7 - z 2)) := by
    unfold good
    rw [aux 7 11 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX8 : good ((z 8 - z 6) / (z 8 - z 1)) := by
    unfold good
    rw [aux 8 6 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX9 : good ((z 9 - z 1) / (z 9 - z 4)) := by
    unfold good
    rw [aux 9 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX10 : good ((z 10 - z 4) / (z 10 - z 7)) := by
    unfold good
    rw [aux 10 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hX11 : good ((z 11 - z 9) / (z 11 - z 10)) := by
    unfold good
    rw [aux 11 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY1 : good ((z 1 - z 3) / (z 1 - z 6)) := by
    unfold good
    rw [aux 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY2 : good ((z 2 - z 6) / (z 2 - z 11)) := by
    unfold good
    rw [aux 2 6 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY3 : good ((z 3 - z 9) / (z 3 - z 5)) := by
    unfold good
    rw [aux 3 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY4 : good ((z 4 - z 11) / (z 4 - z 1)) := by
    unfold good
    rw [aux 4 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY5 : good ((z 5 - z 8) / (z 5 - z 7)) := by
    unfold good
    rw [aux 5 8 7 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY6 : good ((z 6 - z 5) / (z 6 - z 10)) := by
    unfold good
    rw [aux 6 5 10 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY7 : good ((z 7 - z 2) / (z 7 - z 4)) := by
    unfold good
    rw [aux 7 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY8 : good ((z 8 - z 1) / (z 8 - z 2)) := by
    unfold good
    rw [aux 8 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY10 : good ((z 10 - z 7) / (z 10 - z 9)) := by
    unfold good
    rw [aux 10 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hY11 : good ((z 11 - z 10) / (z 11 - z 3)) := by
    unfold good
    rw [aux 11 10 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have gc (a : ℕ) : good a :=
    lt_of_lt_of_le (by omega : -(4*d) < 0) (zero_le_padicValRat_of_nat a)
  have hg : good (traceX z - 22) := by
    rw [sub_eq_add_neg]
    exact add (add (add (add (add (add (add (add (add (add (add hX1 hX2) hX3) hX4) hX5) hX6) hX7) hX8) hX9) hX10) hX11) (neg (gc 22))
  have hY9 : padicValRat 2 ((z 9 - z 4) / (z 9 - z 8)) = -(4*d) := by
    rw [aux 9 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num <;> omega
  have hy : padicValRat 2 (traceY z + 32) = -(4*d) := by
    have hh := dominant (by omega : -(4*d) < 0) hY9
      (add (add (add (add (add (add (add (add (add (add hY1 hY2) hY3) hY4) hY5) hY6) hY7) hY8) hY10) hY11) (gc 32))
    unfold traceY
    convert hh using 2
    ring
  refine ⟨hy,?_⟩
  intro hx
  have hy0 : traceY z + 32 ≠ 0 := fun e => by rw [e,padicValRat.zero] at hy; omega
  have hu : padicValRat 2 ((traceY z + 32) / (traceX z - 22)) < 0 := by
    rw [padicValRat.div hy0 (sub_ne_zero.mpr hx),hy]
    exact sub_neg.mpr hg
  unfold coord
  have h3 : 0 ≤ padicValRat 2 (3:ℚ) := zero_le_padicValRat_of_nat 3
  rw [add_comm, dominant hu rfl (hu.trans_le h3)]
  exact hu

end Plane23

namespace Plane23
open PlaneWard WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

/-- Normalize relative to a generator selected at two. -/
theorem prepare {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 23 →+ E.toAffine.Point) (hf : Function.Injective f) :
    letI : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
    ∃ g : ZMod 23 →+ E.toAffine.Point, Function.Injective g ∧
    ∃ d : ℤ, 0 < d ∧ Distances (normalized g) d := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let _ : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter (n := 23) (by decide) (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  have he (i j) (h : Valid i j) : ((x i - x j : ℤ) : ℚ) = a * diff f i j :=
    hx i j h.1 h.2.1
  have hn (i j) (h : Valid i j) : x i - x j ≠ 0 := by
    intro e
    have hm := he i j h
    rw [e,Int.cast_zero] at hm
    exact mul_ne_zero ha (diff_ne f hf h) hm.symm
  obtain ⟨u,hu,d,hd⟩ := progression (by decide) f hf x ha he 2 (h0 2 (by decide))
  have hdpos := step_pos (by decide : 7 ≤ 23) hn (by decide : 2*2+1 < 23) hu hd
  let g : ZMod 23 →+ E.toAffine.Point :=
    ⟨⟨fun i => f (i*u),by simp⟩,fun i j => by simp [add_mul]⟩
  have hg : Function.Injective g := by
    intro i j heq
    exact mul_right_cancel₀ hu (hf heq)
  refine ⟨g,hg,d,by exact_mod_cast hdpos,?_⟩
  have pair (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 11) :
      diff g i j ≠ 0 ∧ padicValRat 2 (diff g i j) = ((i:ℤ)-1)*d - padicValRat 2 a := by
    have h := Spectrum.pair hu hi hij (by omega)
    have e := congrArg (padicValRat 2) (he _ _ h)
    have nz := diff_ne f hf h
    rw [padicValRat.of_int,hd i j hi hij (by omega),padicValRat.mul ha nz] at e
    simp only [nsmul_eq_mul] at nz e
    change diff f ((i : ZMod 23)*u) ((j : ZMod 23)*u) ≠ 0 ∧
      padicValRat 2 (diff f ((i : ZMod 23)*u) ((j : ZMod 23)*u)) = _
    rw [Nat.cast_mul, Nat.cast_sub hi, Nat.cast_one] at e
    exact ⟨nz, by linarith only [e]⟩
  have base : diff g 2 1 ≠ 0 ∧ padicValRat 2 (diff g 2 1) = -padicValRat 2 a := by
    have h := pair 1 2 (by decide) (by decide) (by decide)
    rw [show diff g 2 1 = -diff g 1 2 by unfold diff; ring,neg_ne_zero,padicValRat.neg]
    norm_num at h
    exact h
  have inc (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 11) :
      normalized g i ≠ normalized g j ∧
        padicValRat 2 (normalized g i - normalized g j) = ((i:ℤ)-1)*d := by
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
  z 1 = 0 ∧ z 2 = 1 ∧ z 12 = z 11 ∧
  (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 11 → z i ≠ z j) ∧
  (∀ i : ℕ, 3 ≤ i → i ≤ 11 → z (i-1) * z i^2 * z (i+1) = C*(1-z i))

theorem short_data {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod 23 →+ E.toAffine.Point) (hf : Function.Injective f) :
    ∃ (z : ℕ → ℚ) (C : ℚ) (d : ℤ), 0 < d ∧ Distances z d ∧ Constraints z C := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  obtain ⟨g,hg,d,hd,hdist⟩ := prepare f hf
  have hd0 : diff g 2 1 ≠ 0 := by
    intro e
    have ht := (hdist 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    simp [normalized,e] at ht
  refine ⟨normalized g,4 * (Y (g 1))^2 / diff g 2 1 ^ 3,d,hd,hdist,?_,?_,?_,?_,?_⟩
  · simp [normalized,diff]
  · simpa only [normalized,Nat.cast_ofNat] using div_self hd0
  · have eq : X (-(g 11)) = X (g 11) := by
      cases g 11 with
      | zero => rfl
      | some x y h => simp [Point.neg_some,X]
    unfold normalized diff
    rw [show ((12 : ℕ) : ZMod 23) = -((11 : ℕ) : ZMod 23) by decide +kernel, map_neg]
    norm_num only [Nat.cast_ofNat]
    rw [eq]
  · intro i j ha hb hc
    exact (hdist i j ha (by omega) (by omega) hc hb.ne).1
  · intro i ha hb
    have good : ∀ j ∈ Finset.Icc (3:ℕ) 11, Valid (j : ZMod 23) 1 := by
      unfold Valid
      decide +kernel
    exact recurrence g hg hd0 (by decide +kernel) i (by omega)
      (good i (Finset.mem_Icc.mpr ⟨ha,hb⟩))

end Plane23

namespace Plane23
open PlaneWard WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem necessary (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 23) : ∃ (z : ℕ → ℚ) (C : ℚ),
    Constraints z C ∧ (traceY z + 32)^2 * (traceY z - 37) ≠ 0 ∧ (traceX z ≠ 22 → padicValRat 2 (coord z) < 0) := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide +kernel⟩
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = 23 := (e.addOrderOf_eq P).trans ho
  obtain ⟨z,C,d,hd,hz,h⟩ := short_data (orbitMap (e P) hq) (orbit_injective _ hq)
  obtain ⟨hy,hx⟩ := trace_pole hd hz
  refine ⟨z,C,h,mul_ne_zero (pow_ne_zero _ ?_) ?_,hx⟩
  · intro e
    rw [e,padicValRat.zero] at hy
    omega
  · intro e
    have hv : 0 ≤ padicValRat 2 (traceY z + 32) := by
      rw [sub_eq_zero.mp e,show (37:ℚ) + 32 = ((69:ℕ):ℚ) by norm_num]
      exact zero_le_padicValRat_of_nat 69
    omega

end Plane23
namespace Plane23

theorem reduction (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (h : addOrderOf P = 23) :
    ∃ x y : ℚ, x ≠ 0 ∧ Level23.V x 1 ∧ y^2 = Level23.F.eval x := by
  obtain ⟨z,C,⟨h1,h2,h12,hz,hr⟩,h0,hv⟩ := necessary E P h
  rcases model z C h1 h2 h12 hz hr with ⟨he,_⟩|⟨y,hy⟩
  · exact (h0 he).elim
  have ht : traceX z ≠ 22 := by
    intro he
    have h3 : coord z = 3 := by simp [coord,he]
    rw [h3] at hy
    norm_num at hy
    linarith only [hy,sq_nonneg y]
  have hn : coord z ≠ 0 := by
    intro e
    have hh := hv ht
    rw [e,padicValRat.zero] at hh
    omega
  refine ⟨(coord z)⁻¹,y/(coord z)^3,inv_ne_zero hn,.inr ?_,?_⟩
  · rw [padicValRat.inv]
    have := hv ht
    omega
  · simp only [Level23.F,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
    rw [div_pow,hy]
    field_simp

end Plane23

namespace PlaneReduction

theorem no_twentythree (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) : addOrderOf P ≠ 23 := by
  intro he
  obtain ⟨x,y,hx,hv,hy⟩ := Plane23.reduction E P he
  exact Level23.no_point x y hx hv hy Level23.all_squares Level23.half_special

end PlaneReduction
