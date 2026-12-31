import Mathlib
import Conjectures.ArxivProblems.PaleyDensitySpectrum

/-!
# Fractional linear concentration with asymmetric contacts

Use the moving determinant with a tilted choice of the two exponents.
Separate purely inseparable powers before comparing degrees and
intersection orders. After descent the relation uses the original
exponent, independently of the multiplier used to get a curve.
-/

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate PaleyCurve Finset

variable {K : Type*} [Field K] {κ : Type*} {u v : κ → K}
variable {k j h l : ℕ}

/-- A single polynomial using different exponents on the two projections. -/
def form (x y : K) (h l : ℕ) : K[X][Y] := (CC x - C X)^h * (CC y - Y)^l

theorem form_eval (a b x y : K) (h l : ℕ) :
    (form a b h l).evalEval x y = (a-x)^h * (b-y)^l := by
  simp only [form,evalEval_mul,evalEval_pow,evalEval_sub,eval_C,
    evalEval_C,eval_X,evalEval_X]

theorem form_mem (x y : K) (hh : h ≤ k) (hl : l ≤ k) :
    form x y h l ∈ box K k := by
  have h₁ (a : K) : (CC a - C X : K[X][Y]).natDegree = 0 := by
    rw [CC,← map_sub,natDegree_C]
  have h₂ (r : K) : (CC r - Y : K[X][Y]).natDegree = 1 := by
    rw [← neg_sub,natDegree_neg,natDegree_X_sub_C]
  rw [mem_box,xdeg,form,map_mul,map_pow,map_pow,map_sub,map_sub,
    swap_C_C,swap_C_C,swap_X,swap_Y]
  constructor
  · apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_pow,h₂,h₁,mul_zero,mul_one,add_zero]
    exact hh
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow,h₁,h₂,mul_zero,mul_one,zero_add]
  exact hl

def value (u v : κ → K) (x y : K) (h l : ℕ) : κ → K :=
  fun i => (x-u i)^h * (y-v i)^l

theorem value_mem (u v : κ → K) (x y : K) (hh : h ≤ k) (hl : l ≤ k) :
    value u v x y h l ∈ W u v k :=
  ⟨⟨form x y h l,form_mem x y hh hl⟩,funext fun _ => form_eval ..⟩

lemma cancel_low {a b : K} {i r : ℕ} (hz : a*b = 0 ∨ a^h*b^l = 1)
    (hi : i ≤ h) (hr : r ≤ l) (hij : i < j) (hrj : r < j) :
    a^(h-i)*b^(l-r)*(a*b)^j = a^(j-i)*b^(j-r) := by
  have he : a^(h-i)*b^(l-r)*(a*b)^j = a^h*b^l*(a^(j-i)*b^(j-r)) := by
    rw [mul_pow,mul_mul_mul_comm,mul_mul_mul_comm (a^h),
      ← pow_add,← pow_add,← pow_add,← pow_add,show h-i+j = h+(j-i) by omega,
      show l-r+j = l+(j-r) by omega]
  rw [he]
  rcases hz with hm|hm
  · rcases mul_eq_zero.mp hm with hm|hm
    · rw [hm,zero_pow (by omega : j-i ≠ 0),zero_mul,mul_zero]
    rw [hm,zero_pow (by omega : j-r ≠ 0),mul_zero,mul_zero]
  rw [hm,one_mul]

variable [Fintype κ]

lemma functional_sum (φ : (κ → K) →ₗ[K] K) (w : κ → K) :
    ∑ a, φ (Pi.basisFun K κ a) * w a = φ w := by
  conv_rhs => rw [← (Pi.basisFun K κ).sum_repr w, map_sum]
  apply sum_congr rfl
  intro a _
  rw [Pi.basisFun_repr, map_smul, smul_eq_mul, mul_comm]

lemma low (φ : (κ → K) →ₗ[K] K) (hφ : ∀ w ∈ W u v k, φ w = 0)
    (x y : K) (hz : ∀ z, pairVal u v x y z = 0 ∨ value u v x y h l z = 1)
    {i r : ℕ} (hi : i ≤ h) (hr : r ≤ l) (hij : i < j) (hrj : r < j)
    (hjk : j ≤ k) (w : W u v (k-j)) :
    ∑ a, φ (Pi.basisFun K κ a) * ((x-u a)^(h-i)*(y-v a)^(l-r) *
      (pairVal u v x y a^j * w.val a)) = 0 := by
  have hmem := mul_mem_W (value_mem u v x y (show j-i ≤ j by omega)
    (show j-r ≤ j by omega)) w.property
  rw [Nat.add_sub_of_le hjk] at hmem
  rw [← hφ _ hmem,← functional_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc ((x-u a)^(h-i)*(y-v a)^(l-r))]
  simp only [pairVal,Pi.mul_apply,value]
  rw [cancel_low (h := h) (l := l) (a := x-u a) (b := y-v a) (hz a) hi hr hij hrj]

/-- A contact estimate along an arbitrary polynomial arc. The two
coordinates use separate binomial expansions. Neither the projection
nor the local branch is required to be smooth. -/
theorem column (φ : (κ → K) →ₗ[K] K) (hφ : ∀ w ∈ W u v k, φ w = 0)
    (x y : K) (q : K[X]) (hq : q.eval x = y)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ value u v x y h l a = 1)
    (hjk : j ≤ k) (w : W u v (k-j)) :
    (X - C x)^j ∣ ∑ a, ((X-C (u a))^h * (q-C (v a))^l) *
       C (φ (Pi.basisFun K κ a) * (pairVal u v x y a ^ j * w.val a)) := by
  let t := X-C x
  let z := q-C y
  have ht (a : κ) : (X-C (u a))^h =
      ∑ i ∈ range (h+1), t^i * C ((x-u a)^(h-i)) * (h.choose i : K[X]) := by
    simp only [map_pow,← add_pow,t,map_sub]
    congr 1
    ring
  have hs (a : κ) : (q-C (v a))^l =
      ∑ r ∈ range (l+1), z^r * C ((y-v a)^(l-r)) * (l.choose r : K[X]) := by
    simp only [map_pow,← add_pow,z,map_sub]
    congr 1
    ring
  simp_rw [ht,hs,sum_mul_sum,sum_mul]
  rw [sum_comm]
  apply dvd_sum
  intro i hi
  rw [sum_comm]
  apply dvd_sum
  intro r hr
  let F := fun a => φ (Pi.basisFun K κ a) * ((x-u a)^(h-i)*(y-v a)^(l-r) *
      (pairVal u v x y a^j * w.val a))
  let R := t^i * z^r * (h.choose i : K[X]) * (l.choose r : K[X])
  suffices (X-C x)^j ∣ R * C (∑ a, F a) by
    convert this using 1
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [R,F,map_mul]
    ring
  by_cases hij : j ≤ i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow t hij) _) _) _) _
  by_cases hrj : j ≤ r
  · have hd : X-C x ∣ z := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_sub,hq,eval_C,sub_self]
    have hp : (X-C x)^j ∣ z^r := (pow_dvd_pow_of_dvd hd j).trans (pow_dvd_pow z hrj)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hp _) _) _) _
  have hzero : ∑ a, F a = 0 := low φ hφ x y hz (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hr)) (by omega) (by omega) hjk w
  rw [hzero,map_zero,mul_zero]
  exact dvd_zero _

end Tilt
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate PaleyCurve Finset

variable {K : Type*} [Field K] {κ : Type*} {u v : κ → K}
variable {k j h l : ℕ}

open Module

variable {e : ℕ} {I : Type*} [Fintype κ]

/- Adapted from our PaleyCliqueGap.Norm determinant. Here two separate
powers are moved, with the same column map on the evaluation space. -/

private def move (x y : K) (h l : ℕ) : K[X][Y] :=
  (C X - CC x)^h * (Y - CC y)^l

private lemma move_mem {m : ℕ} (x y : K) (hh : h ≤ m) (hl : l ≤ m) :
    move x y h l ∈ box K m := by
  have he : move x y h l = CC ((-1 : K)^h * (-1)^l) * form x y h l := by
    simp only [move,form,CC,map_mul,map_pow,map_neg,map_one]
    rw [show (C X - CC x : K[X][Y]) = -1*(CC x - C X) by ring,
      show (Y - CC y : K[X][Y]) = -1*(CC y - Y) by ring, mul_pow,mul_pow]
    ring
  have hc (c : K) : CC c ∈ box K 0 := by
    rw [mem_box, xdeg, swap_C_C, natDegree_C]
    exact ⟨le_rfl,le_rfl⟩
  rw [he]
  simpa only [zero_add] using mul_mem_box (hc ((-1 : K)^h * (-1)^l)) (form_mem x y hh hl)

private lemma at_point (a b x y : K) (h l : ℕ) :
    (move a b h l).evalEval x y = (x-a)^h * (y-b)^l := by
  simp only [move,evalEval_mul,evalEval_pow,evalEval_sub,eval_C,
    evalEval_C,eval_X,evalEval_X]

private def polyMatrix (u v : κ → K) (h l : ℕ)
    (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k)) : Matrix I I K[X][Y] :=
  Matrix.of fun i t => ∑ a, move (u a) (v a) h l *
    CC (φ i (Pi.basisFun K κ a) * (b t).val a)

private lemma polyMatrix_mem (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    {m : ℕ} (hh : h ≤ m) (hl : l ≤ m) (i t : I) : polyMatrix u v h l φ b i t ∈ box K m := by
  apply Submodule.sum_mem
  intro a _
  have hc (c : K) : CC c ∈ box K 0 := by
    rw [mem_box, xdeg, swap_C_C, natDegree_C]
    exact ⟨le_rfl,le_rfl⟩
  exact (show move (u a) (v a) h l *
      CC (φ i (Pi.basisFun K κ a) * (b t).val a) ∈ box K m from by
    simpa using mul_mem_box (move_mem (u a) (v a) hh hl)
      (hc (φ i (Pi.basisFun K κ a) * (b t).val a)))

private def branchMap (u v : κ → K) (k h l : ℕ) (φ : I → (κ → K) →ₗ[K] K) (q : K[X]) :
    W u v k →ₗ[K] I → K[X] where
  toFun z i := ∑ a, ((X-C (u a))^h * (q-C (v a))^l) * C (φ i (Pi.basisFun K κ a) * z.val a)
  map_add' := by
    intro z t
    ext i : 1
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, map_add, sum_add_distrib]
  map_smul' := by
    intro r z
    ext i : 1
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_eq_C_mul, Finset.mul_sum, map_mul]
    apply sum_congr rfl
    intro a _
    ring

omit [Fintype κ] in
private lemma along (u v : κ → K) (q : K[X]) (a : κ) :
    (move (u a) (v a) h l).eval q = (X-C (u a))^h * (q-C (v a))^l := by
  simp only [move, CC, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

private lemma polyMatrix_arc (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    (h l : ℕ) (q : K[X]) :
    (polyMatrix u v h l φ b).map (evalRingHom q) = formMatrix b (branchMap u v k h l φ q) := by
  ext i t : 1
  simp only [polyMatrix, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_finsetSum,
    eval_mul, along, CC, eval_C, formMatrix, branchMap,
    LinearMap.coe_mk, AddHom.coe_mk]

variable [Fintype I] [DecidableEq I]

private lemma det_natDegree_le {R : Type*} [CommRing R]
    {M : Matrix I I R[X]} (hM : ∀ i l, (M i l).natDegree ≤ h) :
    M.det.natDegree ≤ Fintype.card I * h := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ h (fun i _ => hM _ _)).trans (by simp)

private lemma det_box {M : Matrix I I K[X][Y]} (hM : ∀ i l, M i l ∈ box K h) :
    M.det ∈ box K (Fintype.card I * h) := by
  rw [mem_box, xdeg, AlgEquiv.map_det]
  exact ⟨det_natDegree_le (fun i l => (mem_box.mp (hM i l)).1),
    det_natDegree_le (fun i l => (mem_box.mp (hM i l)).2)⟩

private lemma det_eq_one {r s : K} (φ : I → (κ → K) →ₗ[K] K) (b : Basis I K (W u v k))
    (hφ : ∀ i t, φ i (value u v r s h l * (b t).val) = if i = t then 1 else 0) :
    (polyMatrix u v h l φ b).det.evalEval r s = 1 := by
  change evalEvalRingHom r s _ = _
  rw [RingHom.map_det]
  change ((polyMatrix u v h l φ b).map (evalEvalRingHom r s)).det = 1
  suffices (polyMatrix u v h l φ b).map (evalEvalRingHom r s) = 1 by
    rw [this, Matrix.det_one]
  ext i t
  rw [Matrix.one_apply, ← hφ i t, ← functional_sum]
  simp only [polyMatrix, Matrix.map_apply, Matrix.of_apply, coe_evalEvalRingHom,
    evalEval_finsetSum, evalEval_mul, at_point, evalEval_CC,
    Pi.mul_apply,value]
  apply sum_congr rfl
  intro a _
  ring

private lemma polyMatrix_contact [Infinite K] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = e) (hDy : D.natDegree = e) (he : 0 < e)
    (hu : Function.Injective u) (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hcount : 2 * e * k < Fintype.card κ)
    (φ : I → (κ → K) →ₗ[K] K)
    (hφ : ∀ i, ∀ z ∈ W u v k, φ i z = 0)
    (b : Basis I K (W u v k)) (hjk : j ≤ k)
    (x y : K) (q : K[X]) (hq : q.eval x = y)
    (hz : ∀ a, pairVal u v x y a = 0 ∨ value u v x y h l a = 1) :
    (X - C x) ^ (j * finrank K (W u v (k-j))) ∣
        (polyMatrix u v h l φ b).det.eval q := by
  let c := Module.finBasis K (W u v (k-j))
  have hi := firstMap_injective hD hDx hDy he hu hI hcount x y hjk
  have hw := c.linearIndependent.map' (firstMap u v x y hjk) (LinearMap.ker_eq_bot.mpr hi)
  change _ ∣ evalRingHom q _
  rw [RingHom.map_det]
  change _ ∣ ((polyMatrix u v h l φ b).map (evalRingHom q)).det
  rw [polyMatrix_arc]
  have hm := det_contact b (branchMap u v k h l φ q) hw (X - C x) j
    (fun i l => column (φ i) (hφ i) x y q hq hz hjk (c l))
  simpa only [Fintype.card_fin] using hm


end Tilt
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate PaleyCurve Finset

variable {K : Type*} [Field K] {κ : Type*} {u v : κ → K}
variable {k j h l : ℕ}

section Projection

open Module

variable {κ I : Type*} [DecidableEq I]

private lemma separating {V : Submodule K (κ → K)} (b : Basis I K V)
    (w : κ → K) (h : ∀ z : V, w * z.val ∈ V → z = 0) :
    ∃ φ : I → (κ → K) →ₗ[K] K,
      (∀ i, ∀ z ∈ V, φ i z = 0) ∧
      ∀ i l, φ i (w * (b l).val) = if i = l then 1 else 0 := by
  let T : V →ₗ[K] κ → K :=
    { toFun := fun z => w * z.val
      map_add' := fun z s => mul_add w z.val s.val
      map_smul' := fun c z => mul_smul_comm c w z.val }
  have hk : LinearMap.ker (V.mkQ.comp T) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact h z ((Submodule.Quotient.mk_eq_zero V).mp hz)
  obtain ⟨g,hg⟩ := (V.mkQ.comp T).exists_leftInverse_of_injective hk
  refine ⟨fun i => (b.coord i).comp (g.comp V.mkQ), ?_, ?_⟩
  · intro i z hz
    have he : V.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hz
    simp only [LinearMap.comp_apply, he, map_zero]
  · intro i l
    have he : g (V.mkQ (w * (b l).val)) = b l := LinearMap.congr_fun hg (b l)
    simp only [LinearMap.comp_apply, he, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, eq_comm]

end Projection

/-- The two exponents can be chosen independently, in any characteristic. -/
theorem relation {K ι κ : Type*} [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] {h l m k j f e : ℕ} (hh : h ≤ m) (hl : l ≤ m)
    {F D : K[X][Y]} (hF : Irreducible F) (hD : Irreducible D)
    (hFx : (swap F).natDegree = f) (hFy : F.natDegree = f)
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (hf : 0 < f) (he : 0 < e)
    {x y : ι → K} {u v : κ → K} (hx : Function.Injective x)
    (hu : Function.Injective u)
    (hC : ∀ i, F.evalEval (x i) (y i) = 0)
    (hI : ∀ a, D.evalEval (u a) (v a) = 0)
    (hsq : ∀ i a, ((x i - u a) * (y i - v a)) = 0 ∨
                     value u v (x i) (y i) h l a = 1)
    (hjk : j + e ≤ k)
    (hcount : 2 * e * (2 * k + 1) < Fintype.card κ)
    (hdense : 2 * f * m * (e * (2 * k + 2 - e)) <
        Fintype.card ι * (j * (e * (2 * (k - j) + 2 - e))))
    (r s : K) (hrs : F.evalEval r s = 0) :
    ∃ z : W u v k, z ≠ 0 ∧ value u v r s h l * z.val ∈ W u v k := by
  classical
  by_contra! hbad
  let b := Module.finBasis K (W u v k)
  have hsep : ∀ z : W u v k, value u v r s h l * z.val ∈ W u v k → z = 0 := by
    intro z hz
    by_contra hne
    exact hbad z hne hz
  obtain ⟨φ,hφ,hb⟩ := separating b _ hsep
  let M := polyMatrix u v h l φ b
  have hsmall : 2 * e * k < Fintype.card κ := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show k ≤ 2*k+1 by omega)) hcount
  have hlower : 2 * e * (k-j) < Fintype.card κ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hsmall
  have hk : e ≤ k := by omega
  have hw₁ := dim_W hD hDx hDy he hu hI hk hsmall
  have hw₂ := dim_W hD hDx hDy he hu hI (show e ≤ k-j by omega) hlower
  have hdeg : M.det ∈ box K (Module.finrank K (W u v k) * m) := by
    simpa only [Fintype.card_fin] using det_box (polyMatrix_mem φ b hh hl)
  have hdiv : F ∣ M.det := by
    apply PaleyClass.divides_many_contact hF hFx hFy hf hx hC
      (m := j * Module.finrank K (W u v (k-j)))
    · exact fun i q hq =>
        polyMatrix_contact hD hDx hDy he hu hI hsmall φ hφ b (by omega) _ _ q hq (hsq i)
    rw [mem_box] at hdeg
    rw [← hw₁, ← hw₂] at hdense
    refine lt_of_le_of_lt ?_ hdense
    have hm := Nat.mul_le_mul_left f hdeg.1
    have hn := Nat.mul_le_mul_right f hdeg.2
    exact (Nat.add_le_add hm hn).trans (le_of_eq (by ring))
  have hvan : M.det.evalEval r s = 0 := by
    obtain ⟨P,hP⟩ := hdiv
    rw [hP, evalEval_mul, hrs, zero_mul]
  exact one_ne_zero ((det_eq_one φ b hb).symm.trans hvan)


end Tilt
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate PaleyCurve Finset

variable {K : Type*} [Field K] {κ : Type*} {u v : κ → K}
variable {k j h l : ℕ}

variable {p q a c : ℕ}

lemma weight_one {r s : K} (hq : r^q = s) (hc : r^c = s^c)
    (hr : r ≠ 0) (hcq : c ≤ q) (hpos : 0 < c) :
    r^(q-c)*s^(c-1) = 1 := by
  apply mul_right_cancel₀ (pow_ne_zero c hr)
  rw [one_mul, mul_right_comm,← pow_add,Nat.sub_add_cancel hcq,hq,← pow_succ',
    Nat.sub_add_cancel hpos,hc]

theorem transfer [CharP K p] [Fact p.Prime] {m : ℕ}
    {r s x y A B : K} (hq : q = p ^ m) (hac : a*c = q+1)
    (ha : 2 ≤ a) (hc : 0 < c)
    (hu : x ^ q = y) (hv : y ^ q = x)
    (hb : B = (r-x)^(q-c)*(s-y)^(c-1)*A) :
    (r-x)^1*(s-y)^(a-1)*B^a - (s^q-x)^1*(r^q-y)^(a-1)*A^a = 0 := by
  have hle : c ≤ q := by have := Nat.mul_le_mul_right c ha; omega
  have h₁ : 1 + (q-c)*a = q*(a-1) := by
    rw [Nat.sub_mul,Nat.mul_sub, mul_one, mul_comm c, hac]
    have hh : q+1 ≤ q*a := by nlinarith
    omega
  have h₂ : a-1+(c-1)*a = q := by
    rw [Nat.sub_mul,one_mul,mul_comm c,hac]
    have := (Nat.mul_le_mul_left a hc).trans_eq hac
    omega
  have h₃ : (r-x)^q = r^q-y := by rw [← hu,hq,sub_pow_char_pow]
  have h₄ : (s-y)^q = s^q-x := by rw [← hv,hq,sub_pow_char_pow]
  rw [sub_eq_zero,hb,mul_pow,mul_pow,← mul_assoc,mul_mul_mul_comm ((r-x)^1),
    ← pow_mul,← pow_mul,← pow_add,← pow_add,h₁,h₂,pow_mul,h₃,h₄,pow_one,mul_comm _ (s^q-x)]

theorem lift [Infinite K] [Fact p.Prime] [CharP K p]
    {m f : ℕ} [Fintype κ] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : (swap D).natDegree = f) (hDy : D.natDegree = f) (hf : 0 < f)
    (hu : Function.Injective u) (hI : ∀ i, D.evalEval (u i) (v i) = 0)
    (hq : q = p^m) (hac : a*c = q+1) (ha : 2 ≤ a) (hc : 0 < c)
    (huv : ∀ i, u i ^ q = v i) (hvu : ∀ i, v i ^ q = u i)
    (hsq : ∀ i z, (u i - u z)^c = (v i - v z)^c)
    (hjk : j + f ≤ k)
    (hcount : 2 * f * (a*(k+1)) < Fintype.card κ)
    (hdense : 2 * f * q * (f * (2*k+2-f)) <
        Fintype.card κ * (j * (f * (2*(k-j)+2-f))))
    (r s : K) (hrs : D.evalEval r s = 0) :
    ∃ A B : K[X][Y], ¬ D ∣ A ∧ D ∣
       form r s 1 (a-1) * B ^ a - form (s^q) (r^q) 1 (a-1) * A ^ a := by
  have hle : c ≤ q := by have := Nat.mul_le_mul_right c ha; omega
  have hz (i z : κ) : ((u i - u z) * (v i - v z)) = 0 ∨
      value u v (u i) (v i) (q-c) (c-1) z = 1 := by
    by_cases he : u i - u z = 0
    · exact Or.inl (by rw [he,zero_mul])
    have hh : (u i-u z)^q = v i-v z := by
      rw [← huv, ← huv z,hq,sub_pow_char_pow]
    exact Or.inr (weight_one hh (hsq i z) he hle hc)
  have hsmall : 2*f*(2*k+1) < Fintype.card κ :=
    (Nat.mul_le_mul_left _ (show 2*k+1 ≤ a*(k+1) by nlinarith)).trans_lt hcount
  obtain ⟨z,hz,hmem⟩ := relation (show q-c ≤ q by omega) (show c-1 ≤ q by omega)
    hD hD hDx hDy hDx hDy hf hf hu hu hI hI hz hjk hsmall hdense r s hrs
  obtain ⟨A,hA⟩ := z.property
  obtain ⟨B,hB⟩ := hmem
  refine ⟨A.val,B.val,?_,?_⟩
  · rintro ⟨P,hP⟩
    apply hz
    apply Subtype.ext
    change z.val = 0
    rw [← hA]
    ext i
    change A.val.evalEval (u i) (v i) = 0
    rw [hP,evalEval_mul,hI,zero_mul]
  apply vanishing hD hDx hDy hf hu hI hcount
  · rw [show a*(k+1) = a+a*k by ring]
    exact Submodule.sub_mem _
      (mul_mem_box (form_mem r s (by omega : 1 ≤ a) (by omega)) (pow_mem_box B.property _))
      (mul_mem_box (form_mem _ _ (by omega : 1 ≤ a) (by omega)) (pow_mem_box A.property _))
  intro i
  have heq : B.val.evalEval (u i) (v i) = (r-u i)^(q-c)*(s-v i)^(c-1) *
      A.val.evalEval (u i) (v i) := by
    change boxEval u v k B i = (value u v r s (q-c) (c-1) * boxEval u v k A) i
    rw [hA,hB]
  simp only [evalEval_sub,evalEval_mul,form_eval,evalEval_pow]
  exact transfer hq hac ha hc (huv i) (hvu i) heq

end Tilt
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate PaleyClass PaleyLimit.Fiber

/- Use the general descent from our PaleyDensitySpectrum. We adapt its
private specialization argument to a powered diagonal factor. -/
section Fibers

variable {k : Type*} [Field k]

private lemma cut_C (r : k) (A : k[X]) : cut r (C A) = C (A.eval r) :=
  map_C (evalRingHom r)

private lemma cut_Y (r : k) : cut r Y = X := map_X (evalRingHom r)

private lemma cut_surjective (r : k) : Function.Surjective (cut r) := by
  intro P
  refine ⟨P.map C, ?_⟩
  change (P.map C).map (evalRingHom r) = P
  have he : (evalRingHom r).comp C = RingHom.id k := by ext x; simp
  rw [map_map, he, Polynomial.map_id]

private lemma cut_kernel (r : k) (A : k[X][Y]) :
    cut r A = 0 ↔ C (X - C r) ∣ A := by
  rw [C_dvd_iff_dvd_coeff]
  change A.map (evalRingHom r) = 0 ↔ _
  simp only [dvd_iff_isRoot, IsRoot.def]
  constructor
  · intro h i
    simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (·.coeff i) h
  · intro h
    ext i
    rw [coeff_map, coeff_zero, coe_evalRingHom, h]

theorem weighted_cut {n : ℕ} (hn : 2 ≤ n) {D A B J : k[X][Y]} (r s : k)
    (hD : Irreducible D) (hd : D.natDegree ≠ 0)
    (hf : Squarefree (cut r D)) (hj : IsCoprime (cut r D) (cut r J))
    (hA : ¬ D ∣ A)
    (h : D ∣ C (X - C r) * (-(CC s - Y)^(n-1)) * B ^ n - J * A ^ n) :
    cut r D ∣ X - C s := by
  let I := Ideal.span ({D} : Set k[X][Y])
  let _ : I.IsPrime := (Ideal.span_singleton_prime hD.ne_zero).mpr hD.prime
  suffices hq : ∀ (Q : Type _) [CommRing Q] [IsDomain Q] (π : k[X][Y] →+* Q),
      Function.Surjective π → (∀ Z, π Z = 0 ↔ D ∣ Z) → cut r D ∣ X - C s by
    apply hq (k[X][Y] ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    intro Z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  intro Q _ _ π hs hπ
  have ht : π (C (X - C r)) ≠ 0 := by
    intro hz
    have ht' := (hπ _).mp hz
    have hn : (C (X - C r) : k[X][Y]) ≠ 0 :=
      (map_ne_zero_iff _ C_injective).mpr (X_sub_C_ne_zero r)
    have hh := natDegree_le_of_dvd ht' hn
    rw [natDegree_C] at hh
    exact hd (Nat.eq_zero_of_le_zero hh)
  have he := (hπ _).mpr h
  rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, sub_eq_zero] at he
  obtain ⟨U, V, _, _, hres⟩ :=
    exists_mul_add_mul_eq_C_resultant D A le_rfl le_rfl (Or.inl hd)
  obtain ⟨G, hg, hg'⟩ :=
    (resultant D A).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (res_ne hD hd hA) r
  have hnG : IsUnit (cut r (C G)) := by
    rw [cut_C, isUnit_C, isUnit_iff_ne_zero]
    exact mt dvd_iff_isRoot.mpr hg'
  have hm : π A ∣ π (C (X - C r)) ^ (resultant D A).rootMultiplicity r * π (C G) := by
    refine ⟨π V, ?_⟩
    have hh := congrArg π hres
    rw [hg, map_mul, map_pow, map_add, map_mul, (hπ D).mpr dvd_rfl, zero_mul, zero_add,
      map_mul, map_mul, map_pow] at hh
    exact hh.symm
  have hc := descend π (cut r) D (C (X - C r)) (-(CC s - Y)^(n-1)) J hπ (cut_kernel r)
    hn hs (cut_surjective r) ht hf hj A B he (C G) hnG _ hm
  rw [map_neg,map_pow,map_sub,cut_Y,show CC s = (C (C s) : k[X][Y]) from rfl,
    cut_C,eval_C,dvd_neg,hf.dvd_pow_iff_dvd (show n-1 ≠ 0 by omega),← neg_sub,dvd_neg] at hc
  exact hc

end Fibers

section Classification

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {p f e : ℕ} {F D : K[X][Y]}

private lemma avoidGraph (hD : D ≠ 0) (hep : (swap D).natDegree < p) :
    D.eval (X ^ p) ≠ 0 := by
  intro hz
  have hv : Y - C (X ^ p) ∣ D := dvd_iff_isRoot.mpr hz
  have hh := natDegree_le_of_dvd (map_dvd swap hv) (by simpa using hD)
  rw [map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hep.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hep

private lemma avoidInverseGraph (hF : Irreducible F) (hfp : F.natDegree < p)
    (r s : L) (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ F ∣ P) :
    s ^ p ≠ r := by
  intro hz
  have hv : F ∣ C X - Y ^ p := (hker _).mp (by
    rw [Polynomial.map_sub, map_C, Polynomial.map_pow, Polynomial.map_X, evalEval_sub,
      evalEval_C, evalEval_pow, evalEval_X]
    change (X.map (algebraMap K L)).eval r - s ^ p = 0
    rw [map_X, eval_X, hz, sub_self])
  have hs := map_dvd swap hv
  rw [map_sub, map_pow, swap_X, swap_Y, ← map_pow] at hs
  have hu := (Irreducible.map swap hF).dvd_symm (irreducible_X_sub_C (X ^ p)) hs
  have hh := natDegree_le_of_dvd (map_dvd swap hu) (by simpa using hF.ne_zero)
  rw [swap_swap_apply, map_sub, swap_Y, swap_C, Polynomial.map_pow, Polynomial.map_X,
    natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow] at hh
  · exact hfp.not_ge hh
  · rw [natDegree_C, natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hfp

private lemma avoidNumerator (a : ℕ) (hD : D ≠ 0) (hep : (swap D).natDegree < p)
    (r s : L) (hs : s ^ p ≠ r)
    (hi : Function.Injective ((evalRingHom r).comp (mapRingHom (algebraMap K L)))) :
    IsCoprime (cut r (D.map (mapRingHom (algebraMap K L))))
      (cut r (form (s^p) (r^p) 1 (a-1))) := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  have hr : φ X = r := by
    change (X.map (algebraMap K L)).eval r = r
    rw [map_X, eval_X]
  have hv : cut r (D.map (mapRingHom (algebraMap K L))) = D.map φ := map_map _ _ _
  rw [hv,form,pow_one,mul_comm (CC (s^p) - C X),map_mul,map_pow,map_sub,map_sub,cut_Y,
    show CC (r ^ p) = (C (C (r ^ p)) : L[X][Y]) from rfl,
    show CC (s ^ p) = (C (C (s ^ p)) : L[X][Y]) from rfl,
    cut_C, cut_C, cut_C, eval_C, eval_C, eval_X]
  apply IsCoprime.mul_right
  · apply IsCoprime.pow_right
    rw [← neg_sub]
    apply IsCoprime.neg_right
    apply IsCoprime.symm
    apply (irreducible_X_sub_C (r ^ p)).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def, ← hr, ← map_pow, eval_map_apply]
    exact (map_ne_zero_iff _ hi).mpr (avoidGraph hD hep)
  · have hu : IsUnit (C (s ^ p) - C r : L[X]) := by
      rw [← map_sub, isUnit_C, isUnit_iff_ne_zero]
      exact sub_ne_zero.mpr hs
    obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
    exact ⟨0, u, by rw [zero_mul, zero_add, mul_comm]; exact hu.symm⟩

theorem classify {q n : ℕ} (hn : 2 ≤ n)
    (hD : Irreducible D) (hDL : Irreducible (D.map (mapRingHom (algebraMap K L))))
    (hDx : (swap D).natDegree = e) (hDy : D.natDegree = e)
    (he : 0 < e) (heq : e < q) (hsep : derivative D ≠ 0)
    (r s : L) (hker : ∀ P : K[X][Y],
      (P.map (mapRingHom (algebraMap K L))).evalEval r s = 0 ↔ D ∣ P)
    {A B : L[X][Y]}
    (hA : ¬ D.map (mapRingHom (algebraMap K L)) ∣ A)
    (hcongr : D.map (mapRingHom (algebraMap K L)) ∣
       form r s 1 (n-1) * B ^ n - form (s^q) (r^q) 1 (n-1) * A ^ n) :
    e = 1 := by
  let φ := (evalRingHom r).comp (mapRingHom (algebraMap K L))
  let E := D.map (mapRingHom (algebraMap K L))
  have hi : Function.Injective φ := transcendence (hDy.symm ▸ he) r s hker
  have hcut : cut r E = D.map φ := map_map _ _ _
  have hd : E.natDegree = e :=
    (natDegree_map_eq_of_injective (mapPoly_injective (algebraMap K L).injective) D).trans hDy
  have hcd : (cut r E).natDegree = e := by
    rw [hcut, natDegree_map_eq_of_injective hi, hDy]
  have hsq : Squarefree (cut r E) := by
    rw [hcut]
    exact genericSquarefree hD (hDy.symm ▸ he) hsep hi
  have hs := avoidInverseGraph hD (hDy.symm ▸ heq) r s hker
  have hj := avoidNumerator n hD.ne_zero (hDx.symm ▸ heq) r s hs hi
  have hab : form r s 1 (n-1) = C (X - C r) * (-(CC s - Y)^(n-1)) := by
    rw [form,pow_one,map_sub,show CC r = (C (C r) : L[X][Y]) from rfl]
    ring
  rw [hab] at hcongr
  have hv : cut r E ∣ X - C s :=
    weighted_cut hn r s hDL (hd.symm ▸ he.ne') hsq hj hA hcongr
  have hh := natDegree_le_of_dvd hv (X_sub_C_ne_zero _)
  rw [hcd,natDegree_X_sub_C] at hh
  exact Nat.le_antisymm hh he

end Classification

end Tilt
end PowerLimit
end

noncomputable section

namespace PowerLimit

namespace Tilt

open Polynomial Polynomial.Bivariate Finset PaleyCurve PaleyClass

variable {K : Type*} [Field K] {p q m a c f : ℕ}

/-- The choice of box radius twice the contact order works uniformly,
even when the small degree equals the contact order. -/
lemma budget {w M : ℕ} (hw : w = q.sqrt) (hf : 0 < f) (hfw : f ≤ w)
    (ha : 2 ≤ a) (hM : 64*a*w*f < M) :
    2*f*(a*(2*w+1)) < M ∧
    2*f*q*(f*(2*(2*w)+2-f)) < M*(w*(f*(2*(2*w-w)+2-f))) := by
  have hw₀ := hf.trans_le hfw
  have hq : q ≤ 4*w*w := by
    have h := Nat.lt_succ_sqrt q
    rw [← hw] at h
    nlinarith
  constructor
  · calc
      _ ≤ 2*f*(a*(3*w)) := by gcongr; omega
      _ ≤ 64*a*w*f := by ring_nf; omega
      _ < _ := hM
  have hbig : 48*w*f < M := by
    apply lt_of_le_of_lt _ hM
    rw [show 48*w*f = 48*1*w*f by ring]
    gcongr <;> omega
  calc
    _ ≤ 2*f*(4*w*w)*(f*(6*w)) := by gcongr; omega
    _ = 48*w*f*(w*(f*w)) := by ring
    _ < M*(w*(f*w)) := Nat.mul_lt_mul_of_pos_right hbig (by positivity)
    _ ≤ _ := by gcongr; omega

theorem component [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = f) (hDy : D.natDegree = f) (hf : 0 < f)
    (hfw : f ≤ q.sqrt) (hfq : f < q) (hsep : derivative D ≠ 0)
    {x y : ι → K} (hx : Function.Injective x)
    (hm : ∀ i, D.evalEval (x i) (y i) = 0)
    (hq : q = p^m) (ha : 2 ≤ a) (hc : 0 < c) (hac : a*c = q+1)
    (hxy : ∀ i, x i ^ q = y i) (hyx : ∀ i, y i ^ q = x i)
    (hsq : ∀ i j, (x i-x j)^c = (y i-y j)^c)
    (hwidth : 64*a*q.sqrt*f < Fintype.card ι) : f = 1 := by
  obtain ⟨hcount,hdense⟩ := budget rfl hf hfw ha hwidth
  apply atGeneric hD
  intro L _ _ r s hker
  let φ := algebraMap K L
  have hi : Function.Injective φ := φ.injective
  let _ : CharP L p := (φ.charP_iff hi p).mp inferInstance
  let _ : Infinite L :=
    Infinite.of_injective _ (transcendence (hDy.symm ▸ hf) r s hker)
  have hDL := liftIrreducible (L := L) hD
  have hdeg (P : K[X][Y]) : (P.map (mapRingHom φ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (mapPoly_injective hi) P
  have hs : (swap (D.map (mapRingHom φ))).natDegree = f := by
    rw [swap_mapHom,hdeg];exact hDx
  have hsqL (i j : ι) : (φ (x i)-φ (x j))^c = (φ (y i)-φ (y j))^c := by
    simpa only [map_pow,map_sub] using congrArg φ (hsq i j)
  have hv (i : ι) := (liftEval φ D (x i) (y i)).trans (by rw [hm i,map_zero])
  obtain ⟨A,B,hA,hh⟩ := Tilt.lift (u := φ ∘ x) (v := φ ∘ y)
    hDL hs ((hdeg D).trans hDy) hf (hi.comp hx) hv hq hac ha hc
    (fun i => (map_pow φ (x i) q).symm.trans (congrArg φ (hxy i)))
    (fun i => (map_pow φ (y i) q).symm.trans (congrArg φ (hyx i)))
    hsqL (by omega) hcount hdense r s ((hker D).mpr dvd_rfl)
  exact classify ha hD hDL hDx hDy hf hfq hsep r s hker hA hh

theorem balanced [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    {ι : Type*} [Fintype ι] {D : K[X][Y]} (hD : Irreducible D)
    (hDx : xdeg D = f) (hDy : D.natDegree = f) (hf : 0 < f)
    (hfw : f ≤ q.sqrt) (hfq : f < q)
    {x y : ι → K} (hx : Function.Injective x)
    (hm : ∀ i, D.evalEval (x i) (y i) = 0)
    (hq : q = p^m) (ha : 2 ≤ a) (hc : 0 < c) (hac : a*c = q+1)
    (hxy : ∀ i, x i ^ q = y i) (hyx : ∀ i, y i ^ q = x i)
    (hsq : ∀ i j, (x i-x j)^c = (y i-y j)^c)
    (hwidth : 64*a*q.sqrt*f < Fintype.card ι) : f = 1 := by
  rcases PaleyLimit.one_projection (p := p) hD with hs|hs
  · exact component hD hDx hDy hf hfw hfq hs hx hm hq ha hc hac hxy hyx hsq hwidth
  have hy : Function.Injective y :=
    fun i j he => hx (by rw [← hyx i,← hyx j,he])
  have hms (i) : (swap D).evalEval (y i) (x i) = 0 := by
    simpa using (PaleyDense.transpose_eval (RingHom.id K) (x i) (y i) D).trans
      (by rw [hm i,map_zero])
  exact component (Irreducible.map swap hD) (by rw [xdeg,swap_swap_apply,hDy])
    hDx hf hfw hfq hs hy hms hq ha hc hac hyx hxy (fun i j => (hsq i j).symm) hwidth

/-- Concentration from a low-degree equation for a set with a prescribed
power identity. The required size of the output can be chosen in advance. -/
theorem concentration [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hq : q = p^m) (ha : 2 ≤ a) (hc : 0 < c) (hac : a*c = q+1)
    (hbig : 4 ≤ q) {S : Finset K} (hi : ∀ z ∈ S, (z^q)^q = z)
    (hsq : ∀ z ∈ S, ∀ u ∈ S, (z-u)^c = (z^q-u^q)^c)
    {b d r : ℕ} (hd : d ≤ q.sqrt) (hr : 64*a*q.sqrt ≤ r)
    (hb : b*b+r*d < S.card)
    (F : K[X][Y]) (hF : F ≠ 0)
    (hX : xdeg F ≤ b) (hY : F.natDegree ≤ d)
    (hm : ∀ z ∈ S, F.evalEval z (z^q) = 0) :
    ∃ U ⊆ S, r < U.card ∧ PaleyMixed.HasMobius (fun i : U => i.val) q := by
  have hq' : 2 ≤ q.sqrt := Nat.le_sqrt.mpr hbig
  have hr' : 2*q.sqrt ≤ r :=
    (Nat.mul_le_mul_right q.sqrt (show 2 ≤ 64*a by omega)).trans hr
  have hx := calc
    b*xdeg F + r*F.natDegree ≤ b*b+r*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _ hY)
    _ < S.card := hb
  let σ := iterateFrobenius K p m
  have he (x : K) : σ x = x^q := by rw [hq]; exact iterateFrobenius_def _ _ x
  obtain ⟨D,U,hU,hD,hxy,hpos,hc',hsize,hvan⟩ :=
    PaleyDense.rich (s := S) (x := id) (y := (·^q)) (Set.injOn_id _)
      σ (fun i _ => he i) (fun i h => (he _).trans (hi _ h))
      (show d ≤ r by omega) F hF hX hY hm hx
  have hu : r < U.card := (Nat.le_mul_of_pos_right _ hpos).trans_lt hsize
  have hwidth : 64*a*q.sqrt*D.natDegree < Fintype.card U := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ hr).trans_lt hsize
  have hlt : D.natDegree < q := by
    have := Nat.sqrt_le q
    nlinarith
  have hone := balanced hD hxy rfl hpos (hc'.trans hd) hlt (x := fun i : U => i.val)
    (y := fun i => i.val^q) Subtype.val_injective (fun i => hvan _ i.property)
    hq ha hc hac (fun _ => rfl) (fun i => hi _ (hU i.property))
    (fun i j => hsq _ (hU i.property) _ (hU j.property)) hwidth
  refine ⟨U,hU,hu,PaleyMixed.line_mobius (x := id) hD (hxy.trans hone) hone
    ?_ (by omega) hvan⟩
  intro i j heq
  exact σ.injective ((he i).trans (heq.trans (he j).symm))
end Tilt
end PowerLimit
end
