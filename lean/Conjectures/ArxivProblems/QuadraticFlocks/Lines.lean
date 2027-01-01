import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Interpolation

/-!
# Lines in the Frobenius norm surface

On any null line where the Frobenius norm is a square, compare two
zeros related by Frobenius. At an appropriate transverse point the
result yields a rational polar functional.
-/

/-! Directional differentiation after an arbitrary field extension. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L]

def readAt (i : K →+* L) (a : Axis → L) : Ring3 K →+* L := eval₂Hom i a

def restrictLine (i : K →+* L) (a v : Axis → L) : Ring3 K →+* Polynomial L :=
  eval₂Hom (Polynomial.C.comp i) (fun j => Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X)

@[simp] lemma read_C (i : K →+* L) (a : Axis → L) (t : K) : readAt i a (C t) = i t := by
  simp [readAt]
@[simp] lemma read_X (i : K →+* L) (a : Axis → L) (j : Axis) : readAt i a (X j) = a j := by
  simp [readAt]
@[simp] lemma line_C (i : K →+* L) (a v : Axis → L) (t : K) :
    restrictLine i a v (C t) = Polynomial.C (i t) := by simp [restrictLine]
@[simp] lemma line_X (i : K →+* L) (a v : Axis → L) (j : Axis) :
    restrictLine i a v (X j) = Polynomial.C (a j) + Polynomial.C (v j) * Polynomial.X := by
  simp [restrictLine]

lemma along_line (i : K →+* L) (a v : Axis → L) (F : Ring3 K) (t : L) :
    (restrictLine i a v F).eval t = readAt i (fun j => a j + v j * t) F := by
  suffices (Polynomial.evalRingHom t).comp (restrictLine i a v) =
      readAt i (fun j => a j + v j*t) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext <;> intro j <;> simp

@[simp] lemma line_base (i : K →+* L) (a v : Axis → L) (F : Ring3 K) :
    (restrictLine i a v F).eval 0 = readAt i a F := by simp only [along_line,mul_zero,add_zero]

def isotropic (v : Axis → L) : Prop := v .x * v .y + v .z^2 = 0

lemma Bound.line {n : ℕ} {F : Ring3 K} (d : Bound n F)
    (i : K →+* L) (a : Axis → L) {v : Axis → L} (h : isotropic v) :
    (restrictLine i a v F).natDegree ≤ n := by
  have eq : restrictLine i a v (quad K) =
      Polynomial.C (a .x * a .y + a .z^2) +
      Polynomial.C (a .x * v .y + v .x * a .y + 2*a .z*v .z)*Polynomial.X := by
    unfold isotropic at h
    have u := congrArg (Polynomial.C : L →+* Polynomial L) h
    simp only [map_add,map_pow,map_mul,map_zero] at u
    simp [quad,map_ofNat]
    linear_combination Polynomial.X^2 * u
  induction d with
  | c => simp
  | add _ _ h1 h2 => rw [map_add]; exact Polynomial.natDegree_add_le_of_degree_le h1 h2
  | coord _ j hi =>
    rw [map_mul, mul_comm,line_X]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add hi ?_)
    compute_degree
  | norm _ hi =>
    rw [map_mul,mul_comm,eq]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add hi ?_)
    compute_degree

lemma diff_line (i : K →+* L) (a v : Axis → L) (F : Ring3 K) :
    Polynomial.derivative (restrictLine i a v F) =
      Polynomial.C (v .x) * restrictLine i a v (pderiv .x F) +
      Polynomial.C (v .y) * restrictLine i a v (pderiv .y F) +
      Polynomial.C (v .z) * restrictLine i a v (pderiv .z F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add f g h1 h2 => simp only [map_add,h1,h2]; ring
  | mul_X f j hi =>
    rw [map_mul, Polynomial.derivative_mul, hi]
    cases j <;> simp [pderiv_X] <;> ring

end ConeFlocks

end

/-! Orthogonality on the ternary null cone. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

def polar (a b : Axis → K) := a .x*b .y + a .y*b .x + 2*a .z*b .z

lemma polar_symm (a b : Axis → K) : polar a b = polar b a := by unfold polar; ring

lemma polar_scale (c : K) (a b : Axis → K) :
    polar a (fun i => c * b i) = c * polar a b := by unfold polar; ring

lemma polar_shift (a b v : Axis → K) (t : K) :
    polar (fun i => a i + v i * t) b = polar a b + polar v b * t := by unfold polar; ring

lemma polar_null {a : Axis → K} (h : isotropic a) : polar a a = 0 := by
  unfold polar
  unfold isotropic at h
  linear_combination 2*h

/-- Two perpendicular null vectors have all their two by two minors zero. -/
lemma wedge_zero {a b : Axis → K} (ha : isotropic a) (hb : isotropic b) (p : polar a b = 0)
    (i j : Axis) : a i * b j = a j * b i := by
  unfold isotropic at ha hb
  unfold polar at p
  have xy : a .x * b .y = a .y * b .x := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination (a .x*b .y + a .y*b .x - 2*a .z*b .z)*p +
      4*(a .z^2*hb - b .x*b .y*ha)
  have xz : a .x * b .z = a .z * b .x := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination a .x^2*hb + b .x^2*ha - a .x*b .x*p
  have yz : a .y * b .z = a .z * b .y := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination a .y^2*hb + b .y^2*ha - a .y*b .y*p
  cases i <;> cases j <;>
    first | rfl | exact xy | exact xy.symm | exact xz | exact xz.symm | exact yz | exact yz.symm

lemma proportional {a b : Axis → K} (ha : isotropic a) (hb : isotropic b)
    (p : polar a b = 0) (i : Axis) (hi : a i ≠ 0) :
    ∃ c, b = fun j => c * a j := by
  refine ⟨b i/a i,?_⟩
  funext j
  field_simp
  linear_combination wedge_zero ha hb p i j

def dir (t : K) : Axis → K := triple (-t^2) 1 t

lemma dir_null (t : K) : isotropic (dir t) := by simp [isotropic,dir,triple]

end ConeFlocks

end

/-! The relative Frobenius and descent to the finite field. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {L : Type*} [Field L] (i : K →+* L)

/-- Relative Frobenius acting on scalars in the ambient field. -/
def sigma (_i : K →+* L) : L →+* L where
  toFun x := x ^ Fintype.card K
  map_zero' := zero_pow Fintype.card_pos.ne'
  map_one' := one_pow _
  map_mul' a b := mul_pow a b _
  map_add' a b := by
    obtain ⟨n,hp,e⟩ := FiniteField.card K (ringChar K)
    let _ : Fact (ringChar K).Prime := ⟨hp⟩
    let _ : CharP L (ringChar K) := charP_of_injective_ringHom _i.injective _
    rw [e, add_pow_expChar_pow]

@[simp] lemma sigma_on (b : K) : sigma i (i b) = i b := by
  change (i b)^Fintype.card K = _
  rw [← map_pow,FiniteField.pow_card]

lemma descend {t : L} (e : sigma i t = t) : ∃ b, i b = t := by
  let g : Polynomial K := Polynomial.X^Fintype.card K - Polynomial.X
  have nz : g ≠ 0 := by
    intro z
    have := Polynomial.natDegree_X_pow_sub_X (R:=K) (Fintype.one_lt_card (α:=K))
    rw [show Polynomial.X^Fintype.card K - (Polynomial.X : Polynomial K) = 0 from z,
      Polynomial.natDegree_zero] at this
    exact Fintype.card_pos.ne this
  have h : t ∈ (g.map i).roots := by
    rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff i.injective).mpr nz)]
    simp [Polynomial.IsRoot,g,show t^Fintype.card K = t from e]
  have hs : g.roots.card = g.natDegree := by
    rw [show g = Polynomial.X^Fintype.card K - Polynomial.X from rfl,
      FiniteField.roots_X_pow_card_sub_X,Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card,
      Finset.card_val,card_univ]
  rw [← Polynomial.roots_map_of_injective_of_card_eq_natDegree i.injective hs,
    Multiset.mem_map] at h
  obtain ⟨b,_,hb⟩ := h
  exact ⟨b,hb⟩

lemma sigma_null {a : Axis → L} (h : isotropic a) :
    isotropic (fun j => sigma i (a j)) := by
  simpa [isotropic] using congrArg (sigma i) (show a .x * a .y + a .z ^ 2 = 0 from h)

lemma sigma_polar (a b : Axis → L) :
    sigma i (polar a b) = polar (fun j => sigma i (a j)) (fun j => sigma i (b j)) := by
  simp [polar,map_ofNat]

end ConeFlocks

end

/-! The first-order condition on a line where the Frobenius norm is square. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {L : Type*} [Field L] (i : K →+* L)

def displacement (a : Axis → L) : Axis → L := fun j => sigma i (a j) - a j

def travel (a v : Axis → L) (t : L) := fun j => a j + v j*t

lemma line_zero {a v : Axis → L} {R : Polynomial L}
    (e : restrictLine i a v (frobNorm (Fintype.card K)) = R^2) (t : L) :
    isotropic (displacement i (travel a v t)) ↔ R.eval t = 0 := by
  rw [← sq_eq_zero_iff (a:=R.eval t), ← Polynomial.eval_pow,e.symm,along_line]
  simp [isotropic,displacement,travel,sigma,frobNorm]

lemma line_differential (a v : Axis → L) (t : L) :
    (Polynomial.derivative (restrictLine i a v (frobNorm (Fintype.card K)))).eval t =
      -polar (displacement i (travel a v t)) v := by
  have p (f : Ring3 K) (j : Axis) : pderiv j (f^Fintype.card K) = 0 := by
    rw [pderiv_pow, poly_card_cast,zero_mul,zero_mul]
  rw [diff_line]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,along_line]
  unfold frobNorm
  simp only [map_add,pderiv_mul,map_sub,p,pderiv_X]
  rw [pderiv_pow,pderiv_pow,pderiv_pow]
  simp [p,pderiv_X,polar,displacement,sigma,travel,map_ofNat]
  ring

lemma contact {a v : Axis → L} {R : Polynomial L}
    (e : restrictLine i a v (frobNorm (Fintype.card K)) = R^2)
    (t : L) (hz : R.eval t = 0 ∨ R.natDegree = 0) :
    polar (displacement i (travel a v t)) v = 0 := by
  rw [← neg_eq_zero, ← line_differential,e]
  rcases hz with h|h
  · simp [Polynomial.derivative_pow,h]
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h, ← map_pow]
    rw [Polynomial.derivative_C, Polynomial.eval_zero]

end ConeFlocks

end

/-! The two geometric types of square-norm lines. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {L : Type*} [Field L] (i : K →+* L) {a v : Axis → L}

lemma polar_displace (h : isotropic v) (t : L) :
    polar (displacement i (travel a v t)) v =
    polar (displacement i a) v + polar (fun j => sigma i (v j)) v * sigma i t := by
  simp only [polar,displacement,travel,map_add,map_mul]
  unfold isotropic at h
  linear_combination -2*t*h

lemma second_point {t c : L}
    (s : displacement i (travel a v t) = fun j => c * v j) :
    displacement i (travel a v (t+c)) = fun j => sigma i c * sigma i (v j) := by
  funext j
  have e := congrFun s j
  simp only [displacement,travel,map_add,map_mul] at e ⊢
  linear_combination e

lemma displaced_null {c : L} (h : isotropic v) :
    isotropic (fun j => sigma i c * sigma i (v j)) := by
  have e := sigma_null i h
  unfold isotropic at e ⊢
  linear_combination (sigma i c)^2 * e

/-- A null ruling with square Frobenius norm either meets a rational point
or has rational direction and rational polar offset after normalization. -/
lemma alternatives [IsAlgClosed L] (h : isotropic v) (b : Axis) (hb : v b ≠ 0)
    {R : Polynomial L} (e : restrictLine i a v (frobNorm (Fintype.card K)) = R^2) :
    (∃ t : L, ∀ j, sigma i (travel a v t j) = travel a v t j) ∨
    (polar v (fun j => sigma i (v j)) = 0 ∧ polar (displacement i a) v = 0) := by
  by_cases d : R.natDegree = 0
  · right
    have x := contact i e 0 (.inr d)
    have y := contact i e 1 (.inr d)
    rw [polar_displace i h,map_zero,mul_zero,add_zero] at x
    rw [polar_displace i h,map_one,mul_one,x,zero_add,polar_symm] at y
    exact ⟨y,x⟩
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root R (fun g =>
    d (by simp [Polynomial.natDegree,g]))
  have x := contact i e t (.inl ht)
  obtain ⟨c,hc⟩ := proportional h ((line_zero i e t).mpr ht) ((polar_symm _ _).trans x) b hb
  by_cases z : c = 0
  · refine .inl ⟨t, fun j => sub_eq_zero.mp ?_⟩
    simpa only [z,zero_mul,displacement] using congrFun hc j
  right
  have k := second_point i hc
  have ht' : R.eval (t+c) = 0 := (line_zero i e _).mp (by rw [k]; exact displaced_null i h)
  have y := contact i e (t+c) (.inl ht')
  rw [k,polar_symm,polar_scale] at y
  have w := (mul_eq_zero.mp y).resolve_left ((map_ne_zero_iff (sigma i) (sigma i).injective).mpr z)
  rw [polar_displace i h, polar_symm (fun j => sigma i (v j)), w,zero_mul,add_zero] at x
  exact ⟨w,x⟩

end ConeFlocks

end

/-! A rational polar functional cuts out each transverse intersection. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {L : Type*} [Field L] (i : K →+* L) {a v : Axis → L}

def liftPt (w : Pt K) := triple (i w.1) (i w.2.1) (i w.2.2)

lemma normalize_mark {c : L} (nz : polar a v ≠ 0)
    (hc : ∀ j, sigma i (v j) = c * v j)
    (h : sigma i (polar a v) = c * polar a v) :
    ∃ w : Pt K, polar a (liftPt i w) = 1 := by
  have x : ∀ j, sigma i (v j / polar a v) = v j / polar a v := by
    intro j
    rw [map_div₀,div_eq_div_iff ((map_ne_zero_iff (sigma i) (sigma i).injective).mpr nz) nz,h,hc]
    ring
  obtain ⟨s,hs⟩ := descend i (x .x)
  obtain ⟨t,ht⟩ := descend i (x .y)
  obtain ⟨u,hu⟩ := descend i (x .z)
  refine ⟨(s,t,u),?_⟩
  have eq : liftPt i (s,t,u) = fun j => (polar a v)⁻¹ * v j := by
    funext j
    cases j <;> simp [liftPt,triple,hs,ht,hu,div_eq_mul_inv,mul_comm]
  rw [eq,polar_scale,inv_mul_cancel₀ nz]

lemma rational_section [IsAlgClosed L] (ha : isotropic a) (hv : isotropic v)
    (gen : ¬ ∀ j, sigma i (a j) = a j) (trans : polar a v ≠ 0) {R : Polynomial L}
    (e : restrictLine i a v (frobNorm (Fintype.card K)) = R^2) :
    ∃ w : Pt K, polar a (liftPt i w) = 1 := by
  obtain ⟨b,hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra! h
    exact trans (by simp [polar,h])
  rcases alternatives i hv b hb e with ⟨t,ht⟩ | ⟨hp,hd⟩
  · have tn : t ≠ 0 := by
      rintro rfl
      exact gen (by simpa only [travel,mul_zero,add_zero] using ht)
    have hn : polar a (travel a v t) ≠ 0 := by
      unfold travel
      rw [polar_symm,polar_shift,polar_null ha,zero_add,polar_symm v]
      exact mul_ne_zero trans tn
    refine normalize_mark i (c:=1) hn (fun j => (ht j).trans (one_mul _).symm) ?_
    have z : polar a (travel a v t) =
        travel a v t .x * travel a v t .y + travel a v t .z^2 := by
      unfold travel polar
      unfold isotropic at ha hv
      linear_combination ha - t^2 * hv
    rw [one_mul,z,map_add,map_mul,map_pow,ht,ht,ht]
  · obtain ⟨c,hc⟩ := proportional hv (sigma_null i hv) hp b hb
    refine normalize_mark i trans (fun j => congrFun hc j) ?_
    rw [sigma_polar,hc,polar_scale]
    unfold displacement polar at hd
    unfold polar
    linear_combination c * hd

end ConeFlocks

end
