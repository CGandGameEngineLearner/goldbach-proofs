import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Normals
import Conjectures.ArxivProblems.QuadraticFlocks.Lines

/-!
# Integrating the null direction

Prove a line identity by successive contact through the permitted
order. Apply the Frobenius criterion to a simple root on the generic
pencil and recover the product on every generator.
-/

/-! Truncated divisibility in one formal parameter below the characteristic. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

open Polynomial

lemma next_order {n : ℕ} {F G : Polynomial K}
    (safe : ∀ j : ℕ, 0 < j → j ≤ n → (j:K) ≠ 0)
    (init : F.eval 0 = 0) (unit : G.eval 0 ≠ 0)
    (der : Polynomial.X^n ∣ G * derivative F) :
    Polynomial.X^(n+1) ∣ F := by
  have cop : IsCoprime Polynomial.X G := by
    rw [Polynomial.irreducible_X.coprime_iff_not_dvd,Polynomial.X_dvd_iff,
        coeff_zero_eq_eval_zero]
    exact unit
  have d : Polynomial.X^n ∣ derivative F := cop.pow_left.dvd_of_dvd_mul_left der
  apply X_pow_dvd_iff.mpr
  intro j hj
  cases j with
  | zero => exact (coeff_zero_eq_eval_zero _).trans init
  | succ j =>
    have e := X_pow_dvd_iff.mp d j (by omega)
    rw [coeff_derivative] at e
    have u := safe (j+1) (by omega) (by omega)
    rw [Nat.cast_succ] at u
    exact (mul_eq_zero.mp e).resolve_right u

lemma scalar_ne {L : Type*} [Field L] (i : K →+* L) (n : ℕ)
    (hn : n < ringChar K) (hpos : 0 < n) : (n:L) ≠ 0 := by
  rw [← map_natCast i]
  exact fun h => hn.not_ge (Nat.le_of_dvd hpos
    ((CharP.cast_eq_zero_iff K (ringChar K) n).mp ((map_eq_zero_iff i i.injective).mp h)))

lemma high_order {p : Polynomial K} {m : ℕ} (d : p.natDegree ≤ m)
    (h : Polynomial.X^(m+1) ∣ p) : p = 0 := by
  by_contra e
  have t := natDegree_le_of_dvd h e
  rw [natDegree_X_pow] at t
  omega

end ConeFlocks

end

/-! The null gradient transports its own direction. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- Twice the gradient for the polar pairing of XY + Z². -/
def velocity (D : Ring3 K) : Axis → Ring3 K :=
  triple (2 * pderiv .y D) (2 * pderiv .x D) (pderiv .z D)

def along (D F : Ring3 K) :=
  velocity D .x * pderiv .x F +
  velocity D .y * pderiv .y F +
  velocity D .z * pderiv .z F

lemma along_self (D : Ring3 K) : along D D = dual D := by
  unfold along dual velocity triple
  ring

lemma pd_four (j : Axis) : pderiv j (4 : Ring3 K) = 0 := by
  rw [show (4 : Ring3 K) = 2+2 by norm_num, map_add, pd_two,zero_add]

lemma along_grad (D : Ring3 K) (j : Axis) :
    2 * along D (pderiv j D) = pderiv j (dual D) := by
  unfold along velocity dual triple
  rw [map_add, pderiv_mul, pderiv_mul, pd_four, pderiv_pow,
    pderiv_comm .x j, pderiv_comm .y j, pderiv_comm .z j]
  push_cast
  ring

lemma along_velocity (D : Ring3 K) (j : Axis) :
    2 * along D (velocity D j) = velocity (dual D) j := by
  cases j
  · have e := along_grad D .y
    simp only [velocity,triple,along,pderiv_mul,pd_two] at e ⊢
    linear_combination 2 * e
  · have e := along_grad D .x
    simp only [velocity,triple,along,pderiv_mul,pd_two] at e ⊢
    linear_combination 2 * e
  · exact along_grad D .z

lemma transport {D H : Ring3 K} (e : dual D = D*H) (j : Axis) :
    2 * along D (velocity D j) = velocity D j * H + D * velocity H j := by
  rw [along_velocity, e]
  cases j <;> simp only [velocity,triple,pderiv_mul] <;> ring

lemma velocity_null {L : Type*} [Field L] (i : K →+* L) (a : Axis → L) {D : Ring3 K}
    (e : D ∣ dual D) (h : readAt i a D = 0) :
    isotropic (fun j => readAt i a (velocity D j)) := by
  have d := map_dvd (readAt i a) e
  rw [h,zero_dvd_iff] at d
  unfold isotropic
  refine Eq.trans ?_ d
  simp [dual,velocity,triple,map_ofNat]
  ring

end ConeFlocks

end

/-! Transport modulo powers of the line parameter. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L]
variable {i : K →+* L} {a v : Axis → L} {D H : Ring3 K} {b : Axis} {n : ℕ}

def deviation (i : K →+* L) (a v : Axis → L) (D : Ring3 K) (b j : Axis) :=
  restrictLine i a v (velocity D b) * Polynomial.C (v j) -
    Polynomial.C (v b) * restrictLine i a v (velocity D j)

lemma pull_step (h : ∀ j, (Polynomial.X : Polynomial L)^n ∣ deviation i a v D b j) (F : Ring3 K) :
    (Polynomial.X : Polynomial L)^n ∣ (restrictLine i a v (velocity D b)) * Polynomial.derivative ((restrictLine i a v) F) - Polynomial.C (v b) * (restrictLine i a v) (along D F) := by
  have t (j : Axis) := dvd_mul_of_dvd_left (h j) ((restrictLine i a v) (pderiv j F))
  rw [diff_line]
  convert dvd_add (dvd_add (t .x) (t .y)) (t .z) using 1
  simp only [along,deviation,map_add,map_mul]
  ring

lemma pull_self (e : dual D = D*H) (g : (Polynomial.X : Polynomial L)^n ∣ (restrictLine i a v) D)
    (h : ∀ j, (Polynomial.X : Polynomial L)^n ∣ deviation i a v D b j) :
    (Polynomial.X : Polynomial L)^n ∣ (restrictLine i a v (velocity D b)) * Polynomial.derivative ((restrictLine i a v) D) := by
  have t := pull_step h D
  rw [along_self, e, map_mul] at t
  have w := dvd_add t (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left g ((restrictLine i a v) H)) (Polynomial.C (v b)))
  rwa [sub_add_cancel] at w

lemma pull_cross (e : dual D = D*H) (g : (Polynomial.X : Polynomial L)^n ∣ (restrictLine i a v) D)
    (h : ∀ j, (Polynomial.X : Polynomial L)^n ∣ deviation i a v D b j) (j : Axis) :
    (Polynomial.X : Polynomial L)^n ∣ (2 * (restrictLine i a v (velocity D b))) * Polynomial.derivative (deviation i a v D b j) := by
  have t (l : Axis) : (Polynomial.X : Polynomial L)^n ∣ 2 * (restrictLine i a v (velocity D b)) * Polynomial.derivative ((restrictLine i a v) (velocity D l)) -
        Polynomial.C (v b) * (restrictLine i a v) (velocity D l) * (restrictLine i a v) H := by
    have z := congrArg (restrictLine i a v) (transport e l)
    simp only [map_add,map_mul,map_ofNat] at z
    have u := dvd_add (dvd_mul_of_dvd_left (pull_step h (velocity D l)) 2)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left g ((restrictLine i a v) (velocity H l))) (Polynomial.C (v b)))
    convert u using 1
    linear_combination Polynomial.C (v b) * z
  convert dvd_add (dvd_sub (dvd_mul_of_dvd_left (t b) (Polynomial.C (v j)))
      (dvd_mul_of_dvd_left (t j) (Polynomial.C (v b))))
        (dvd_mul_of_dvd_left (h j) (Polynomial.C (v b) * (restrictLine i a v) H)) using 1
  simp only [deviation, map_sub, Polynomial.derivative_mul,Polynomial.derivative_C]
  ring

end ConeFlocks

end

/-! Polynomial lines on null hypersurfaces below the characteristic. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L] {i : K →+* L} {a v : Axis → L} {D : Ring3 K}

/-- At a smooth zero of the hypersurface, a null gradient integrates to a full line. -/
lemma ruled {m : ℕ} (d : Bound m D) (small : m < ringChar K)
    (two : (2 : L) ≠ 0) (null : D ∣ dual D) (hA : readAt i a D = 0)
    (hv : ∀ j, v j = readAt i a (velocity D j)) (b : Axis) (hb : v b ≠ 0) :
    restrictLine i a v D = 0 := by
  have iso : isotropic v := by
    rw [funext hv]
    exact velocity_null i a null hA
  obtain ⟨H,e⟩ := null
  have unit : (restrictLine i a v (velocity D b)).eval 0 ≠ 0 := by
    rw [line_base, ← hv b]
    exact hb
  have prop (n : ℕ) (hn : n ≤ m+1) :
      (Polynomial.X : Polynomial L)^n ∣ restrictLine i a v D ∧ ∀ j, (Polynomial.X : Polynomial L)^n ∣ deviation i a v D b j := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨g,h⟩ := ih (by omega)
      have safe : ∀ j : ℕ, 0 < j → j ≤ n → (j : L) ≠ 0 :=
        fun j hj hs => scalar_ne i j (by omega) hj
      refine ⟨next_order safe (by rw [line_base,hA]) unit (pull_self e g h),fun j => ?_⟩
      refine next_order safe ?_ ?_ (pull_cross e g h j)
      · simp [deviation, ← hv]
      · rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
        exact mul_ne_zero two unit
  exact high_order (d.line i a iso) (prop (m+1) le_rfl).1

end ConeFlocks

end

/-! Transversality of the residual and the parameter line at a simple root. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L]

lemma polar_derivative (i : K →+* L) (u : Axis → L) (D : Ring3 K) (t : L) :
    polar (fun j => u j * t) (fun j => readAt i (fun k => u k * t) (velocity D j)) =
      2 * t * (Polynomial.derivative (restrictLine i 0 u D)).eval t := by
  rw [diff_line]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,along_line,
    Pi.zero_apply,zero_add,polar,velocity,triple,map_mul,map_ofNat]
  ring

lemma from_zero (i : K →+* L) (D : Ring3 K) :
    readAt i 0 D = i (point 0 D) := by
  suffices readAt i 0 = i.comp (point 0) from DFunLike.congr_fun this D
  apply MvPolynomial.ringHom_ext
  · intro b; simp [point]
  · intro j; cases j <;> simp [point]

lemma scaled_null {u : Axis → L} (hu : isotropic u) (t : L) :
    isotropic (fun j => u j * t) := by
  unfold isotropic at hu ⊢
  linear_combination t^2 * hu

lemma parameter_ne (i : K →+* L) (u : Axis → L) {D : Ring3 K} (nz : point 0 D ≠ 0) {t : L}
    (ht : (restrictLine i 0 u D).eval t = 0) : t ≠ 0 := by
  rintro rfl
  rw [line_base,from_zero,map_eq_zero_iff i i.injective] at ht
  exact nz ht

end ConeFlocks

end

/-! Every simple root on the generic pencil gives a rational row. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L] (j : Polynomial K →+* L)

lemma extend_pencil (F : Ring3 K) :
    (pencil 0 F).map j = restrictLine (j.comp Polynomial.C) 0 (dir (j Polynomial.X)) F := by
  suffices (Polynomial.mapRingHom j).comp (pencil 0) = restrictLine (j.comp Polynomial.C) 0 (dir (j Polynomial.X)) from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro t; simp [pencil]
  · intro b; cases b <;> simp [pencil,dir,triple]

variable [Fintype K]

lemma moving_parameter (inj : Function.Injective j) :
    sigma (j.comp Polynomial.C) (j Polynomial.X) ≠ (j Polynomial.X) := by
  intro e
  have et := inj (show j (Polynomial.X ^ Fintype.card K) = j Polynomial.X by rw [map_pow]; exact e)
  have h := congrArg Polynomial.natDegree et
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h
  exact (Fintype.one_lt_card (α:=K)).ne h.symm

lemma moving_point (inj : Function.Injective j) {t : L} (hn : t ≠ 0) :
    ¬ ∀ b, sigma (j.comp Polynomial.C) (dir (j Polynomial.X) b * t) = dir (j Polynomial.X) b * t := by
  intro h
  have fixed : sigma (j.comp Polynomial.C) t = t := by simpa [dir,triple] using h .y
  apply moving_parameter j inj
  apply mul_right_cancel₀ hn
  simpa [dir,triple,fixed] using h .z

lemma rational_root [IsAlgClosed L] (inj : Function.Injective j) (two : (2 : L) ≠ 0)
    {D B G : Ring3 K} {m : ℕ} (d : Bound m D) (small : m < ringChar K)
    (null : D ∣ dual D) (e : residual B = G * D) (nz : point 0 D ≠ 0)
    {t : L} (ht : ((pencil 0 D).map j).eval t = 0)
    (simpRoot : (Polynomial.derivative ((pencil 0 D).map j)).eval t ≠ 0) :
    ∃ w : Pt K, polar (fun b => dir (j Polynomial.X) b * t) (liftPt (j.comp Polynomial.C) w) = 1 := by
  rw [extend_pencil] at ht simpRoot
  let a := fun b => dir (j Polynomial.X) b * t
  let v := fun b => readAt (j.comp Polynomial.C) a (velocity D b)
  have nt := parameter_ne (j.comp Polynomial.C) _ nz ht
  have hz : readAt (j.comp Polynomial.C) a D = 0 := by
    rw [along_line] at ht
    simpa only [Pi.zero_apply,zero_add] using ht
  have hp : polar a v ≠ 0 := by
    unfold v a
    rw [polar_derivative]
    exact mul_ne_zero (mul_ne_zero two nt) simpRoot
  obtain ⟨b,hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra! H
    exact hp (by simp [polar,H])
  have hd := ruled d small two null hz (v:=v) (fun _ => rfl) b hb
  have pull := congrArg (restrictLine (j.comp Polynomial.C) a v) e
  rw [residual,map_sub,map_pow,map_mul,hd,mul_zero,sub_eq_zero] at pull
  exact rational_section (j.comp Polynomial.C) (scaled_null (dir_null (j Polynomial.X)) t) (velocity_null (j.comp Polynomial.C) a null hz)
    (moving_point j inj nt) hp pull

end ConeFlocks

end

/-! Rational affine factors through the chosen section. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

def cutting (w : Pt K) : Ring3 K :=
  1 - (C w.2.1 * X .x + C w.1 * X .y + C (2*w.2.2) * X .z)

def pieces (H : Finset (Pt K)) : Ring3 K := ∏ w ∈ H, cutting w

lemma cutting_deg (w : Pt K) : Bound 1 (cutting w) :=
  (Bound.one _).sub ((((Bound.var _).smul _).add ((Bound.var _).smul _)).add
    ((Bound.var _).smul _))

lemma pieces_deg (H : Finset (Pt K)) : Bound H.card (pieces H) := by
  classical
  induction H using Finset.induction_on with
  | empty => simpa [pieces] using Bound.one (K:=K) 0
  | @insert a H ha hi =>
    rw [card_insert_of_notMem ha]
    simpa [pieces,prod_insert ha,mul_comm] using hi.mul (cutting_deg a)

lemma pieces_base (H : Finset (Pt K)) : point 0 (pieces H) = 1 := by
  rw [pieces,map_prod]
  exact prod_eq_one fun w _ => by simp [point,cutting]

lemma project_cutting (w : Pt K) (u : Option K) :
    sweep 0 u (cutting w) = 1 - Polynomial.C (view w u) * Polynomial.X := by
  cases u <;> simp [cutting,sweep,ray,view,row,map_ofNat]
  ring

variable {L : Type*} [Field L]

lemma cut_zero (i : K →+* L) {u : Axis → L} {t : L} {w : Pt K}
    (h : polar (fun b => u b * t) (liftPt i w) = 1) :
    (restrictLine i 0 u (cutting w)).eval t = 0 := by
  rw [along_line]
  simp only [polar,liftPt,triple] at h
  simp [cutting,map_ofNat]
  linear_combination -h

end ConeFlocks

end

/-! The constant term and the simple roots determine the entire restriction. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {L : Type*} [Field L] (j : Polynomial K →+* L) {m : ℕ}

lemma interpolate (inj : Function.Injective j) {F : Ring3 K}
    (d : Bound m F) (base : point 0 F = 0)
    {S : Finset L} (card : S.card = m) (units : ∀ t ∈ S, t ≠ 0)
    (hz : ∀ t ∈ S, ((pencil 0 F).map j).eval t = 0) :
    cone 0 ∣ F := by
  classical
  have k : ((pencil 0 F).map j).natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans (d.pencil_deg 0)
  have h : (pencil 0 F).map j = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert 0 S) _
    · rw [card_insert_of_notMem (show (0:L) ∉ S from fun h => units 0 h rfl),card]
      exact Nat.lt_succ_of_le k
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · rw [extend_pencil,line_base,from_zero,base,map_zero]
    exact hz t ht
  obtain ⟨G,_,he⟩ := d.divide_generic 0 ((Polynomial.map_eq_zero_iff inj).mp h)
  exact ⟨G,he⟩

lemma factor_pencil (inj : Function.Injective j)
    {D : Ring3 K} (d : Bound m D) (nz : point 0 D ≠ 0)
    {H : Finset (Pt K)} (size : H.card ≤ m) {S : Finset L} (card : S.card = m)
    (hz : ∀ t ∈ S, ((pencil 0 D).map j).eval t = 0)
    (hit : ∀ t ∈ S, ∃ w ∈ H,
      polar (fun b => dir (j Polynomial.X) b * t) (liftPt (j.comp Polynomial.C) w) = 1) :
    cone 0 ∣ D - C (point 0 D) * pieces H := by
  apply interpolate j inj (d.sub (((pieces_deg H).mono size).smul _)) _ card
  · intro t ht
    have h := hz t ht
    rw [extend_pencil] at h
    exact parameter_ne _ _ nz h
  · intro t ht
    obtain ⟨w,hw,e⟩ := hit t ht
    have z := hz t ht
    rw [extend_pencil] at z
    rw [extend_pencil,map_sub,map_mul,Polynomial.eval_sub,Polynomial.eval_mul,z,
      pieces,map_prod,Polynomial.eval_prod,prod_eq_zero hw (cut_zero _ e),mul_zero,sub_zero]
  · rw [map_sub,map_mul,pieces_base,mul_one]
    simp [point]

end ConeFlocks

end
