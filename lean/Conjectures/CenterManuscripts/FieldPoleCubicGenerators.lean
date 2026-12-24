import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap

open Conjectures.CenterManuscripts.PlaneHighAux Polynomial

namespace PoleFiltration

abbrev Place (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ z : F, z ∈ v ∨ z⁻¹ ∈ v}

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem dimension [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] : dimensionOne K F := by
  have base : IsTranscendenceBasis K (fun _ : Unit => (RatFunc.X : RatFunc K)) := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, Set.range_const, RatFunc.adjoin_X]
    infer_instance
  intro x ht z
  have ind : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h := (ind.isTranscendenceBasis_of_trdeg_le_of_finite
    (base.algebraMap_comp (A := F)).cardinalMk_eq_trdeg.ge).isAlgebraic_field
  rw [Set.range_const] at h
  exact h.1 z

variable (v : Place K F)

def away (x : F) := ∀ w : Place K F, w ≠ v → x ∈ w.1

theorem zeroChart (z : F) : regular K 0 z ↔ IsAlgebraic K z := by
  have e : Algebra.adjoin K ({0} : Set F) = ⊥ :=
    bot_unique (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (zero_mem _)))
  rw [regular_adjoin]
  suffices ∀ A : Subalgebra K F, A = ⊥ → (IsIntegral A z ↔ IsAlgebraic K z) from this _ e
  rintro _ rfl
  refine ⟨fun h => Subalgebra.isAlgebraic_of_isAlgebraic_bot h.isAlgebraic, fun h => ?_⟩
  exact h.isIntegral.tower_top

theorem everywhere {z : F} (h : ∀ w : Place K F, z ∈ w.1) : IsAlgebraic K z := by
  apply (zeroChart _).mp
  intro W hW _
  let A : Subalgebra K F := { W.toSubring with algebraMap_mem' := hW }
  by_cases hA : A = ⊤
  · change z ∈ A
    rw [hA]
    trivial
  exact h ⟨A,hA,W.mem_or_inv_mem⟩

theorem regularConst {z : F} (h : IsAlgebraic K z) : z ∈ v.1 :=
  (zeroChart _).mpr h ⟨v.1.toSubring,v.2.2⟩ v.1.algebraMap_mem v.1.zero_mem

theorem residue (φ : v.1 →ₐ[K] K) (z : F) (hz : z ∈ v.1) :
    ∃ c : K, z = algebraMap K F c ∨ (z - algebraMap K F c)⁻¹ ∉ v.1 := by
  let u : v.1 := ⟨z,hz⟩
  refine ⟨φ u, or_iff_not_imp_left.mpr fun h hi => ?_⟩
  have e : (u - algebraMap K v.1 (φ u)) * (⟨_,hi⟩ : v.1) = 1 :=
    Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr h))
  apply_fun φ at e
  simp at e

theorem constants (φ : v.1 →ₐ[K] K) {z : F} (ha : away v z) (hz : z ∈ v.1) :
    ∃ c : K, z = algebraMap K F c := by
  classical
  have h := everywhere (z := z) fun w => if e : w = v then e.symm ▸ hz else ha w e
  obtain ⟨c,hc⟩ := residue v φ z hz
  exact ⟨c,hc.resolve_right fun h' => h' (regularConst v (h.sub (isAlgebraic_algebraMap c)).inv)⟩

def bound (t : F) (n : ℕ) (x : F) := x / t^n ∈ v.1

theorem up {t x : F} (ht : t ∉ v.1) {n} (h : bound v t n x) (m : ℕ) :
    bound v t (n+m) x := by
  have hi := (v.2.2 t).resolve_left ht
  unfold bound
  rw [pow_add, ← div_div,div_eq_mul_inv,← inv_pow]
  exact v.1.mul_mem h (v.1.pow_mem hi _)

theorem clear {t x : F} (ht : t ∉ v.1) (hx : Transcendental K x)
    (ha : away v x) (n : ℕ) (hb : bound v t n x)
    (dim : dimensionOne K F) (z : F) :
    ∃ p : K[X], aeval x p ≠ 0 ∧ away v (aeval x p*z) ∧
      ∃ m : ℕ, bound v t m (aeval x p*z) := by
  obtain ⟨p,hp,hz⟩ := clear_over dim hx z
  refine ⟨p,hp,fun w hw => hz ⟨w.1.toSubring,w.2.2⟩ w.1.algebraMap_mem (ha w hw),?_⟩
  have base : ∀ a ∈ v.1, ∃ k, bound v t k a := fun a h => ⟨0,by simpa [bound]⟩
  let W : ValuationSubring F :=
    { add_mem' := by
        rintro a b ⟨k,hk⟩ ⟨j,hj⟩
        refine ⟨k+j,?_⟩
        rw [bound,add_div]
        exact v.1.add_mem (up v ht hk j) (by rw [add_comm k];exact up v ht hj k)
      carrier := {a | ∃ k, bound v t k a}
      zero_mem' := base _ v.1.zero_mem
      one_mem' := base _ v.1.one_mem
      neg_mem' := by
        rintro a ⟨k,hk⟩
        exact ⟨k,by rw [bound,neg_div]; exact v.1.neg_mem hk⟩
      mul_mem' := by
        rintro a b ⟨k,hk⟩ ⟨j,hj⟩
        exact ⟨k+j,by rw [bound,pow_add,← div_mul_div_comm];exact v.1.mul_mem hk hj⟩
      mem_or_inv_mem' := fun a => (v.2.2 a).imp (base a) (base a⁻¹) }
  exact hz W (fun b => base _ (v.1.algebraMap_mem b)) ⟨n,hb⟩

def uniform (t : F) := t ∉ v.1 ∧ ∀ z ∈ v.1, z⁻¹ ∉ v.1 → z*t ∈ v.1

theorem peel {t : F} (ht : uniform v t) {n : ℕ} {x : F}
    (hb : bound v t (n+1) x) (c : K)
    (hc : x / t^(n+1) = algebraMap K F c ∨ (x / t^(n+1) - algebraMap K F c)⁻¹ ∉ v.1) :
    bound v t n (x - algebraMap K F c * t^(n+1)) := by
  have h0 : t ≠ 0 := fun h => ht.1 (h.symm ▸ v.1.zero_mem)
  rw [bound,show (x - algebraMap K F c * t^(n+1)) / t^n =
    (x/t^(n+1) - algebraMap K F c)*t by field_simp;ring]
  rcases hc with he|he
  · simp [he]
  exact ht.2 _ (v.1.sub_mem hb (v.1.algebraMap_mem _)) he

variable {v}

theorem subB {t x y : F} {n : ℕ} (h : bound v t n x) (k : bound v t n y) :
    bound v t n (x-y) := by rw [bound,sub_div]; exact v.1.sub_mem h k

theorem mulB {t x y : F} {m n : ℕ} (h : bound v t m x) (k : bound v t n y) :
    bound v t (m+n) (x*y) := by
  rw [bound,pow_add,← div_mul_div_comm]
  exact v.1.mul_mem h k

theorem scalB {t x : F} {n : ℕ} (c : K) (h : bound v t n x) :
    bound v t n (algebraMap K F c*x) := by
  rw [bound,mul_div_assoc]
  exact v.1.mul_mem (v.1.algebraMap_mem _) h

structure Lead (v : Place K F) (t : F) (n : ℕ) (x : F) : Prop where
  outside : away v x
  growth : bound v t (n+1) x
  lower : bound v t n (x - t^(n+1))

variable {t x y : F} {m n : ℕ}

theorem fromPole (ht : uniform v t) (a : away v x)
    (b : bound v t (m+1) x) (c : x = t^(m+1) ∨ (x/t^(m+1)-1)⁻¹ ∉ v.1) :
    Lead v t m x := by
  have h0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  refine ⟨a,b,?_⟩
  have e := peel v ht b 1 (by
    rw [map_one]; exact c.imp_left fun h => by rw [h, div_self (pow_ne_zero _ h0)])
  simpa only [map_one,one_mul] using e

theorem Lead.times (u : Lead v t m x) (w : Lead v t n y) (ht : uniform v t) :
    Lead v t (m+n+1) (x*y) := by
  have h0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  refine ⟨fun r hr => r.1.mul_mem (u.outside r hr) (w.outside r hr),?_,?_⟩
  · rw [show m+n+1+1=m+1+(n+1) by omega]
    exact mulB u.growth w.growth
  have bt : bound v t (n+1) (t^(n+1)) := by
    rw [bound,div_self (pow_ne_zero _ h0)]
    exact v.1.one_mem
  have a := mulB u.growth w.lower
  have b := mulB u.lower bt
  rw [show m+1+n=m+n+1 by omega] at a
  rw [show m+(n+1)=m+n+1 by omega] at b
  rw [show x*y-t^(m+n+1+1) = x*(y-t^(n+1))+(x-t^(m+1))*t^(n+1) by ring,
    bound,add_div]
  exact v.1.add_mem a b

theorem reduce (φ : v.1 →ₐ[K] K) (ht : uniform v t)
    (u : Lead v t n x) (a : away v y) (b : bound v t (n+1) y) :
    ∃ c : K, away v (y-algebraMap K F c*x) ∧ bound v t n (y-algebraMap K F c*x) := by
  obtain ⟨c,hc⟩ := residue v φ _ b
  refine ⟨c,fun r hr => r.1.sub_mem (a r hr)
    (r.1.mul_mem (r.1.algebraMap_mem _) (u.outside r hr)),?_⟩
  rw [show y-algebraMap K F c*x = (y-algebraMap K F c*t^(n+1)) -
    algebraMap K F c*(x-t^(n+1)) by ring]
  exact subB (peel v ht b c hc) (scalB c u.lower)

def Gap (v : Place K F) (t : F) := ∀ z, away v z → z-t ∉ v.1

theorem simple (ht : uniform v t) {z : F} (h : z-t ∈ v.1) :
    z / t^1 ∈ v.1 ∧ (z = t^1 ∨ (z / t^1 - 1)⁻¹ ∉ v.1) := by
  have ht0 : t ≠ 0 := fun e => ht.1 (e.symm ▸ v.1.zero_mem)
  have hi := (v.2.2 t).resolve_left ht.1
  rw [pow_one]
  constructor
  · rw [show z/t = (z-t)*t⁻¹ + 1 by field_simp;ring]
    exact v.1.add_mem (v.1.mul_mem h hi) v.1.one_mem
  by_cases he : z=t
  · exact .inl he
  right
  intro hin
  have ne := sub_ne_zero.mpr he
  have e : (z-t)*(z/t - 1)⁻¹ = t := by
    rw [show z/t - 1 = (z-t)/t by field_simp]
    field_simp
  exact ht.1 (e ▸ v.1.mul_mem h hin)

theorem first (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (a : away v x) (b : bound v t 1 x) : ∃ c : K, x = algebraMap K F c := by
  obtain ⟨c,hc⟩ := residue v φ _ b
  have e : x - algebraMap K F c*t ∈ v.1 := by simpa [bound] using peel v ht (n:=0) b c hc
  by_cases h : c=0
  · exact constants v φ a (by simpa [h] using e)
  exfalso
  apply g (algebraMap K F c⁻¹ * x) (fun w hw => w.1.mul_mem (w.1.algebraMap_mem _) (a w hw))
  have aux := v.1.mul_mem (v.1.algebraMap_mem c⁻¹) e
  rwa [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul] at aux

noncomputable def form (x y : F) (p q : K[X]) := aeval x p + aeval x q * y

theorem basis (ht : uniform v t) (u : Lead v t 1 x) (w : Lead v t 2 y) (k : ℕ) :
    ∃ p q : K[X], Lead v t (k+1) (form x y p q) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨X,0,by simpa [form]⟩
  | one => exact ⟨0,1,by simpa [form]⟩
  | more k ih _ =>
    obtain ⟨p,q,h⟩ := ih
    refine ⟨p*X,q*X,?_⟩
    rw [show form x y (p*X) (q*X) = form x y p q * x by simp [form];ring]
    exact h.times u ht

theorem expansion (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (u : Lead v t 1 x) (w : Lead v t 2 y)
    (k : ℕ) {z : F} (a : away v z) (b : bound v t (k+1) z) :
    ∃ p q : K[X], z = form x y p q := by
  induction k generalizing z with
  | zero =>
    obtain ⟨c,rfl⟩ := first φ ht g a b
    exact ⟨C c,0,by simp [form]⟩
  | succ k ih =>
    obtain ⟨p,q,h⟩ := basis ht u w k
    obtain ⟨c,ha,hb⟩ := reduce φ ht h a b
    obtain ⟨r,s,hr⟩ := ih ha hb
    exact ⟨r+C c*p,s+C c*q,by simp [form] at hr ⊢; linear_combination hr⟩

theorem relation (φ : v.1 →ₐ[K] K) (ht : uniform v t) (g : Gap v t)
    (u : Lead v t 1 x) (w : Lead v t 2 y) :
    ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y =
      x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e := by
  have x2 := u.times u ht
  have x3 := x2.times u ht
  have y2 := w.times w ht
  have b6 : bound v t 5 (y*y - x*x*x) := by
    simpa only [sub_sub_sub_cancel_right] using subB y2.lower x3.lower
  have a6 : away v (y*y - x*x*x) :=
    fun r hr => r.1.sub_mem (y2.outside r hr) (x3.outside r hr)
  obtain ⟨a,a5,b5⟩ := reduce φ ht (u.times w ht) a6 b6
  obtain ⟨c,a4,b4⟩ := reduce φ ht x2 a5 b5
  obtain ⟨b,a3,b3⟩ := reduce φ ht w a4 b4
  obtain ⟨d,a2,b2⟩ := reduce φ ht u a3 b3
  obtain ⟨e,he⟩ := first φ ht g a2 b2
  refine ⟨-a,-b,c,d,e,?_⟩
  rw [map_neg,map_neg]
  linear_combination he

end PoleFiltration

open PoleFiltration

theorem Conjectures.CenterManuscripts.FieldPoleCubicGenerators : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, ∀ t : F, localParam v t → ¬ (∃ x : F, pole v t 1 x) → ∀ x y : F, pole v t 2 x → pole v t 3 y → Transcendental K x ∧ (∀ z : F, ∃ p q r : Polynomial K, Polynomial.aeval x r ≠ 0 ∧ z * Polynomial.aeval x r = Polynomial.aeval x p + Polynomial.aeval x q * y) ∧ ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y = x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e) := by
  intro P R g loc pole K F _ _ _ _ _ _ _ v hv t ht hgap x y hx hy
  obtain ⟨φ⟩ := (show Nonempty (v.1 →ₐ[K] K) from hv)
  have h : uniform v t := ht
  have G : Gap v t := fun z a b => hgap ⟨z,a,simple h b⟩
  have u : Lead v t 1 x := fromPole h hx.1 hx.2.1 hx.2.2
  have w : Lead v t 2 y := fromPole h hy.1 hy.2.1 hy.2.2
  have tr : Transcendental K x := by
    intro ha
    have b : bound v t 1 x := up v h.1 (n:=0) (by
      simpa [bound] using regularConst v ha) 1
    have h0 : t ≠ 0 := fun e => h.1 (e.symm ▸ v.1.zero_mem)
    have no := subB b u.lower
    rw [bound,sub_sub_cancel,pow_one,show t^(1+1)/t=t by field_simp] at no
    exact h.1 no
  refine ⟨tr,fun z => ?_,relation φ h G u w⟩
  obtain ⟨r,hr,a,n,b⟩ := clear v h.1 tr u.outside 2 u.growth dimension z
  obtain ⟨p,q,e⟩ := expansion φ h G u w n a (up v h.1 b 1)
  exact ⟨p,q,r,hr,(mul_comm _ _).trans e⟩
