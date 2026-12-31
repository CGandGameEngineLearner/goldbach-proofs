import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Correspondence
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageDisplay -/

/-! A compact set of observations and its splitting identities. All bounds can depend on the observation point. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

variable {X : Type} {S : Operators J E}

/-- The observed functions of the positive forms, with a nonnegative
normalization additive under every bisection. -/
structure Display (S : Operators J E) (X : Type) where
  val : State S → X → ℂ
  cost : State S → ℝ
  op : J → (X → ℂ) →L[ℝ] (X → ℂ)
  nonneg (D) : 0 ≤ cost D
  bound (x) : ∃ C : ℝ, ∀ D, ‖val D x‖ ≤ cost D * C
  charge (D) (j) : cost (D.split j true) + cost (D.split j false) = cost D
  joint (D) (j) : val (D.split j true) + val (D.split j false) = val D
  move (D) (j) : val (D.split j true) - val (D.split j false) = op j (val D)

namespace Display
variable (d : Display S X)

def range : Set (X → ℂ) :=
  {f | ∃ (D : State S) (t : ℝ), 0 ≤ t ∧ t * d.cost D ≤ 1 ∧ t • d.val D = f}

def body := closure d.range

lemma member (D : State S) {t : ℝ} (ht : 0 ≤ t) (hc : t * d.cost D ≤ 1) :
    t • d.val D ∈ d.body := subset_closure ⟨D,t,ht,hc,rfl⟩

lemma origin : (0 : X → ℂ) ∈ d.body := by
  simpa using d.member S.initial le_rfl (show 0*d.cost S.initial ≤ 1 by simp)

lemma compact : IsCompact d.body := by
  choose C hC using d.bound
  have h : IsCompact (Set.pi Set.univ fun x => Metric.closedBall (0:ℂ) |C x|) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  rintro f ⟨D,t,ht,h₁,rfl⟩ x _
  rw [Metric.mem_closedBall,dist_zero_right,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (hC x D) ht).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ht (d.nonneg _))).trans
    (mul_le_of_le_one_left (abs_nonneg _) h₁)

lemma share (D : State S) {t a : ℝ} (ht : 0 ≤ t) (h : t * d.cost D ≤ a) :
    ∃ f ∈ d.body, a • f = t • d.val D := by
  have ha := (mul_nonneg ht (d.nonneg D)).trans h
  rcases ha.eq_or_lt with h₀|h₀
  · refine ⟨0,d.origin,?_⟩
    rw [smul_zero]
    have hz := le_antisymm (h.trans_eq h₀.symm) (mul_nonneg ht (d.nonneg D))
    ext1 x
    symm
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht]
    obtain ⟨C,hC⟩ := d.bound x
    exact (mul_le_mul_of_nonneg_left (hC D) ht).trans_eq (by rw [←mul_assoc,hz,zero_mul])
  refine ⟨(t/a) • d.val D,d.member _ (by positivity) ?_,?_⟩
  · rwa [div_mul_eq_mul_div,div_le_iff₀ h₀,one_mul]
  · rw [smul_smul,mul_div_cancel₀ t h₀.ne']

def pair (v : ℝ × (X → ℂ) × (X → ℂ)) :=
  (v.1 • v.2.1 + (1-v.1) • v.2.2,v.1 • v.2.1 - (1-v.1) • v.2.2)

lemma decomposition (i : J) {f} (hf : f ∈ d.body) :
    ∃ (a : ℝ) (g h : X → ℂ), a ∈ Set.Icc (0:ℝ) 1 ∧ g ∈ d.body ∧ h ∈ d.body ∧
      a • g + (1-a) • h = f ∧ a • g - (1-a) • h = d.op i f := by
  have hc : IsCompact (pair '' (Set.Icc (0:ℝ) 1 ×ˢ (d.body ×ˢ d.body))) :=
    (isCompact_Icc.prod (d.compact.prod d.compact)).image (by unfold pair; fun_prop)
  have hi := hc.isClosed.preimage (continuous_id.prodMk (d.op i).continuous)
  have hh : d.range ⊆ (fun f => (f,d.op i f)) ⁻¹' (pair '' (Set.Icc (0:ℝ) 1 ×ˢ (d.body ×ˢ d.body))) := by
    rintro _ ⟨D,t,ht,hu,rfl⟩
    let a := t * d.cost (D.split i true)
    have hk : t * d.cost (D.split i false) ≤ 1-a := by
      rw [←d.charge D i,mul_add] at hu
      exact le_sub_iff_add_le.mpr ((add_comm ..).le.trans hu)
    obtain ⟨g,hg,eg⟩ := d.share (D.split i true) ht (le_refl a)
    obtain ⟨h,hh,eh⟩ := d.share _ ht hk
    have ha : a ≤ 1 := sub_nonneg.mp ((mul_nonneg ht (d.nonneg _)).trans hk)
    refine ⟨(a,g,h),⟨⟨mul_nonneg ht (d.nonneg _),ha⟩,hg,hh⟩,?_⟩
    simp only [pair,eg,eh,←smul_add,←smul_sub,d.joint,d.move,map_smul]
  obtain ⟨⟨a,g,h⟩,⟨ha,hg,hh⟩,e⟩ := (closure_minimal hh hi) hf
  exact ⟨a,g,h,ha,hg,hh,congrArg Prod.fst e,congrArg Prod.snd e⟩

end Display

end MovingPlane.Hecke.Stage
end

/-! ### StageExtreme -/

/-! The maximum of a real linear observable is attained on a simultaneous eigenfunction. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

variable {X : Type} {S : Operators J E}
namespace Display

variable (d : Display S X)

theorem eigen {f : X → ℂ} (hf : f ∈ d.body.extremePoints ℝ) (j : J) :
    ∃ r : ℝ, |r| ≤ 1 ∧ d.op j f = r • f := by
  obtain ⟨a,g,h,ha,hg,hh,hf',he⟩ := d.decomposition j hf.1
  refine ⟨a-(1-a),abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩,?_⟩
  rcases ha.1.eq_or_lt with e|hp
  · subst a
    simpa using he.symm.trans (by simpa using congrArg Neg.neg hf')
  rcases ha.2.eq_or_lt with e|hn
  · subst a
    simp only [sub_self,sub_zero,zero_smul,add_zero,one_smul] at hf' he ⊢
    exact he.symm.trans hf'
  obtain ⟨rfl,rfl⟩ := (mem_extremePoints.mp hf).2 g hg h hh
    ⟨a,1-a,hp,sub_pos.mpr hn,by ring,hf'⟩
  exact he.symm.trans (sub_smul ..).symm

theorem test (l : (X → ℂ) →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ f ∈ d.body, (∀ j, ∃ r : ℝ, |r| ≤ 1 ∧ d.op j f = r • f) → l f ≤ C)
    {f} (hf : f ∈ d.body) : l f ≤ C := by
  have hE : IsExposed ℝ d.body {y ∈ d.body | ∀ z ∈ d.body, l z ≤ l y} :=
    fun _ => ⟨l,rfl⟩
  obtain ⟨z,hz,hz'⟩ := d.compact.exists_isMaxOn ⟨f,hf⟩ l.continuous.continuousOn
  obtain ⟨y,hy⟩ := (hE.isCompact d.compact).extremePoints_nonempty ⟨z,hz,hz'⟩
  exact (hy.1.2 f hf).trans
    (h _ hy.1.1 (d.eigen (hE.isExtreme.extremePoints_subset_extremePoints hy)))

theorem linear_bound (l : (X → ℂ) →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ f ∈ d.body, (∀ j, ∃ r : ℝ, |r| ≤ 1 ∧ d.op j f = r • f) → l f ≤ C)
    (D : State S) : l (d.val D) ≤ d.cost D * C := by
  rcases (d.nonneg D).eq_or_lt with h₀|hp
  · have e : d.val D = 0 := by
      ext1 x
      obtain ⟨c,hc⟩ := d.bound x
      exact norm_eq_zero.mp (le_antisymm ((hc D).trans_eq (by rw [← h₀,zero_mul])) (norm_nonneg _))
    rw [e,map_zero,←h₀,zero_mul]
  have h₁ := d.test l h (d.member D (inv_pos.mpr hp).le (inv_mul_cancel₀ hp.ne').le)
  rwa [map_smul,smul_eq_mul,inv_mul_le_iff₀ hp] at h₁

end Display

end MovingPlane.Hecke.Stage
end

/-! ### StageUnfold -/

/-! A uniform quadratic moment bound from the two-term local recurrence on extreme points. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

variable {X : Type} {S : Operators J E}

def step (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => t * step t (n+1) - step t n

lemma conservation (t : ℝ) (n : ℕ) :
    step t (n+1)^2 - t * step t (n+1) * step t n + step t n ^2 = 1 := by
  induction n with
  | zero => simp [step,sq]
  | succ n ih => rw [step]; linear_combination ih

lemma step_bound {t : ℝ} (ht : |t| ≤ 2) (n : ℕ) : |step t n| ≤ n+1 := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    have h : t*step t (n+1)*step t n ≤ 2 * |step t (n+1)| * |step t n| :=
      (le_abs_self (t*step t (n+1)*step t n)).trans
      (by rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (abs_nonneg _))
    have hs : (|step t (n+1)| - |step t n|)^2 ≤ 1 := by
      rw [sub_sq,sq_abs,sq_abs]
      linarith only [conservation t n,h]
    rw [Nat.cast_succ]
    nlinarith only [hs,ih,sq_nonneg (|step t (n+1)| - |step t n| - 1)]

def recurse (T : (X → ℂ) →L[ℝ] (X → ℂ)) : ℕ → (X → ℂ) →L[ℝ] (X → ℂ)
  | 0 => ContinuousLinearMap.id ℝ _
  | 1 => T
  | n+2 => T.comp (recurse T (n+1)) - recurse T n

lemma recurrence {T : (X → ℂ) →L[ℝ] (X → ℂ)} {f : X → ℂ} {t : ℝ}
    (he : T f = t • f) (n : ℕ) : recurse T n f = step t n • f := by
  induction n using Nat.twoStepInduction with
  | zero => simp [step,recurse]
  | one => exact he
  | more n h₀ h₁ =>
    rw [recurse,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,h₁,h₀,
      map_smul,he,smul_smul,←sub_smul,mul_comm (step t (n+1)),step]

def gap (u v : X) : (X → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj u : (X → ℂ) →L[ℝ] ℂ) -
    (ContinuousLinearMap.proj v : (X → ℂ) →L[ℝ] ℂ))

lemma gap_apply (u v : X) (f : X → ℂ) : gap u v f = (f u - f v).re := rfl

def ripple (T : (X → ℂ) →L[ℝ] (X → ℂ)) (u v : X) (n : ℕ) :=
  (gap u v).comp ((recurse T n).comp (recurse T n))

theorem ripple_eigen {T : (X → ℂ) →L[ℝ] (X → ℂ)} {f : X → ℂ} {t : ℝ}
    (he : T f = t • f) (u v : X) (n : ℕ) :
    ripple T u v n f = step t n ^2 * gap u v f := by
  simp only [ripple,ContinuousLinearMap.comp_apply,recurrence he,map_smul,smul_eq_mul,
    pow_two,mul_assoc]

namespace Display
variable (d : Display S X)

def Spectral (u v : X) (i : J) (c : ℝ) : Prop :=
  ∀ f ∈ d.body, (∀ j, ∃ r : ℝ, |r| ≤ 1 ∧ d.op j f = r • f) →
    f u ≠ f v → ∀ r : ℝ, d.op i f = r • f → |c*r| ≤ 2

theorem value_bound (u v : X) (h : ∀ D, gap u v (d.val D) ≤ d.cost D)
    {f} (hf : f ∈ d.body) : gap u v f ≤ 1 := by
  refine (closure_minimal (t := {g | gap u v g ≤ 1}) ?_
    (isClosed_le (gap u v).continuous continuous_const)) hf
  rintro f ⟨D,t,ht,hc,rfl⟩
  change gap u v (t • d.val D) ≤ _
  rw [map_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (h D) ht).trans hc

theorem sharp {u v : X} (h : ∀ D, gap u v (d.val D) ≤ d.cost D)
    {i : J} {c : ℝ} (hs : d.Spectral u v i c) (n : ℕ) (D : State S) :
    ripple (c • d.op i) u v n (d.val D) ≤ d.cost D * (n+1:ℝ)^2 := by
  refine d.linear_bound _ (C := (n+1:ℝ)^2) ?_ D
  intro f hf he
  obtain ⟨r,_,hr⟩ := he i
  have ht : (c • d.op i) f = (c*r) • f := by rw [ContinuousLinearMap.smul_apply,hr,smul_smul]
  rw [ripple_eigen ht]
  by_cases e : f u = f v
  · simp only [gap_apply,e,sub_self,Complex.zero_re,mul_zero]; positivity
  refine (mul_le_of_le_one_right (sq_nonneg _) (d.value_bound u v h hf)).trans ?_
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (step_bound (hs f hf he e r hr) n) _

end Display

end MovingPlane.Hecke.Stage
end

/-! ### StageWave -/

/-! Return from linear observations to squared norms of Hecke polynomials in the initial form. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

variable {E J : Type} [AddCommGroup E] [Module ℂ E]

variable {X : Type} {S : Operators J E}

/-- Real growth control for all squared Hecke polynomials. -/
def Tested (T : (X → ℂ) →L[ℝ] (X → ℂ)) (u v : X) (C : ℝ) : Set (X → ℂ) :=
  {f | ∀ n : ℕ, ripple T u v n f ≤ C * (n+1:ℝ)^2}

lemma closed_tested (T : (X → ℂ) →L[ℝ] (X → ℂ)) (u v : X) (C : ℝ) :
    IsClosed (Tested T u v C) := by
  unfold Tested
  rw [Set.setOf_forall]
  exact isClosed_iInter fun n => isClosed_le (ripple T u v n).continuous continuous_const

theorem Display.tested (d : Display S X) {u v : X}
    (h : ∀ D, gap u v (d.val D) ≤ d.cost D)
    {i : J} {c : ℝ} (hs : d.Spectral u v i c) {C : ℝ} (hc : d.cost S.initial ≤ C) :
    d.val S.initial ∈ Tested (c • d.op i) u v C :=
  fun n => (d.sharp h hs n _).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

def poly (T : E →ₗ[ℂ] E) : ℕ → E →ₗ[ℂ] E
  | 0 => LinearMap.id
  | 1 => T
  | n+2 => T.comp (poly T (n+1)) - poly T n

lemma poly_step (T : E →ₗ[ℂ] E) (n : ℕ) (x : E) :
    poly T (n+2) x = T (poly T (n+1) x) - poly T n x := rfl

def Symmetric (B : Form E) (T : E →ₗ[ℂ] E) : Prop :=
  ∀ x y, B.val (T x) y = B.val x (T y)

lemma operator_scaled (S : Operators J E) (i : J) (c : ℝ) :
    Symmetric S.base ((c:ℂ) • S.act i) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,S.base.smul,S.base.rsmul,
    S.symm,Complex.conj_ofReal]

lemma poly_comm (T : E →ₗ[ℂ] E) (n : ℕ) (x : E) :
    poly T n (T x) = T (poly T n x) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih' => rw [poly_step,poly_step,ih',ih,map_sub]

lemma Symmetric.poly {B : Form E} {T : E →ₗ[ℂ] E} (h : Symmetric B T) (n : ℕ) :
    Symmetric B (poly T n) := by
  induction n using Nat.twoStepInduction with
  | zero => intro x y; rfl
  | one => exact h
  | more n ih ih' =>
    intro x y
    rw [poly_step,B.sub,h,ih',poly_comm,ih,poly_step,B.rsub]

def record (B : Form E) (k : X → E) (w : E) : X → ℂ := fun g => B.val (k g) w

/-- The operator on the second argument is adjoint to the finite shifts
of the translating parameter on the first argument. -/
def Tracks (B : Form E) (k : X → E) (T : E →ₗ[ℂ] E)
    (A : (X → ℂ) →L[ℝ] (X → ℂ)) : Prop :=
  ∀ w, A (record B k w) = record B k (T w)

variable {B : Form E} {k : X → E} {T : E →ₗ[ℂ] E} {A : (X → ℂ) →L[ℝ] (X → ℂ)}

lemma Tracks.recur (h : Tracks B k T A) (n : ℕ) (w : E) :
    recurse A n (record B k w) = record B k (poly T n w) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => exact h _
  | more n ih ih' =>
    rw [recurse,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ih',ih,h,poly_step]
    exact funext fun g => (B.rsub ..).symm

lemma Tracks.mass (ht : Tracks B k T A) (hs : Symmetric B T)
    (u v : X) (n : ℕ) :
    ripple A u v n (record B k (k u-k v)) = B.mass (poly T n (k u-k v)) := by
  rw [ripple,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ht.recur,
    ht.recur,gap_apply]
  simp only [record,←B.sub,Form.mass]
  rw [hs.poly n (k u-k v) _]

theorem Tracks.growth (ht : Tracks B k T A) (hs : Symmetric B T)
    {u v : X} {C : ℝ} (h : record B k (k u-k v) ∈ Tested A u v C) (n : ℕ) :
    B.mass (poly T n (k u-k v)) ≤ C * (n+1:ℝ)^2 :=
  (ht.mass hs u v n) ▸ h n

end MovingPlane.Hecke.Stage
end

/-! ### StageStar -/

/-! Self-adjointness of the normalized prime operators in the twisted forms. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

variable [NeZero N]

def coefficient (χ : DirichletCharacter ℂ N) (x : Option (ZMod p)) :=
  phaseRoot χ p / (rad p:ℂ) * badge χ x

def hecke (χ : DirichletCharacter ℂ N) (p : ℕ) [Fact p.Prime] : Test →ₗ[ℂ] Test :=
  ∑ x : Option (ZMod p), coefficient χ x • shift (arm x)

lemma hecke_apply (χ : DirichletCharacter ℂ N) (p : ℕ) [Fact p.Prime] (f : Test) :
    hecke χ p f = ∑ x : Option (ZMod p), coefficient χ x • shift (arm x) f := by
  simp only [hecke,LinearMap.sum_apply,LinearMap.smul_apply]

lemma component (χ : DirichletCharacter ℂ N) (p : ℕ) [Fact p.Prime] (f h : Test) :
    (gramForm χ).val (hecke χ p f) h =
      ∑ x : Option (ZMod p), coefficient χ x * (gramForm χ).val (shift (arm x) f) h := by
  rw [hecke_apply,(gramForm χ).sum]
  simp_rw [(gramForm χ).smul]

def elem (χ : DirichletCharacter ℂ N) (f h : Test) (u : Part N p) :=
  (tint χ u / (rad p:ℂ)) * link f h (route u)

lemma elem_finite (χ : DirichletCharacter ℂ N) (f h : Test) :
    Function.HasFiniteSupport (elem (p:=p) χ f h) := by
  let s (x : Option (ZMod p)) := Function.support
    (fun γ : Gamma0 N => link (shift (arm x) f) h (turn γ))
  have hs (x) : (s x).Finite := finite_link .. 
  refine (Set.finite_univ.prod (Set.finite_iUnion hs)).subset ?_
  rintro ⟨x,γ⟩ e
  refine ⟨Set.mem_univ _,Set.mem_iUnion.mpr ⟨x,?_⟩⟩
  change link (shift (arm x) f) h (turn γ) ≠ 0
  rw [link_shift]
  exact (mul_ne_zero_iff.mp e).2

lemma hecke_elem (χ : DirichletCharacter ℂ N) (p : ℕ) [Fact p.Prime] (f h : Test) :
    (gramForm χ).val (hecke χ p f) h = ∑ᶠ u : Part N p, elem χ f h u := by
  rw [component,finsum_curry _ (elem_finite ..),finsum_eq_sum_of_fintype]
  refine sum_congr rfl fun x _ => ?_
  change coefficient χ x * shade (ink χ) (shift (arm x) f) h = _
  rw [shade,mul_finsum]
  refine finsum_congr fun γ => ?_
  simp only [elem,link_shift,coefficient,tint,sheet_weight,route]
  ring

lemma symmetric_prime (χ : DirichletCharacter ℂ N) (hp : ¬p ∣ N) :
    Symmetric (gramForm χ) (hecke χ p) := by
  intro f h
  rw [← (gramForm χ).star (hecke χ p h) f,hecke_elem,hecke_elem]
  symm
  refine ((starRingEnd ℂ).toAddMonoidHom.map_finsum (elem_finite χ h f)).trans ?_
  rw [←finsum_comp_equiv (dual hp)]
  refine finsum_congr fun u => ?_
  change conj (elem χ h f (dual hp u)) = elem χ f h u
  simp [elem,link_star,route_dual,tint_dual]

end MovingPlane.Hecke.Stage
end

/-! ### StageStretch -/

/-! The two types of upper triangular branches and their products. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

def stretch (r : ℝ) (hr : 0 < r) : Motion :=
  ⟨1/r,0,0,r,by simp [hr.ne']⟩

lemma stretch_product {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    stretch r hr * stretch s hs = stretch (r*s) (mul_pos hr hs) := by
  apply Motion.ext <;> simp [stretch,mul_a,mul_b,mul_c,mul_d,mul_comm]

lemma stretch_comm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    stretch r hr * stretch s hs = stretch s hs * stretch r hr := by
  rw [stretch_product,stretch_product]; simp only [mul_comm]

lemma stretch_one : stretch 1 one_pos = 1 := by
  apply Motion.ext <;> simp [stretch,one_a,one_b,one_c,one_d]

lemma stretch_up {r : ℝ} (hr : 0 < r) (x : ℝ) :
    up x * stretch r hr = stretch r hr * up (x*r^2) := by
  apply Motion.ext <;> simp [up,stretch,mul_a,mul_b,mul_c,mul_d]
  field_simp

lemma up_mul (x y : ℝ) : up x * up y = up (x+y) := by
  apply Motion.ext <;> simp [up,mul_a,mul_b,mul_c,mul_d,add_comm]

lemma up_zero : up 0 = 1 := by
  apply Motion.ext <;> simp [up,one_a,one_b,one_c,one_d]

lemma up_inv (x : ℝ) : (up x)⁻¹ = up (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [up_mul,add_neg_cancel,up_zero]

lemma up_congruent [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℤ) (f h : Test) :
    (gramForm χ).val (shift (up n) f) h = (gramForm χ).val f h := by
  let γ : SL(2,ℤ) := ⟨!![1,n;0,1],by simp⟩
  let δ : Gamma0 N := ⟨γ,Gamma0_mem.mpr (by change ((0:ℤ):ZMod N) = 0; simp)⟩
  have he : turn δ = up n := by apply Motion.ext <;> simp [turn,δ,γ,deck,unpack,up]
  have hv : hue χ δ = 1 := by rw [hue_eq]; simp [δ,γ]
  change tone χ _ h = _
  rw [← he,tone_shift,hv,one_mul]; rfl

lemma arm_none (p : ℕ) [Fact p.Prime] :
    arm (none : Option (ZMod p)) = (stretch (rad p) (rad_pos p))⁻¹ := by
  have hr := rad_pos p
  apply Motion.ext <;> simp [arm,coset,inv_a,inv_b,inv_c,inv_d,stretch]
  exact (div_eq_iff hr.ne').mpr (by rw [←sq,rad_sq])

lemma arm_some (b : ZMod p) : arm (some b) = stretch (rad p) (rad_pos p) * up b.val := by
  have hr := rad_pos p
  apply Motion.ext <;> simp [arm,coset,up,stretch,mul_a,mul_b,mul_c,mul_d]
  · ring
  exact (div_eq_iff hr.ne').mpr (by rw [←sq,rad_sq])

variable {q : ℕ} [Fact q.Prime]
lemma high_pair (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    arm (none : Option (ZMod p)) * arm (none : Option (ZMod q)) =
    arm (none : Option (ZMod q)) * arm (none : Option (ZMod p)) := by
  rw [arm_none,arm_none,←mul_inv_rev,←mul_inv_rev,stretch_comm]

lemma low_pair (b : ZMod p) (c : ZMod q) :
    arm (some b) * arm (some c) =
      stretch (rad p * rad q) (mul_pos (rad_pos _) (rad_pos _)) * up (↑(c.val+q*b.val) : ℝ) := by
  rw [arm_some,arm_some,mul_assoc,←mul_assoc (up _),stretch_up,rad_sq,←mul_assoc,←mul_assoc,
    stretch_product,mul_assoc,up_mul]
  push_cast
  rw [add_comm,mul_comm (b.val:ℝ)]

lemma cross_pair (b d : ZMod p) (q : ℕ) [Fact q.Prime] (z : ℤ) (h : (b.val:ℤ)-q*d.val = p*z) :
    arm (some b) * arm (none : Option (ZMod q)) =
    up z * (arm (none : Option (ZMod q)) * arm (some d)) := by
  have he : (b.val:ℝ)-q*d.val = p*z := by exact_mod_cast h
  rw [arm_some,arm_some,arm_none]
  have hp := rad_pos p
  have hq := rad_pos q
  apply Motion.ext <;> simp [stretch,up,mul_a,mul_b,mul_c,mul_d,inv_a,inv_b,inv_c,inv_d,mul_comm]
  all_goals field_simp
  all_goals rw [←rad_sq q,←rad_sq p] at he; simp at he; nlinarith only [he]

lemma sum_low (p q : ℕ) [NeZero p] [NeZero q] (f : ℕ → ℂ) :
    (∑ b : ZMod p, ∑ c : ZMod q, f (c.val + q*b.val)) = ∑ i ∈ range (p*q), f i := by
  rw [←Fintype.sum_prod_type']
  refine sum_bij (fun u _ => u.2.val+q*u.1.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    rw [mem_range,mul_comm p q]
    have e := Nat.mul_le_mul_left q u.1.val_lt
    rw [Nat.mul_succ] at e
    have h := u.2.val_lt
    omega
  · rintro ⟨b,c⟩ _ ⟨d,e⟩ _ h
    dsimp only at h
    have eq := congrArg (fun n => n % q) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.val_lt,
      Nat.mod_eq_of_lt e.val_lt] at eq
    obtain rfl := ZMod.val_injective q eq
    have hb := Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_left_cancel h)
    exact Prod.ext (ZMod.val_injective _ hb) rfl
  intro i hi
  have h : i/q < p := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (mem_range.mp hi)
  exact ⟨(↑(i/q),↑(i % q)),mem_univ _,by
    simp only [ZMod.val_natCast_of_lt h,ZMod.val_natCast_of_lt (Nat.mod_lt i (NeZero.pos q)),
      Nat.mod_add_div]⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageSwitch -/

/-! Commutation modulo the nullspace by integer translations and Euclidean division. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

variable {q : ℕ} [Fact q.Prime] [NeZero N]
variable (χ : DirichletCharacter ℂ N) (f h : Test)

def twoStep (x : Option (ZMod p)) (y : Option (ZMod q)) :=
  coefficient χ x * coefficient χ y * (gramForm χ).val (shift (arm x * arm y) f) h

lemma twoStep_sum (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (gramForm χ).val (hecke χ p (hecke χ q f)) h =
    ∑ x : Option (ZMod p), ∑ y : Option (ZMod q), twoStep χ f h x y := by
  rw [component,hecke_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum,(gramForm χ).sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul,(gramForm χ).smul,twoStep,shift_mul,mul_assoc]

def quiet (p : ℕ) := phaseRoot χ p / (rad p:ℂ)
lemma coeff_some (b : ZMod p) : coefficient χ (some b) = quiet χ p := by
  simp [coefficient,badge_val,quiet]

lemma twoStep_low (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (∑ b : ZMod p, ∑ c : ZMod q, twoStep χ f h (some b) (some c)) =
    ∑ i ∈ range (p*q), quiet χ p * quiet χ q *
      (gramForm χ).val (shift (stretch (rad p * rad q) (mul_pos (rad_pos _) (rad_pos _)) *
        up (i : ℝ)) f) h := by
  rw [← sum_low]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [twoStep,coeff_some,coeff_some,low_pair]

lemma twoStep_cross (hpq : p ≠ q) :
    (∑ b : ZMod p, twoStep χ f h (some b) (none : Option (ZMod q))) =
    ∑ d : ZMod p, twoStep χ f h (none : Option (ZMod q)) (some d) := by
  have hc : q.Coprime p :=
    (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hpq.symm
  let e := Units.mulLeft (ZMod.unitOfCoprime q hc)
  rw [←Equiv.sum_comp e]
  refine sum_congr rfl fun d _ => ?_
  have hd : ((e d).val:ℤ) - q * d.val ≡ 0 [ZMOD p] := by
    rw [Int.modEq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [e]
  obtain ⟨z,hz⟩ := Int.modEq_zero_iff_dvd.mp hd
  rw [twoStep,twoStep,coeff_some,coeff_some,cross_pair _ _ q _ hz,
    shift_mul (up _),up_congruent,mul_comm (quiet χ p)]

theorem commuting (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (gramForm χ).val (hecke χ p (hecke χ q f)) h =
    (gramForm χ).val (hecke χ q (hecke χ p f)) h := by
  by_cases he : p=q
  · subst q; rfl
  rw [twoStep_sum,twoStep_sum]
  simp only [Fintype.sum_option,sum_add_distrib]
  have he' : twoStep χ f h (none : Option (ZMod p)) (none : Option (ZMod q)) =
      twoStep χ f h (none : Option (ZMod q)) (none : Option (ZMod p)) := by
    rw [twoStep,twoStep,high_pair,mul_comm (coefficient _ _)]
  rw [he',twoStep_cross χ f h he,twoStep_cross χ f h (Ne.symm he),
    twoStep_low,twoStep_low,mul_comm p q,mul_comm (quiet χ p)]
  have hx := stretch_comm (rad_pos p) (rad_pos q)
  rw [stretch_product,stretch_product] at hx
  rw [hx]
  abel

end MovingPlane.Hecke.Stage
end

/-! ### StageFamily -/

/-! Powers in the rescaled family are bounded on every test separately. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable {p : ℕ} [Fact p.Prime]

variable [NeZero N]
variable (χ : DirichletCharacter ℂ N)

def localSum (p : ℕ) [Fact p.Prime] :=
  ∑ x : Option (ZMod p), ‖coefficient χ x‖ * size (arm x) ^ 4

def scale (p : ℕ) [Fact p.Prime] := 1 + localSum χ p

lemma scale_pos (p : ℕ) [Fact p.Prime] : 0 < scale χ p := by
  unfold scale localSum; positivity

def op (p : ℕ) [Fact p.Prime] := (↑(scale χ p)⁻¹ : ℂ) • hecke χ p

lemma op_symm (hp : ¬p ∣ N) : Symmetric (gramForm χ) (op χ p) := by
  intro f h
  rw [op,LinearMap.smul_apply,LinearMap.smul_apply,(gramForm χ).smul,(gramForm χ).rsmul,
    Complex.conj_ofReal,symmetric_prime χ hp]

lemma op_commute (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (f h : Test) :
    (gramForm χ).val (op χ p (op χ q f)) h = (gramForm χ).val (op χ q (op χ p f)) h := by
  simp only [op,LinearMap.smul_apply,map_smul,(gramForm χ).smul]
  rw [commuting,mul_left_comm]

lemma op_power_val (f h : Test) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (gramForm χ).val ((op χ p ^ (n+1)) f) h =
      (↑(scale χ p)⁻¹ : ℂ) * ∑ x : Option (ZMod p), coefficient χ x *
        (gramForm χ).val ((op χ p ^ n) (shift (arm x) f)) h := by
  rw [pow_succ,Module.End.mul_eq_comp,LinearMap.comp_apply]
  rw [show op χ p f = _ from LinearMap.smul_apply _ _ _,map_smul,(gramForm χ).smul,
    hecke_apply,map_sum,(gramForm χ).sum]
  simp_rw [map_smul,(gramForm χ).smul]

lemma power_limit (p : ℕ) [Fact p.Prime] (f : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (g : Motion),
      ‖(gramForm χ).val ((op χ p ^ n) (shift g f)) f‖ ≤ C * size g ^ 4 := by
  obtain ⟨C,hC,H⟩ := orbit_bound χ f
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
    intro g
    have hp := scale_pos χ p
    rw [op_power_val,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp]
    refine (norm_sum_le ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (show localSum χ p ≤ scale χ p from
        le_add_of_nonneg_left one_pos.le) (by positivity)))
    rw [localSum,sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul,←shift_mul]
    refine (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)).trans ?_
    rw [show ‖coefficient χ x‖ * size (arm x) ^ 4 * (C * size g ^ 4) =
        ‖coefficient χ x‖ * (C * (size (arm x) * size g)^4) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (size_nonneg _) (size_submul ..) _) hC) (norm_nonneg _)

lemma op_symm_pow (hp : ¬p ∣ N) (n : ℕ) : Symmetric (gramForm χ) (op χ p ^ n) := by
  induction n with
  | zero => intro f h; rfl
  | succ n ih =>
    intro f h
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,op_symm χ hp,ih]
    rw [←LinearMap.comp_apply,←Module.End.mul_eq_comp,←pow_succ,pow_succ',Module.End.mul_eq_comp]

lemma op_bounded (hp : ¬p ∣ N) (f : Test) :
    ∃ C : ℝ, ∀ n : ℕ, (gramForm χ).mass ((op χ p ^ n) f) ≤ C := by
  obtain ⟨C,_,hC⟩ := power_limit χ p f
  refine ⟨C * size 1 ^ 4,fun n => ?_⟩
  have h := hC (n+n) 1
  rw [shift_one,pow_add,Module.End.mul_eq_comp,LinearMap.comp_apply,op_symm_pow χ hp] at h
  exact (Complex.re_le_norm _).trans h

abbrev Good (N : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ N}
instance instPrime (i : Good N) : Fact i.val.Prime := ⟨i.property.1⟩

def system : Operators (Good N) Test where
  base := gramForm χ
  act i := op χ i.val
  symm i := op_symm χ i.property.2
  commute i j := op_commute χ i.val j.val
  bounded i := op_bounded χ i.property.2

lemma undo (i : Good N) :
    (scale χ i.val:ℂ) • (system χ).act i = hecke χ i.val := by
  change _ • op χ i.val = _
  rw [op,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (scale_pos χ i.val).ne',
    Complex.ofReal_one,one_smul]

end MovingPlane.Hecke.Stage
end
