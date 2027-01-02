import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Forms
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Lattices
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.SolePole

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/Reduction.lean 9c7493596c421346023ed978ba67498d7feae59cd655c4182647775bb0ef48a7
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section GRArc

/-!
A positive-weight elimination argument in arbitrary characteristic.

For an arc with vanishing coefficients in degrees one to r−1,
assume its r-th coefficient comes from the first-order action of root
groups, modulo the coordinates nonzero at the constant term. The root
parameters are rational. A product of those root moves kills the leading
term without changing earlier coefficients. No division by r is used.
-/
noncomputable section
open scoped Classical

namespace GRSingle.Root

variable {K I A : Type} [Field K] [Fintype I] [Fintype A]

structure Steps (K I A : Type) [Field K] where
  degree : ℕ
  C : A → ℕ → I → I → K

namespace Steps

variable (R : Steps K I A)

def piece (a : A) (m : ℕ) (x : I → K) (j : I) := ∑ i, R.C a m j i * x i

def step (a : A) (s : K) (x : I → K) (j : I) :=
  x j + ∑ m ∈ Finset.range (R.degree + 1), s ^ (m + 1) * R.piece a m x j

def Compatible (w : I → ℤ) (d : A → ℤ) : Prop :=
  ∀ a m j i, R.C a m j i ≠ 0 → w j = w i + ((m : ℤ) + 1) * d a

def Stable (X : Set (I → K)) : Prop :=
  ∀ x ∈ X, ∀ a s, R.step a s x ∈ X

def Lift (X : Set (I → K)) : Prop :=
  ∀ p : I → Polynomial K, (∀ t : K, t ≠ 0 → (fun i => (p i).eval t) ∈ X) →
    ∀ r : ℕ, 0 < r → (∀ i m, 0 < m → m < r → (p i).coeff m = 0) →
      ∃ c : A → K, ∀ j, (p j).coeff 0 = 0 →
        (p j).coeff r = ∑ a, c a * R.piece a 0 (fun i => (p i).coeff 0) j

def constant (w : I → ℤ) (x : I → K) (j : I) : K := if w j = 0 then x j else 0

def gap (w : I → ℤ) (x : I → K) (r : ℤ) : Prop :=
  ∀ j, w j < r → w j ≠ 0 → x j = 0

def dilate (w : I → ℤ) (t : K) (x : I → K) (j : I) : K := x j * t ^ (w j).toNat

variable {X Y : Set (I → K)} {w : I → ℤ} {d : A → ℤ} {x y : I → K} {r : ℤ}

omit [Fintype A] in
theorem piece_zero (h : R.Compatible w d) (hx : gap w x r) (a : A) (m : ℕ) (j : I)
    (hj : w j < ((m : ℤ) + 1) * d a) (hr : 0 < r) : R.piece a m x j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hc : R.C a m j i = 0
  · rw [hc,zero_mul]
  have hw := h a m j i hc
  rw [hx i (by omega) (by omega),mul_zero]

omit [Fintype A] in
theorem piece_const (h : R.Compatible w d) (a : A) (j : I) (hj : w j = d a) :
    R.piece a 0 x j = R.piece a 0 (constant w x) j := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : R.C a 0 j i = 0
  · rw [hc,zero_mul,zero_mul]
  have hw := h a 0 j i hc
  simp only [Nat.cast_zero,zero_add,one_mul] at hw
  rw [constant,ite_eq_left (show w i = 0 from by omega)]

omit [Fintype A] in
theorem piece_wrong (h : R.Compatible w d) (a : A) (j : I) (hj : w j ≠ d a) :
    R.piece a 0 (constant w x) j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hc : R.C a 0 j i = 0
  · rw [hc,zero_mul]
  have hw := h a 0 j i hc
  simp only [Nat.cast_zero,zero_add,one_mul] at hw
  rw [constant,ite_eq_right (show w i ≠ 0 from by omega),mul_zero]

omit [Fintype A] in
theorem step_le (h : R.Compatible w d) (hx : gap w x r) (hr : 0 < r)
    (a : A) (ha : d a = r) (s : K) (j : I) (hj : w j ≤ r) :
    R.step a s x j = x j + s * R.piece a 0 (constant w x) j := by
  unfold step
  rw [Finset.sum_eq_single 0]
  · rw [zero_add,pow_one]
    rcases hj.eq_or_lt with he|hl
    · rw [R.piece_const h a j (he.trans ha.symm)]
    have hz : w j < ((0 : ℕ) + 1 : ℤ) * d a := by simpa only [Nat.cast_zero,zero_add,one_mul,ha] using hl
    rw [R.piece_zero h hx a 0 j hz hr,R.piece_wrong h a j (by omega)]
  · intro m _ hm
    have hp : 0 < (m : ℤ) * r := mul_pos (by omega) hr
    have hz : w j < ((m : ℤ) + 1) * d a := by rw [ha,add_mul,one_mul]; omega
    rw [R.piece_zero h hx a m j hz hr,mul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

omit [Fintype A] in
theorem step_lt (h : R.Compatible w d) (hx : gap w x r) (hr : 0 < r)
    (a : A) (ha : d a = r) (s : K) (j : I) (hj : w j < r) :
    R.step a s x j = x j := by
  rw [R.step_le h hx hr a ha s j hj.le,R.piece_wrong h a j (by omega),mul_zero,add_zero]

omit [Fintype A] in
theorem sweep (h : R.Compatible w d) (hs : R.Stable Y) (hy : x ∈ Y)
    (hx : gap w x r) (hr : 0 < r) (c : A → K) (S : Finset A) :
    ∃ y ∈ Y, (∀ j, w j < r → y j = x j) ∧ ∀ j, w j = r →
      y j = x j - ∑ a ∈ S, c a * R.piece a 0 (constant w x) j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,hy,fun _ _ => rfl,fun _ _ => by rw [Finset.sum_empty,sub_zero]⟩
  | @insert a S ha ih =>
    obtain ⟨z,hz,hz₁,hz₂⟩ := ih
    by_cases hd : d a = r
    · have hg : gap w z r := fun j hj hn => (hz₁ j hj).trans (hx j hj hn)
      have he : constant w z = constant w x := by
        funext j
        unfold constant
        split
        · exact hz₁ j (by omega)
        rfl
      refine ⟨_,hs z hz a (-c a),fun j hj => (R.step_lt h hg hr a hd _ j hj).trans
        (hz₁ j hj),fun j hj => ?_⟩
      rw [R.step_le h hg hr a hd _ j hj.le,hz₂ j hj,he,Finset.sum_insert ha]
      ring
    refine ⟨z,hz,hz₁,fun j hj => ?_⟩
    rw [hz₂ j hj,Finset.sum_insert ha,R.piece_wrong h a j (by omega),mul_zero,zero_add]

def arc (w : I → ℤ) (x : I → K) (i : I) : Polynomial K :=
  Polynomial.monomial (w i).toNat (x i)

theorem leading (ht : R.Lift X) (hy : ∀ t : K, t ≠ 0 → dilate w t x ∈ X)
    (hx : gap w x r) (hr : 0 < r) :
    ∃ c : A → K, ∀ j, w j = r → x j = ∑ a, c a * R.piece a 0 (constant w x) j := by
  have hp (t : K) : (fun i => (arc w x i).eval t) = dilate w t x := by
    funext i
    rw [arc,Polynomial.eval_monomial]
    rfl
  have hcoeff (i m) : (arc w x i).coeff m = if (w i).toNat = m then x i else 0 :=
    by rw [arc,Polynomial.coeff_monomial,Finsupp.single_apply]
  have hzero : (fun i => (arc w x i).coeff 0) = constant w x := by
    funext i
    rw [hcoeff,constant]
    by_cases hi : w i = 0
    · simp [hi]
    by_cases h' : (w i).toNat = 0
    · simp only [hx i (by omega) hi,ite_self]
    rw [ite_eq_right h',ite_eq_right hi]
  have hlo (i m) (hm : 0 < m) (hm' : m < r.toNat) : (arc w x i).coeff m = 0 := by
    rw [hcoeff]
    split
    · exact hx i (by omega) (by omega)
    rfl
  obtain ⟨c,hc⟩ := ht (arc w x) (fun t h => by rw [hp]; exact hy t h)
    r.toNat (by omega) hlo
  refine ⟨c,fun j hj => ?_⟩
  have hz : (arc w x j).coeff 0 = 0 := by rw [hcoeff,ite_eq_right (by omega)]
  have hd := hc j hz
  rw [hcoeff,ite_eq_left (congrArg Int.toNat hj),hzero] at hd
  exact hd

theorem remove (h : R.Compatible w d) (ht : R.Lift X) (hs : R.Stable Y)
    (hy : x ∈ Y) (hd : ∀ t : K, t ≠ 0 → dilate w t x ∈ X)
    (hx : gap w x r) (hr : 0 < r) :
    ∃ y ∈ Y, constant w y = constant w x ∧ gap w y (r+1) := by
  obtain ⟨c,hc⟩ := R.leading ht hd hx hr
  obtain ⟨y,hy',hlo,he⟩ := R.sweep h hs hy hx hr c Finset.univ
  refine ⟨y,hy',?_,fun j hj hn => ?_⟩
  · funext j
    unfold constant
    split
    · exact hlo j (by omega)
    rfl
  by_cases heq : w j = r
  · rw [he j heq,← hc j heq,sub_self]
  exact (hlo j (by omega)).trans (hx j (by omega) hn)

theorem projection (h : R.Compatible w d) (ht : R.Lift X) (hs : R.Stable Y)
    (hd : ∀ y ∈ Y, (∀ i, y i ≠ 0 → 0 ≤ w i) → ∀ t : K, t ≠ 0 → dilate w t y ∈ X)
    (hy : x ∈ Y)
    (hx : ∀ i, x i ≠ 0 → 0 ≤ w i) :
    constant w x ∈ Y := by
  have increase (m : ℕ) : ∃ y ∈ Y, constant w y = constant w x ∧ gap w y ((m : ℤ)+1) := by
    induction m with
    | zero =>
      refine ⟨x,hy,rfl,fun i hi hn => ?_⟩
      by_contra hh
      have := hx i hh
      omega
    | succ m ih =>
      obtain ⟨z,hz,he,hz'⟩ := ih
      have hpos (i) (hi : z i ≠ 0) : 0 ≤ w i := by
        by_contra! hn
        exact hi (hz' i (by omega) hn.ne)
      obtain ⟨y,hy',he',hg⟩ := R.remove h ht hs hz (hd z hz hpos) hz' (by omega)
      exact ⟨y,hy',he'.trans he,by rw [Nat.cast_succ]; exact hg⟩
  obtain ⟨m,hm⟩ := (Set.finite_range w).bddAbove
  obtain ⟨y,hy',he,hg⟩ := increase m.toNat
  have eq : constant w y = y := by
    funext i
    have hi : w i ≤ m := hm (Set.mem_range_self i)
    rw [constant]
    split
    · rfl
    exact (hg i (by omega) (by assumption)).symm
  rw [← he,eq]
  exact hy'

end Steps
end GRSingle.Root
end

/-! The arc hypothesis follows from an elementary tangent-space criterion. -/
noncomputable section
open scoped Classical
open Polynomial

namespace GRSingle.Root

variable {K I A : Type} [Field K] [Fintype I] [Fintype A]

def restrict (P : MvPolynomial I K) (p : I → Polynomial K) : Polynomial K :=
  MvPolynomial.eval₂ C p P

def line (z v : I → K) (i : I) : Polynomial K := C (z i) + C (v i) * X

def Tangent (S : Set (I → K)) (z v : I → K) : Prop :=
  ∀ P : MvPolynomial I K, (∀ x ∈ S, MvPolynomial.eval x P = 0) →
    MvPolynomial.eval z P = 0 ∧ (restrict P (line z v)).coeff 1 = 0

def Steps.Smooth (R : Steps K I A) (S : Set (I → K)) : Prop :=
  ∀ z v, Tangent S z v → ∃ c : A → K,
    ∀ j, z j = 0 → v j = ∑ a, c a * R.piece a 0 z j

omit [Fintype I] in
theorem restrict_eval (P : MvPolynomial I K) (p : I → Polynomial K) (s : K) :
    (restrict P p).eval s = MvPolynomial.eval (fun i => (p i).eval s) P := by
  unfold restrict
  induction P using MvPolynomial.induction_on with
  | C => rw [MvPolynomial.eval₂_C,eval_C,MvPolynomial.eval_C]
  | add p q hp hq => rw [MvPolynomial.eval₂_add,eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,eval_mul,hp,
      map_mul,MvPolynomial.eval_X]

omit [Fintype I] in
theorem c_zero (P : MvPolynomial I K) (p : I → Polynomial K) :
    (restrict P p).coeff 0 = MvPolynomial.eval (fun i => (p i).coeff 0) P := by
  simp only [coeff_zero_eq_eval_zero,restrict_eval]

theorem sparse (p q : Polynomial K) {r : ℕ} (hr : 0 < r)
    (hq : ∀ m, 0 < m → m < r → q.coeff m = 0) :
    (p*q).coeff r = p.coeff 0 * q.coeff r + p.coeff r * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Nat.sub_self,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr),Nat.sub_zero]
  intro m hm hn
  rw [hq (r-m) (Nat.sub_pos_of_lt (Finset.mem_range.mp hm)) (by omega),mul_zero]

omit [Fintype I] in
theorem c_lead (P : MvPolynomial I K) (p : I → Polynomial K) {r : ℕ} (hr : 0 < r)
    (hp : ∀ i m, 0 < m → m < r → (p i).coeff m = 0) :
    (restrict P p).coeff r =
      (restrict P (line (fun i => (p i).coeff 0) (fun i => (p i).coeff r))).coeff 1 := by
  let q := line (fun i => (p i).coeff 0) (fun i => (p i).coeff r)
  have h₀ : (fun i => (q i).coeff 0) = (fun i => (p i).coeff 0) := by
    funext i
    simp [q,line]
  have h₁ (i) : (q i).coeff 1 = (p i).coeff r := by simp [q,line]
  change (restrict P p).coeff r = (restrict P q).coeff 1
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [restrict,coeff_C,hr.ne']
  | add P Q hP hQ =>
    have he (u) : restrict (P+Q) u = restrict P u + restrict Q u := MvPolynomial.eval₂_add ..
    rw [he,he,coeff_add,coeff_add,hP,hQ]
  | mul_X P i hP =>
    have he (u) : restrict (P*MvPolynomial.X i) u = restrict P u * u i := by
      rw [restrict,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
      rfl
    rw [he,he,sparse _ _ hr (hp i),sparse _ _ one_pos (by intros; omega),hP,
      h₁,c_zero P q,c_zero P p,h₀]
    rw [show (q i).coeff 0 = (p i).coeff 0 from congrFun h₀ i]

theorem Steps.lift_of_smooth [Infinite K] (R : Steps K I A) {S : Set (I → K)}
    (hs : R.Smooth S) : R.Lift S := by
  intro p hp r hr hlo
  apply hs (fun i => (p i).coeff 0) (fun i => (p i).coeff r)
  intro P hP
  have hz : restrict P p = 0 := by
    by_contra h
    have hf := (Polynomial.finite_setOfPred_isRoot h).insert 0
    apply Set.infinite_univ (α := K) (hf.subset ?_)
    intro t _
    by_cases ht : t = 0
    · rw [ht]; exact Set.mem_insert _ _
    apply Set.mem_insert_of_mem
    change (restrict P p).eval t = 0
    rw [restrict_eval]
    exact hP _ (hp t ht)
  rw [← c_zero P p,← c_lead P p hr hlo,hz,coeff_zero,coeff_zero]
  exact ⟨rfl,rfl⟩

end GRSingle.Root
end

end GRArc

section InnerTransport

/-! Globalizing an inner conjugation from local matrices. -/
noncomputable section
open Filter Field Set
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped RestrictedProduct

namespace InnerTransport

section Gluing
variable {I : Type} {G H : I → Type}
  [∀ i, Group (G i)] [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
  {P : ∀ i, Subgroup (G i)} {Q : ∀ i, Subgroup (H i)}

def glue (φ : ∀ i, G i ≃ₜ* H i)
    (hf : ∀ᶠ i in cofinite, MapsTo (φ i) (P i : Set (G i)) (Q i : Set (H i)))
    (hg : ∀ᶠ i in cofinite, MapsTo (φ i).symm (Q i : Set (H i)) (P i : Set (G i))) :
    AdelicGroup P ≃ₜ* AdelicGroup Q where
  toFun := RestrictedProduct.map (fun i => φ i) hf
  invFun := RestrictedProduct.map (fun i => (φ i).symm) hg
  left_inv x := by
    apply RestrictedProduct.ext
    intro i
    exact (φ i).symm_apply_apply (x i)
  right_inv x := by
    apply RestrictedProduct.ext
    intro i
    exact (φ i).apply_symm_apply (x i)
  map_mul' x y := by
    apply RestrictedProduct.ext
    intro i
    exact map_mul (φ i) (x i) (y i)
  continuous_toFun :=
    RestrictedProduct.mapAlong_continuous G H id tendsto_id (fun i => φ i) hf
      (fun i => (φ i).continuous)
  continuous_invFun :=
    RestrictedProduct.mapAlong_continuous H G id tendsto_id (fun i => (φ i).symm) hg
      (fun i => (φ i).symm.continuous)

end Gluing

section Conjugation

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {M N : Subgroup A}

def conjugate (b : A) (h : ∀ x, x ∈ M ↔ b*x*b⁻¹ ∈ N) : M ≃ₜ* N where
  toFun x := ⟨b*x.val*b⁻¹,(h _).mp x.property⟩
  invFun y := ⟨b⁻¹*y.val*b,(h _).mpr (by
    rw [show b*(b⁻¹*y.val*b)*b⁻¹ = y.val by group]
    exact y.property)⟩
  left_inv x := by
    apply Subtype.ext
    change b⁻¹*(b*x.val*b⁻¹)*b = _
    group
  right_inv x := by
    apply Subtype.ext
    change b*(b⁻¹*x.val*b)*b⁻¹ = _
    group
  map_mul' x y := by
    apply Subtype.ext
    change b*(x.val*y.val)*b⁻¹ = (b*x.val*b⁻¹)*(b*y.val*b⁻¹)
    group
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

end Conjugation

variable {F K : Type} [Field F] [Field K] {n : ℕ} {M H : GroupModel F n}

def glueMatrices (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v))
    (h : ∀ v x, x ∈ M.localPoints v ↔ b v * x * (b v)⁻¹ ∈ H.localPoints v)
    (hi : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) :
    M.adelic ≃ₜ* H.adelic :=
  glue (P := M.level) (Q := H.level) (fun v => conjugate (b v) (h v))
    (hi.mono fun v hv x hx => by
      let S := integralGL (LocalIntegers v) n
      exact S.mul_mem (S.mul_mem hv (show x.val ∈ S from hx)) (S.inv_mem hv))
    (hi.mono fun v hv y hy => by
      let S := integralGL (LocalIntegers v) n
      exact S.mul_mem (S.mul_mem (S.inv_mem hv) (show y.val ∈ S from hy)) hv)

section ChangeField

open MvPolynomial

variable {E : Type} [Field E]

def slot (a : MatGroup n E) (s : MatrixSlot n) : Reg n E :=
  ∑ j, (∑ i, C (a.val s.2.1 i) * X (s.1,i,j)) * C ((a⁻¹).val j s.2.2)

theorem eval_slot (i : E →+* K) (a : MatGroup n E) (x : MatGroup n K) (s : MatrixSlot n) :
    eval₂Hom i (entriesInv x) (slot a s) =
      entriesInv (Matrix.GeneralLinearGroup.map i a * x * (Matrix.GeneralLinearGroup.map i a)⁻¹) s := by
  let b := Matrix.GeneralLinearGroup.map i a
  have he (w : MatGroup n K) (j k : Fin n) :
      (∑ t, (∑ r, i (a.val j r) * w.val r t) * i ((a⁻¹).val t k)) =
      (b * w * b⁻¹).val j k := by
    unfold b
    rw [← map_inv,Units.val_mul,Units.val_mul]
    simp only [Matrix.mul_apply]
    rfl
  have hix : (b*x*b⁻¹)⁻¹ = b*x⁻¹*b⁻¹ := by group
  rw [show Matrix.GeneralLinearGroup.map i a = b from rfl]
  obtain ⟨c,j,k⟩ := s
  simp only [slot,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
  cases c
  · change _ = ((b*x*b⁻¹)⁻¹).val j k
    rw [hix]
    exact he x⁻¹ j k
  · exact he x j k

variable [Algebra F E] [Algebra F K]

def substitute (a : MatGroup n E) : Reg n F →+* Reg n E :=
  eval₂Hom (C.comp (algebraMap F E)) (slot a)

theorem eval_substitute (i : E →ₐ[F] K) (a : MatGroup n E) (x : MatGroup n K) (p : Reg n F) :
    eval₂Hom i.toRingHom (entriesInv x) (substitute a p) =
    eval₂ (algebraMap F K) (entriesInv
      (Matrix.GeneralLinearGroup.map i.toRingHom a * x *
        (Matrix.GeneralLinearGroup.map i.toRingHom a)⁻¹)) p := by
  have he : (eval₂Hom i.toRingHom (entriesInv x)).comp
      (C.comp (algebraMap F E)) = algebraMap F K := by
    apply RingHom.ext
    intro r
    rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_C]
    exact i.commutes r
  rw [substitute,map_eval₂Hom,he,show (fun s => eval₂Hom i.toRingHom (entriesInv x) (slot a s)) = _
    from funext (eval_slot i.toRingHom a x)]
  rfl

theorem conjugation_upgrade (i : AlgebraicClosure F →ₐ[F] K)
    (a : MatGroup n (AlgebraicClosure F))
    (ha : ∀ y ∈ M.geom, a*y*a⁻¹ ∈ H.geom)
    (x : MatGroup n K) (hx : x ∈ M.points K) :
    Matrix.GeneralLinearGroup.map i.toRingHom a * x *
      (Matrix.GeneralLinearGroup.map i.toRingHom a)⁻¹ ∈ H.points K := by
  let ev := eval₂Hom i.toRingHom (entriesInv x)
  have he (p : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p) =
      eval₂ (algebraMap F K) (entriesInv x) p := by
    unfold ev
    rw [eval₂Hom_map_hom,show i.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F K from RingHom.ext fun a => i.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' M.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,he]
    exact (M.cut K x).mp hx p hp
  rw [H.cut]
  intro p hp
  rw [← eval_substitute i a x p]
  change ev (substitute a p) = 0
  rw [← RingHom.mem_ker]
  apply hi
  apply M.geometricIdeal
  intro y hy
  have e : Matrix.GeneralLinearGroup.map (AlgHom.id F (AlgebraicClosure F)).toRingHom a = a := by
    apply Units.ext
    ext j k
    rfl
  change eval₂Hom (AlgHom.id F (AlgebraicClosure F)).toRingHom (entriesInv y) (substitute a p) = 0
  rw [eval_substitute,e]
  exact (H.cut _ _).mp (ha y hy) p hp

theorem conjugation_iff (i : AlgebraicClosure F →ₐ[F] K)
    (u : MatGroup n (AlgebraicClosure F))
    (h : ∀ y, y ∈ M.geom ↔ u⁻¹ * y * u ∈ H.geom) (x : MatGroup n K) :
    x ∈ M.points K ↔
      (Matrix.GeneralLinearGroup.map i.toRingHom u)⁻¹ * x *
        Matrix.GeneralLinearGroup.map i.toRingHom u ∈ H.points K := by
  constructor
  · intro hx
    have h₀ (y) (hy : y ∈ M.geom) : u⁻¹*y*(u⁻¹)⁻¹ ∈ H.geom := by
      rw [inv_inv]
      exact (h y).mp hy
    simpa only [map_inv,inv_inv] using conjugation_upgrade i u⁻¹ h₀ x hx
  · intro hx
    have h₀ (y) (hy : y ∈ H.geom) : u*y*u⁻¹ ∈ M.geom := by
      rw [h,mul_assoc u y,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
      exact hy
    have h₁ := conjugation_upgrade i u h₀ _ hx
    rw [mul_assoc ((Matrix.GeneralLinearGroup.map i.toRingHom u)⁻¹) x, mul_inv_cancel_left,
      mul_assoc, mul_inv_cancel, mul_one] at h₁
    exact h₁

end ChangeField

def Chart (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F))
    (v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) : Prop :=
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  ∃ i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K,
    Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) b *
      Matrix.GeneralLinearGroup.map i.toRingHom u ∈ H.points (AlgebraicClosure K)

theorem chart_conjugation {u : MatGroup n (AlgebraicClosure F)}
    (hd : ∀ y, y ∈ M.geom ↔ u⁻¹ * y * u ∈ H.geom)
    {v : ResearchSupport.Defs.Ramanujan.Place F} {b : MatGroup n (LocalField v)} (hb : Chart H u v b)
    (x : MatGroup n (LocalField v)) :
    x ∈ M.localPoints v ↔ b * x * b⁻¹ ∈ H.localPoints v := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  let L := AlgebraicClosure K
  let i₀ := IsScalarTower.toAlgHom F K L
  let B := Matrix.GeneralLinearGroup.map i₀.toRingHom b
  let Y := Matrix.GeneralLinearGroup.map i₀.toRingHom x
  obtain ⟨i,hi⟩ := hb
  let U := Matrix.GeneralLinearGroup.map i.toRingHom u
  change B * U ∈ H.points L at hi
  change x ∈ M.points K ↔ b*x*b⁻¹ ∈ H.points K
  rw [← modelBaseChange M i₀ x,← modelBaseChange H i₀ (b*x*b⁻¹),map_mul,map_mul,map_inv,
    conjugation_iff i u hd]
  change U⁻¹*Y*U ∈ H.points L ↔ B*Y*B⁻¹ ∈ H.points L
  constructor
  · intro hy
    have he : (B*U)*(U⁻¹*Y*U)*(B*U)⁻¹ = B*Y*B⁻¹ := by group
    rw [← he]
    exact (H.points L).mul_mem ((H.points L).mul_mem hi hy) ((H.points L).inv_mem hi)
  · intro hy
    have he : (B*U)⁻¹*(B*Y*B⁻¹)*(B*U) = U⁻¹*Y*U := by group
    rw [← he]
    exact (H.points L).mul_mem ((H.points L).mul_mem ((H.points L).inv_mem hi) hy) hi

def build (a : InnerCocycle H) (M : GroupModel F n)
    (u : MatGroup n (AlgebraicClosure F)) (hu : SepEntries u)
    (hs : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (hd : ∀ y, y ∈ M.geom ↔ u⁻¹ * y * u ∈ H.geom)
    (b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v)) (hc : ∀ v, Chart H u v (b v))
    (hi : ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) : InnerPresentation a where
  model := M
  u := u
  separable := hu
  splits := hs
  descent := hd
  b := b
  chart := hc
  transfer := glueMatrices b (fun v => chart_conjugation hd (hc v)) hi
  coordinates _ _ := rfl

theorem sufficient (a : InnerCocycle H) (M : GroupModel F n)
    (u : MatGroup n (AlgebraicClosure F)) (hu : SepEntries u)
    (hs : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (hd : ∀ y, y ∈ M.geom ↔ u⁻¹ * y * u ∈ H.geom)
    (hc : ∀ v, ∃ b, Chart H u v b)
    (hi : ∀ᶠ v in cofinite, ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b) :
    Nonempty (InnerPresentation a) := by
  classical
  let P (v : ResearchSupport.Defs.Ramanujan.Place F) := ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b
  have h (v) : ∃ b, Chart H u v b ∧ (P v → b ∈ integralGL (LocalIntegers v) n) := by
    by_cases hv : P v
    · obtain ⟨b,hb,hc⟩ := hv
      exact ⟨b,hc,fun _ => hb⟩
    · obtain ⟨b,hb⟩ := hc v
      exact ⟨b,hb,fun h => (hv h).elim⟩
  choose b hch hi' using h
  exact ⟨build a M u hu hs hd b hch (hi.mono hi')⟩

theorem cohomologous_trivial {a : InnerCocycle H}
    (h : Cohomologous (InnerCocycle.trivial H) a) : Nonempty (InnerPresentation a) := by
  obtain ⟨u,hu,hsep,he⟩ := h
  have hd (y) : y ∈ H.geom ↔ u⁻¹*y*u ∈ H.geom := by
    constructor
    · exact fun hy => H.geom.mul_mem (H.geom.mul_mem (H.geom.inv_mem hu) hy) hu
    · intro hy
      have e : u*(u⁻¹*y*u)*u⁻¹ = y := by group
      rw [← e]
      exact H.geom.mul_mem (H.geom.mul_mem hu hy) (H.geom.inv_mem hu)
  refine ⟨build a H u hsep ?_ hd (fun _ => 1) ?_ (Eventually.of_forall fun _ => one_mem _)⟩
  · intro g
    simpa only [InnerCocycle.trivial, mul_one] using (he g).symm
  · intro v
    let K := LocalField v
    let : Algebra F K := (embedLocal v).toAlgebra
    let i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
    exact ⟨i, by rw [map_one,one_mul]; exact (modelBaseChange H i u).mpr hu⟩

section Rationality

open Matrix.GeneralLinearGroup

theorem lift_gl (i : F →+* K) (x : MatGroup n K)
    (hx : ∀ j k, x.val j k ∈ Set.range i) :
    ∃ y : MatGroup n F, Matrix.GeneralLinearGroup.map i y = x := by
  choose f hf using hx
  let a : Matrix (Fin n) (Fin n) F := Matrix.of f
  have he : i.mapMatrix a = x.val := Matrix.ext hf
  have hd : a.det ≠ 0 := by
    intro hz
    apply Matrix.GeneralLinearGroup.det_ne_zero x
    rw [← he,← i.map_det,hz,map_zero]
  exact ⟨mkOfDetNeZero a hd,Units.ext he⟩

theorem sep_lift (u : MatGroup n (AlgebraicClosure F)) (hu : SepEntries u) :
    ∃ x : MatGroup n (separableClosure F (AlgebraicClosure F)),
      Matrix.GeneralLinearGroup.map
        (algebraMap (separableClosure F (AlgebraicClosure F)) (AlgebraicClosure F)) x = u :=
  lift_gl _ _ (fun j k => ⟨⟨_,hu j k⟩,rfl⟩)

theorem sep_inv {u : MatGroup n (AlgebraicClosure F)} (hu : SepEntries u) :
    SepEntries u⁻¹ := by
  obtain ⟨x,rfl⟩ := sep_lift _ hu
  rw [← map_inv]
  exact fun j k => ((x⁻¹).val j k).property

theorem sep_mul {u v : MatGroup n (AlgebraicClosure F)} (hu : SepEntries u) (hv : SepEntries v) :
    SepEntries (u*v) := by
  obtain ⟨x,rfl⟩ := sep_lift _ hu
  obtain ⟨y,rfl⟩ := sep_lift _ hv
  rw [← map_mul]
  exact fun j k => ((x*y).val j k).property

theorem fixed_sep {x : AlgebraicClosure F} (hx : IsSeparable F x)
    (hf : ∀ s : absoluteGaloisGroup F, s.toRingEquiv x = x) :
    x ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  let E := separableClosure F (AlgebraicClosure F)
  let y : E := ⟨x,hx⟩
  have hm : y ∈ Set.range (algebraMap F E) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    apply (algebraMap E (AlgebraicClosure F)).injective
    rw [← σ.liftNormal_commutes (AlgebraicClosure F) y]
    exact hf (σ.liftNormal (AlgebraicClosure F))
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,congrArg (algebraMap E (AlgebraicClosure F)) ha⟩

theorem fixed_gl (x : MatGroup n (AlgebraicClosure F)) (hx : SepEntries x)
    (hf : ∀ s : absoluteGaloisGroup F, galMatrix s x = x) :
    ∃ y : MatGroup n F, Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) y = x := by
  apply lift_gl
  intro j k
  exact fixed_sep (hx j k) fun s => congrArg (fun z : MatGroup n _ => z.val j k) (hf s)

variable [Algebra F K]

theorem restriction (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (s : absoluteGaloisGroup K) :
    ∃ g : absoluteGaloisGroup F, ∀ y, s.toRingEquiv (i y) = i (g.toRingEquiv y) := by
  let : Algebra (AlgebraicClosure F) (AlgebraicClosure K) := i.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let σ := s.restrictScalars F
  exact ⟨σ.restrictNormal (AlgebraicClosure F), fun y =>
    (σ.restrictNormal_commutes (AlgebraicClosure F) y).symm⟩

theorem sep_map (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    {u : MatGroup n (AlgebraicClosure F)} (hu : SepEntries u) :
    SepEntries (F := K) (Matrix.GeneralLinearGroup.map i.toRingHom u) :=
  fun j k => IsSeparable.tower_top K (IsSeparable.map i i.injective (hu j k))

end Rationality

theorem chart_exists {a : InnerCocycle H} {u : MatGroup n (AlgebraicClosure F)}
    (hu : SepEntries u) (he : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (v : ResearchSupport.Defs.Ramanujan.Place F) (hv : SplitAt a v) : ∃ b, Chart H u v b := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  obtain ⟨i,x,hx,hsep,hs⟩ := hv
  let U := Matrix.GeneralLinearGroup.map i.toRingHom u
  have hfix (s : absoluteGaloisGroup K) : galMatrix s (x * U⁻¹) = x * U⁻¹ := by
    obtain ⟨g,hg⟩ := restriction i s
    have hh : Matrix.GeneralLinearGroup.map i.toRingHom (galMatrix g u) = galMatrix s U := by
      apply Units.ext
      exact Matrix.ext fun j k => (hg (u.val j k)).symm
    have hz := hs s g hg
    rw [← he,map_mul,map_inv,hh] at hz
    change U⁻¹ * galMatrix s U = x⁻¹ * galMatrix s x at hz
    rw [map_mul,map_inv,show galMatrix s x = x * (U⁻¹ * galMatrix s U) by
      rw [hz,mul_inv_cancel_left]]
    group
  obtain ⟨b,hb⟩ := fixed_gl _ (sep_mul hsep (sep_inv (sep_map i hu))) hfix
  exact ⟨b,i,by rw [hb,show Matrix.GeneralLinearGroup.map i.toRingHom u = U from rfl,
    inv_mul_cancel_right]; exact hx⟩

theorem of_integral_charts {a : InnerCocycle H} (ha : ∀ v, SplitAt a v)
    (M : GroupModel F n) (u : MatGroup n (AlgebraicClosure F)) (hu : SepEntries u)
    (hs : ∀ g, u⁻¹ * galMatrix g u = a.z g)
    (hd : ∀ y, y ∈ M.geom ↔ u⁻¹ * y * u ∈ H.geom)
    (hi : ∀ᶠ v in cofinite, ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b) :
    Nonempty (InnerPresentation a) :=
  sufficient a M u hu hs hd (fun v => chart_exists hu hs v (ha v)) hi

end InnerTransport

end

/-! Matrix Hilbert 90 over a possibly imperfect field.
The finite stage is obtained from local constancy in the Krull topology.
The separable part alone distinguishes its embeddings. -/
noncomputable section
open Field Filter IntermediateField Submodule
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Topology Classical

namespace InnerTransport.Hilbert

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n} (a : InnerCocycle H)

theorem z_one : a.z 1 = 1 := by
  have he : galMatrix (1 : (absoluteGaloisGroup F)) (a.z 1) = a.z 1 := by
    apply Units.ext
    exact Matrix.ext fun _ _ => rfl
  have h := a.cocycle 1 1
  rw [one_mul,he] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def KernelAt (E : IntermediateField F (AlgebraicClosure F)) : Prop :=
  ∀ g : (absoluteGaloisGroup F), g ∈ E.fixingSubgroup → a.z g = 1

theorem finite_stage : ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧ KernelAt a E := by
  have hi : {g : (absoluteGaloisGroup F) | a.z g = 1} ∈ 𝓝 (1 : (absoluteGaloisGroup F)) :=
    (a.smooth.isOpen_fiber 1).mem_nhds (z_one a)
  obtain ⟨_,⟨_,⟨E,hE,rfl⟩,rfl⟩,he⟩ :=
    (galGroupBasis F (AlgebraicClosure F)).nhds_one_hasBasis.mem_iff.mp hi
  exact ⟨E,hE,fun _ hg => he hg⟩

abbrev Emb (E : IntermediateField F (AlgebraicClosure F)) := E →ₐ[F] (AlgebraicClosure F)

def lift (E : IntermediateField F (AlgebraicClosure F)) (i : Emb E) : (absoluteGaloisGroup F) :=
  AlgEquiv.ofBijective (i.liftNormal (AlgebraicClosure F)) (AlgHom.normal_bijective F (AlgebraicClosure F) (AlgebraicClosure F) _)

theorem lift_apply (E : IntermediateField F (AlgebraicClosure F)) (i : Emb E) (x : E) : (lift E i).toRingEquiv x.val = i x :=
  i.liftNormal_commutes (AlgebraicClosure F) x

def translate (E : IntermediateField F (AlgebraicClosure F)) (s : (absoluteGaloisGroup F)) : Equiv.Perm (Emb E) where
  toFun i := s.toAlgHom.comp i
  invFun i := s.symm.toAlgHom.comp i
  left_inv i := AlgHom.ext fun x => s.symm_apply_apply (i x)
  right_inv i := AlgHom.ext fun x => s.apply_symm_apply (i x)

theorem equal_on (E : IntermediateField F (AlgebraicClosure F)) (hk : KernelAt a E) (s t : (absoluteGaloisGroup F))
    (h : ∀ x : E, s.toRingEquiv x.val = t.toRingEquiv x.val) :
    a.z s = a.z t := by
  have hh : t⁻¹*s ∈ E.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff (K := E) (t⁻¹*s)).mpr ?_
    intro x hx
    change t.toRingEquiv.symm (s.toRingEquiv x) = x
    have h₁ : s.toRingEquiv x = t.toRingEquiv x := h ⟨x,hx⟩
    exact (congrArg t.toRingEquiv.symm h₁).trans (t.toRingEquiv.symm_apply_apply x)
  have e := a.cocycle t (t⁻¹*s)
  rw [mul_inv_cancel_left,hk _ hh,map_one,mul_one] at e
  exact e

def c (E : IntermediateField F (AlgebraicClosure F)) (i : Emb E) := (a.z (lift E i))⁻¹

theorem c_base (E : IntermediateField F (AlgebraicClosure F)) (hk : KernelAt a E) : c a E E.val = 1 := by
  have hz : a.z (lift E E.val) = a.z 1 :=
    equal_on a E hk _ _ (fun x => lift_apply E E.val x)
  rw [c,hz,z_one,inv_one]

theorem c_translate (E : IntermediateField F (AlgebraicClosure F)) (hk : KernelAt a E) (s : (absoluteGaloisGroup F)) (i : Emb E) :
    galMatrix s (c a E i) = c a E (translate E s i) * a.z s := by
  have hz : a.z (lift E (translate E s i)) = a.z (s * lift E i) := by
    apply equal_on a E hk
    intro x
    rw [lift_apply]
    exact congrArg s.toRingEquiv (lift_apply E i x).symm
  rw [c,c,hz,a.cocycle,mul_inv_rev,inv_mul_cancel_right,map_inv]

abbrev Sep (E : IntermediateField F (AlgebraicClosure F)) := separableClosure F E

def χ (E : IntermediateField F (AlgebraicClosure F)) (i : Emb E) : Sep E →* (AlgebraicClosure F) :=
  (i.toRingHom.comp (algebraMap (Sep E) E)).toMonoidHom

theorem χ_injective (E : IntermediateField F (AlgebraicClosure F)) : Function.Injective (χ E) := by
  intro i j h
  apply AlgHom.toRingHom_injective
  apply IsPurelyInseparable.injective_comp_algebraMap (Sep E) E (AlgebraicClosure F)
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem χ_span (E : IntermediateField F (AlgebraicClosure F)) [Finite (Emb E)] :
    span (AlgebraicClosure F) (Set.range (fun x : Sep E => fun i => χ E i x)) = ⊤ :=
  span_flip_eq_top_iff_linearIndependent.mpr
    ((linearIndependent_monoidHom (Sep E) (AlgebraicClosure F)).comp (χ E) (χ_injective E))

def fixedRows : Set (Fin n → (AlgebraicClosure F)) :=
  {r | (∀ j, IsSeparable F (r j)) ∧
    ∀ g : (absoluteGaloisGroup F), ∀ j, g.toRingEquiv (r j) = ∑ k, r k * (a.z g).val k j}

def row (E : IntermediateField F (AlgebraicClosure F)) [Fintype (Emb E)] (r : Fin n) : (Emb E → (AlgebraicClosure F)) →ₗ[(AlgebraicClosure F)] (Fin n → (AlgebraicClosure F)) where
  toFun t := ∑ i, t i • (c a E i).val r
  map_add' t u := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' b t := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,mul_smul]

theorem row_apply (E : IntermediateField F (AlgebraicClosure F)) [Fintype (Emb E)] (r j : Fin n) (t : Emb E → (AlgebraicClosure F)) :
    row a E r t j = ∑ i, t i * (c a E i).val r j := by
  change (∑ i, t i • (c a E i).val r) j = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem row_fixed (E : IntermediateField F (AlgebraicClosure F)) [Fintype (Emb E)] (hk : KernelAt a E) (r : Fin n) (x : Sep E) :
    row a E r (fun i => χ E i x) ∈ fixedRows a := by
  constructor
  · intro j
    rw [row_apply]
    apply (separableClosure F (AlgebraicClosure F)).sum_mem
    intro i _
    exact isSeparable_mul (IsSeparable.map i i.injective x.property)
      (sep_inv (a.separable (lift E i)) r j)
  · intro s j
    simp only [row_apply,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun k i => χ E i x * (c a E i).val r k * (a.z s).val k j)]
    refine Fintype.sum_equiv (translate E s) _ _ fun i => ?_
    have h₁ : s.toRingEquiv (χ E i x) = χ E (translate E s i) x := rfl
    have h₂ : s.toRingEquiv ((c a E i).val r j) =
        ∑ k, (c a E (translate E s i)).val r k * (a.z s).val k j := by
      change (galMatrix s (c a E i)).val r j = _
      rw [c_translate a E hk,Units.val_mul,Matrix.mul_apply]
    rw [h₁,h₂,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

theorem row_in_span (E : IntermediateField F (AlgebraicClosure F)) [Fintype (Emb E)] (hk : KernelAt a E) (r : Fin n) (t : Emb E → (AlgebraicClosure F)) :
    row a E r t ∈ span (AlgebraicClosure F) (fixedRows a) := by
  have ht : t ∈ span (AlgebraicClosure F) (Set.range (fun x : Sep E => fun i => χ E i x)) := by
    rw [χ_span]
    exact Submodule.mem_top
  induction ht using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    exact Submodule.subset_span (row_fixed a E hk r x)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul u _ _ h => rw [map_smul]; exact Submodule.smul_mem _ u h

theorem span_fixed (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] (hk : KernelAt a E) :
    span (AlgebraicClosure F) (fixedRows a) = ⊤ := by
  let : Fintype (Emb E) := Fintype.ofFinite _
  refine top_unique ?_
  rw [← (Pi.basisFun (AlgebraicClosure F) (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have h := row_in_span a E hk j (Pi.single E.val 1)
  have he : row a E j (Pi.single E.val 1) = Pi.basisFun (AlgebraicClosure F) (Fin n) j := by
    ext k
    rw [row_apply,Finset.sum_eq_single E.val]
    · simp [c_base a E hk,Pi.single_apply,Matrix.one_apply,eq_comm]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,zero_mul]
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  rwa [he] at h

theorem spanning : span (AlgebraicClosure F) (fixedRows a) = ⊤ := by
  obtain ⟨E,hE,h⟩ := finite_stage a
  exact span_fixed a E h

theorem split :
    ∃ u : MatGroup n (AlgebraicClosure F), SepEntries u ∧ ∀ g, u⁻¹ * galMatrix g u = a.z g := by
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent (AlgebraicClosure F) (fixedRows a)
  have he : Set.range ((↑) : B → Fin n → (AlgebraicClosure F)) = B := Subtype.range_coe
  let b : Module.Basis B (AlgebraicClosure F) (Fin n → (AlgebraicClosure F)) := Module.Basis.mk hli (by rw [he,hspan,spanning])
  let e := b.indexEquiv (Pi.basisFun (AlgebraicClosure F) (Fin n))
  let m : Matrix (Fin n) (Fin n) (AlgebraicClosure F) := Matrix.of fun j => (e.symm j).val
  have hrow (j) : m j ∈ fixedRows a := hB (e.symm j).property
  have hm : IsUnit m := Matrix.linearIndependent_row_iff_isUnit.mp (hli.comp e.symm e.symm.injective)
  let u := hm.unit
  refine ⟨u,fun i j => (hrow i).1 j,fun g => ?_⟩
  have hg : galMatrix g u = u * a.z g := by
    apply Units.ext
    rw [Units.val_mul]
    ext i j
    rw [Matrix.mul_apply]
    exact (hrow i).2 g j
  rw [hg,inv_mul_cancel_left]

end InnerTransport.Hilbert
end

end InnerTransport

section InnerHilbert

/-!
Pure inner classes as a matrix orbit problem.
The equations below distinguish rational orbits by ordinary matrices of the same size.
-/
noncomputable section
open Field
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

def base : MatGroup n F →* MatGroup n (AlgebraicClosure F) :=
  Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F))

theorem base_sep (x : MatGroup n F) : SepEntries (base x) :=
  fun i j => isSeparable_algebraMap (K := (AlgebraicClosure F)) (x.val i j)

theorem base_fixed (g : (absoluteGaloisGroup F)) (x : MatGroup n F) : galMatrix g (base x) = base x :=
  Units.ext (Matrix.ext fun i j => g.commutes (x.val i j))

def Split (a : InnerCocycle H) (u : MatGroup n (AlgebraicClosure F)) : Prop :=
  SepEntries u ∧ ∀ g, u⁻¹ * galMatrix g u = a.z g

def Admissible (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F)) : Prop :=
  SepEntries u ∧ (∀ g : (absoluteGaloisGroup F), u⁻¹ * galMatrix g u ∈ H.geom) ∧
  ∀ v : ResearchSupport.Defs.Ramanujan.Place F, ∃ b, Chart H u v b

def Same (H : GroupModel F n) (u v : MatGroup n (AlgebraicClosure F)) : Prop :=
  ∃ c : MatGroup n F, u⁻¹ * base c * v ∈ H.geom

theorem same_refl (H : GroupModel F n) (u : MatGroup n (AlgebraicClosure F)) : Same H u u :=
  ⟨1,by rw [map_one,mul_one,inv_mul_cancel]; exact one_mem _⟩

theorem Same.symm {u v : MatGroup n (AlgebraicClosure F)} (h : Same H u v) : Same H v u := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c⁻¹,?_⟩
  rw [map_inv,show v⁻¹ * (base c)⁻¹ * u = (u⁻¹ * base c * v)⁻¹ by group]
  exact H.geom.inv_mem hc

theorem Same.trans {u v w : MatGroup n (AlgebraicClosure F)} (h : Same H u v) (h' : Same H v w) :
    Same H u w := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨c*d,?_⟩
  rw [map_mul,show u⁻¹ * (base c * base d) * w =
      (u⁻¹ * base c * v) * (v⁻¹ * base d * w) by group]
  exact H.geom.mul_mem hc hd

theorem same_iff {a b : InnerCocycle H} {u v : MatGroup n (AlgebraicClosure F)}
    (ha : Split a u) (hb : Split b v) :
    Same H u v ↔ Cohomologous a b := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨_,hc,sep_mul (sep_mul (sep_inv ha.1) (base_sep c)) hb.1,fun g => ?_⟩
    rw [← hb.2,← ha.2,map_mul,map_mul,map_inv,base_fixed]
    group
  · rintro ⟨x,hx,hx',h⟩
    have hfix (g : (absoluteGaloisGroup F)) : galMatrix g (u*x*v⁻¹) = u*x*v⁻¹ := by
      have he := h g
      rw [← ha.2,← hb.2] at he
      have hg : galMatrix g v = v * (x⁻¹ * (u⁻¹ * galMatrix g u) * galMatrix g x) := by
        rw [← he,mul_inv_cancel_left]
      rw [map_mul,map_mul,map_inv,hg]
      group
    obtain ⟨c,hc⟩ := fixed_gl _ (sep_mul (sep_mul ha.1 hx') (sep_inv hb.1)) hfix
    refine ⟨c,?_⟩
    change base c = u*x*v⁻¹ at hc
    rw [hc,show u⁻¹ * (u*x*v⁻¹) * v = x by group]
    exact hx

theorem admissible_of_split {a : InnerCocycle H} {u : MatGroup n (AlgebraicClosure F)}
    (ha : Split a u) (h : ∀ v, SplitAt a v) : Admissible H u := by
  refine ⟨ha.1,fun g => ?_,fun v => chart_exists ha.1 ha.2 v (h v)⟩
  rw [ha.2]
  exact a.inside g

theorem splitAt_of_chart {a : InnerCocycle H} {u : MatGroup n (AlgebraicClosure F)}
    (ha : Split a u) {v : ResearchSupport.Defs.Ramanujan.Place F} {b : MatGroup n (LocalField v)} (hb : Chart H u v b) :
    SplitAt a v := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  obtain ⟨i,hi⟩ := hb
  let U := Matrix.GeneralLinearGroup.map i.toRingHom u
  change base b * U ∈ H.points (AlgebraicClosure K) at hi
  refine ⟨i,_,hi,sep_mul (base_sep b) (sep_map i ha.1),fun s g h => ?_⟩
  have he : Matrix.GeneralLinearGroup.map i.toRingHom (galMatrix g u) = galMatrix s U :=
    Units.ext (Matrix.ext fun j k => (h (u.val j k)).symm)
  rw [← ha.2,map_mul,map_inv,he,map_mul,base_fixed]
  change U⁻¹ * galMatrix s U = _
  group

abbrev Local (H : GroupModel F n) := {a : InnerCocycle H // ∀ v, SplitAt a v}

def trivial (H : GroupModel F n) : Local H :=
  ⟨InnerCocycle.trivial H,fun v => by
    let p := InnerPresentation.identity H
    exact splitAt_of_chart (a := InnerCocycle.trivial H) (u := p.u)
      ⟨p.separable,p.splits⟩ (b := p.b v) (p.chart v)⟩

def lift (a : Local H) := Classical.choose (Hilbert.split a.val)

theorem lift_split (a : Local H) : Split a.val (lift a) :=
  Classical.choose_spec (Hilbert.split a.val)

theorem lift_admissible (a : Local H) : Admissible H (lift a) :=
  admissible_of_split (lift_split a) a.property

def rel (H : GroupModel F n) : Setoid (Local H) where
  r a b := Same H (lift a) (lift b)
  iseqv := ⟨fun _ => same_refl _ _,fun h => h.symm,fun h h' => h.trans h'⟩

abbrev Classes (H : GroupModel F n) := Quotient (rel H)

def project (a : Local H) : Classes H := Quotient.mk (rel H) a

theorem eq_iff (a b : Local H) : project a = project b ↔ Cohomologous a.val b.val :=
  Iff.trans Quotient.eq (same_iff (lift_split a) (lift_split b))

def rep (q : Classes H) : Local H :=
  if q = project (trivial H) then trivial H else q.out

theorem project_rep (q : Classes H) : project (rep q) = q := by
  unfold rep
  split
  · exact (by assumption : q = project (trivial H)).symm
  · exact Quotient.out_eq q

def index [Finite (Classes H)] : PureInnerIndex H where
  I := Classes H
  neutral := project (trivial H)
  rep q := (rep q).val
  base := by simp [rep,trivial]
  locallyTrivial q := (rep q).property
  exhaust a ha := by
    let b : Local H := ⟨a,ha⟩
    exact ⟨project b,(eq_iff _ b).mp (project_rep (project b))⟩
  separated i j h := by
    have he := (eq_iff (rep i) (rep j)).mpr h
    rwa [project_rep,project_rep] at he

theorem index_iff : Nonempty (PureInnerIndex H) ↔ Finite (Classes H) := by
  constructor
  · rintro ⟨I⟩
    have : Finite I.I := I.finite
    let f : I.I → Classes H := fun i => project ⟨I.rep i,I.locallyTrivial i⟩
    apply Finite.of_surjective f
    intro q
    obtain ⟨i,hi⟩ := I.exhaust (rep q).val (rep q).property
    refine ⟨i,?_⟩
    exact ((eq_iff ⟨I.rep i,I.locallyTrivial i⟩ (rep q)).mpr hi).trans (project_rep q)
  · intro h
    exact ⟨index⟩

theorem by_cover {ι : Type} [Finite ι] (f : ι → MatGroup n (AlgebraicClosure F))
    (h : ∀ u, Admissible H u → ∃ i, Same H (f i) u) : Nonempty (PureInnerIndex H) := by
  apply index_iff.mpr
  choose j hj using fun q : Classes H => h _ (lift_admissible (rep q))
  apply Finite.of_injective j
  intro x y he
  have hh := hj x
  rw [he] at hh
  have hxy := (eq_iff (rep x) (rep y)).mpr
    ((same_iff (lift_split _) (lift_split _)).mp (hh.symm.trans (hj y)))
  rwa [project_rep,project_rep] at hxy

end InnerTransport.Pure
end

end InnerHilbert

section GRShape

/-! A reduction of an arbitrary adelic general linear matrix modulo right
multiplication by a rational matrix and a diagonal matrix at one place. -/
noncomputable section
open AlgebraicCurve
open scoped Classical

namespace GRSingle.Lattice.Successive

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k] [IsCurveOver k F]

theorem shape (hg : StichtenothGenusExists k F) (w : AlgebraicCurve.Place k F) (n : ℕ) :
    ∃ d : AlgebraicCurve.Place k F → F, (∀ v, d v ≠ 0) ∧ {v | d v ≠ 1}.Finite ∧
      ∀ A : AlgebraicCurve.Place k F → Matrix (Fin n) (Fin n) F, {v | A v ≠ 1}.Finite →
      (∀ v, (A v).det ≠ 0) → ∃ (T : Matrix (Fin n) (Fin n) F) (t : Fin n → F)
        (Z : AlgebraicCurve.Place k F → Matrix (Fin n) (Fin n) F),
        T.det ≠ 0 ∧ (∀ i, t i ≠ 0) ∧
        (∀ v, A v * Z v = if v = w then T * Matrix.diagonal t else T) ∧
        (∀ v, (Z v).det ≠ 0) ∧
        ∀ v, Integral v (Z v) ∧ Integral v (d v • (Z v)⁻¹) := by
  obtain ⟨_,_,γ,_,hγ⟩ := hg
  let b := γ - 1
  have hb (D : Divisor k F) : Divisor.degree D - (ell D : ℤ) ≤ b := by
    have := hγ.isMax D
    unfold b
    omega
  obtain ⟨E,hE⟩ := Scalar.effective_bound w (n * (b + (w.deg : ℤ)))
  have hd (v : AlgebraicCurve.Place k F) : ∃ x : F, x ≠ 0 ∧ v.ord x = E v ∧ (E v = 0 → x = 1) := by
    by_cases h : E v = 0
    · exact ⟨1,one_ne_zero,by simp [h],fun _ => rfl⟩
    obtain ⟨x,hx,hx'⟩ := order_value v (E v)
    exact ⟨x,hx,hx',fun h' => (h h').elim⟩
  choose d hd₀ hd₁ hd₂ using hd
  refine ⟨d,hd₀,E.support.finite_toSet.subset (fun v hv =>
    Finsupp.mem_support_iff.mpr (mt (hd₂ v) hv)),?_⟩
  intro A hA hinv
  let P : Divisor k F := Finsupp.onFinset hA.toFinset (fun v => v.ord (A v).det) (by
    intro v hv
    apply hA.mem_toFinset.mpr
    intro h
    apply hv
    simp [h])
  have hP (v) : v.ord (A v).det = P v := by
    unfold P
    rw [Finsupp.onFinset_apply]
  obtain ⟨T,t,Z,D,hT,ht,he,hi,hn,hz,hdeg⟩ := frame b hb A hA hinv P hP w
  have h0 (v) : 0 ≤ D v ∧ ∀ i j, Lower v (-D v) ((Z v)⁻¹ i j) := by
    have hh := local_inverse v (Z v) (hn v) 0 le_rfl (fun i j =>
      Or.inr (by rw [neg_zero]; exact v.ord_nonneg_of_mem (hi v i j)))
    rwa [mul_zero,zero_add,hz] at hh
  refine ⟨T,t,Z,hT,ht,he,hn,fun v => ⟨hi v,fun i j => ?_⟩⟩
  apply (lower_scaled v (hd₀ v) _).mpr
  rw [hd₁]
  exact ((h0 v).2 i j).imp_right ((neg_le_neg (hE D (fun r => (h0 r).1) hdeg v)).trans ·)

end GRSingle.Lattice.Successive

end
noncomputable section
open Filter GRSingle
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open Matrix.GeneralLinearGroup
open scoped Classical

namespace InnerTransport.Pure.Reduction

variable {k F K : Type} [Field k] [Field F] [Field K] {n : ℕ}

def box (O : ValuationSubring K) (d : K) (n : ℕ) : Set (MatGroup n K) :=
  {x | (∀ i j, x.val i j ∈ O) ∧ ∀ i j, d * (x⁻¹).val i j ∈ O}

theorem box_one (O : ValuationSubring K) (n : ℕ) :
    box O 1 n = (integralGL O n : Set (MatGroup n K)) := by
  ext x
  change ((_ ∧ ∀ i j, 1 * (x⁻¹).val i j ∈ O) ↔ _ ∧ ∀ i j, (x⁻¹).val i j ∈ O)
  simp only [one_mul]

theorem compact_box [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    (O : ValuationSubring K) (hO : IsCompact (O : Set K)) (d : K) (hd : d ≠ 0) (n : ℕ) :
    IsCompact (box O d n) := by
  let B (c : K) := {m : Matrix (Fin n) (Fin n) K | ∀ i j, c * m i j ∈ O}
  have hb (c : K) (hc : c ≠ 0) : IsCompact (B c) := by
    have h : IsCompact {x : K | c * x ∈ O} :=
      (Homeomorph.mulLeft₀ c hc).isCompact_preimage.mpr hO
    change IsCompact {m : Fin n → Fin n → K | ∀ i j, c * m i j ∈ O}
    exact isCompact_pi_infinite (s := fun _ : Fin n => {r : Fin n → K | ∀ j, c * r j ∈ O})
      fun _ => isCompact_pi_infinite (s := fun _ : Fin n => {x : K | c*x ∈ O}) fun _ => h
  let X := {m : Matrix (Fin n) (Fin n) K | ∀ i j, m i j ∈ O}
  have hx : IsCompact X := by simpa only [B,X,one_mul] using hb 1 one_ne_zero
  have hp : IsCompact (X ×ˢ (MulOpposite.unop ⁻¹' B d)) :=
    hx.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (hb d hd))
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage hp

theorem box_mul {O : ValuationSubring K} {d : K} {x y : MatGroup n K}
    (hx : x ∈ integralGL O n) (hy : y ∈ box O d n) : x*y ∈ box O d n := by
  constructor
  · intro i j
    rw [Units.val_mul,Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hx.1 i l) (hy.1 l j)
  · intro i j
    rw [mul_inv_rev,Units.val_mul,Matrix.mul_apply,Finset.mul_sum]
    apply sum_mem
    intro l _
    rw [← mul_assoc]
    exact mul_mem (hy.2 i l) (hx.2 l j)

def torus (t : Fin n → Fˣ) : MatGroup n F :=
  mkOfDetNeZero (Matrix.diagonal fun i => (t i).val)
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (t i).ne_zero)

def atLocal (v : ResearchSupport.Defs.Ramanujan.Place F) : MatGroup n F →* MatGroup n (LocalField v) :=
  Matrix.GeneralLinearGroup.map (embedLocal v)

def scaled (w : ResearchSupport.Defs.Ramanujan.Place F) (t : Fin n → Fˣ) (v : ResearchSupport.Defs.Ramanujan.Place F) : MatGroup n (LocalField v) :=
  if v = w then atLocal v (torus t) else 1

theorem embed_mem (v : ResearchSupport.Defs.Ramanujan.Place F) {x : F} (hx : x ∈ v.val) :
    embedLocal v x ∈ LocalIntegers v := by
  change Order.value v (Order.emb v x) ≤ 1
  rw [Order.emb_value]
  exact (v.val.valuation_le_one_iff x).mpr hx

variable [Finite k] [Algebra k F]

def places (k F : Type) [Field k] [Field F] [Finite k] [Algebra k F] :
    ResearchSupport.Defs.Ramanujan.Place F ≃ AlgebraicCurve.Place k F where
  toFun v := Order.curve v k
  invFun w := ⟨w.toValuationSubring,inferInstance⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite k] [Algebra k F] in
theorem lattice_left (v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) (B : MatGroup n F)
    (h : Approx.LatticeEq (LocalIntegers v) (b⁻¹).val (B.val.map (embedLocal v))) :
    b * atLocal v B ∈ integralGL (LocalIntegers v) n := by
  have hi := h.2.2
  rw [← coe_inv,inv_inv] at hi
  refine ⟨hi.1,?_⟩
  rw [coe_inv]
  exact hi.2

omit [Finite k] [Algebra k F] in
theorem box_map (v : ResearchSupport.Defs.Ramanujan.Place F) (Z : MatGroup n F) (d : F)
    (hZ : ∀ i j, Z.val i j ∈ v.val) (hI : ∀ i j, d * (Z⁻¹).val i j ∈ v.val) :
    atLocal v Z ∈ box (LocalIntegers v) (embedLocal v d) n := by
  refine ⟨fun i j => embed_mem v (hZ i j),fun i j => ?_⟩
  rw [← map_inv]
  have h := embed_mem v (hI i j)
  rw [map_mul] at h
  exact h

structure CompactLevel (F : Type) [Field F] (n : ℕ) where
  C : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Set (MatGroup n (LocalField v))
  compact : ∀ v, IsCompact (C v)
  integral : ∀ᶠ v in cofinite, C v ⊆ integralGL (LocalIntegers v) n

theorem reduce [AlgebraicCurve.IsCurveOver k F] (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v))) (w : ResearchSupport.Defs.Ramanujan.Place F)
    (n : ℕ) : ∃ C : CompactLevel F n, ∀ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v),
      (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n) →
      ∃ (T : MatGroup n F) (t : Fin n → Fˣ), ∀ v,
        b v * atLocal v T * scaled w t v ∈ C.C v := by
  let e := places k F
  obtain ⟨d,hd,hd',h⟩ := Lattice.Successive.shape hg (e w) n
  let C (v : ResearchSupport.Defs.Ramanujan.Place F) := box (LocalIntegers v) (embedLocal v (d (e v))) n
  have hi : ∀ᶠ v in cofinite, C v ⊆ integralGL (LocalIntegers v) n := by
    have hfin : {v | d (e v) ≠ 1}.Finite := hd'.preimage e.injective.injOn
    filter_upwards [hfin.eventually_cofinite_notMem] with v hv
    have he : d (e v) = 1 := not_not.mp hv
    unfold C
    rw [he,map_one,box_one]
  have hcomp (v) : IsCompact (C v) := compact_box _ (hc v) _ ((map_ne_zero _).mpr (hd _)) _
  refine ⟨⟨C,hcomp,hi⟩,?_⟩
  intro b hb
  let X (v : ResearchSupport.Defs.Ramanujan.Place F) := ((b v)⁻¹).val
  have hX (v) : (X v).det ≠ 0 := det_ne_zero _
  have ha : ∀ᶠ v in cofinite, Approx.MatInt (LocalIntegers v) (X v) ∧
      Approx.MatInt (LocalIntegers v) (X v)⁻¹ := by
    filter_upwards [hb] with v hv
    unfold X
    rw [← coe_inv,inv_inv]
    exact ⟨hv.2,hv.1⟩
  obtain ⟨B,hB,hB',hB''⟩ := Approx.rational_places X hX ha
  let A := B ∘ e.symm
  have hA : {p | A p ≠ 1}.Finite := hB.preimage e.symm.injective.injOn
  obtain ⟨T,t,Z,hT,ht,he,hz,hz'⟩ := h A hA (fun p => hB' _)
  let t' (i) := Units.mk0 (t i) (ht i)
  let T' := mkOfDetNeZero T hT
  refine ⟨T',t',fun v => ?_⟩
  let Y := mkOfDetNeZero (B v) (hB' v)
  let W := mkOfDetNeZero (Z (e v)) (hz _)
  have hY := lattice_left v (b v) Y (hB'' v)
  have hW : atLocal v W ∈ C v := by
    apply box_map v W (d (e v))
    · exact (hz' (e v)).1
    · rw [coe_inv]
      exact (hz' (e v)).2
  have heq : Y * W = T' * (if v = w then torus t' else 1) := by
    have h₀ := he (e v)
    simp only [A,Function.comp_apply,e.symm_apply_apply,e.apply_eq_iff_eq] at h₀
    apply Units.ext
    rw [Units.val_mul,Units.val_mul]
    split
    · rename_i hv
      rw [ite_eq_left hv] at h₀
      exact h₀
    · rename_i hv
      rw [ite_eq_right hv] at h₀
      rw [Units.val_one,mul_one]
      exact h₀
  have hmem := box_mul hY hW
  rw [mul_assoc,← map_mul,heq,map_mul,← mul_assoc] at hmem
  have hs : atLocal v (if v = w then torus t' else 1) = scaled w t' v := by
    unfold scaled
    split
    · rfl
    exact map_one _
  rw [hs] at hmem
  exact hmem

end InnerTransport.Pure.Reduction
end

end GRShape

section InnerBounded

/-!
An adelic sufficient condition for finiteness of pure inner classes.
The estimates concern only matrices and ordinary polynomial functions on GL.
-/
noncomputable section
open Field Filter MvPolynomial
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure

variable {F K L : Type} [Field F] [Field K] [Field L] {n : ℕ} {H : GroupModel F n}

def RegularFinite (F : Type) [Field F] : Prop :=
  {x : F | ∀ v : ResearchSupport.Defs.Ramanujan.Place F, embedLocal v x ∈ LocalIntegers v}.Finite

def IntegralAway (F : Type) [Field F] : Prop :=
  ∀ x : F, ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, embedLocal v x ∈ LocalIntegers v

theorem scalar_finite (hreg : RegularFinite F) (C : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Set (LocalField v))
    (hc : ∀ v, IsCompact (C v)) (hi : ∀ᶠ v in cofinite, C v ⊆ LocalIntegers v) :
    {x : F | ∀ v, embedLocal v x ∈ C v}.Finite := by
  let X := {x : F | ∀ v, embedLocal v x ∈ C v}
  let S := {v | ¬ C v ⊆ LocalIntegers v}
  have : Finite S := (mem_cofinite.mp hi).to_subtype
  have hs (v : S) : ∃ t : Finset (LocalField v.val),
      ∀ x : X, ∃ y : t, embedLocal v.val x.val - y.val ∈ LocalIntegers v.val := by
    let U : LocalField v.val → Set (LocalField v.val) :=
      fun z => {y | y-z ∈ LocalIntegers v.val}
    have ho (z) : IsOpen (U z) := (Valued.isOpen_valuationSubring (LocalField v.val)).preimage
      (continuous_id.sub continuous_const)
    have hu : C v.val ⊆ ⋃ z, U z := fun y _ => Set.mem_iUnion.mpr
      ⟨y,show y-y ∈ LocalIntegers v.val by rw [sub_self]; exact zero_mem _⟩
    obtain ⟨t,ht⟩ := (hc v.val).elim_finite_subcover U ho hu
    refine ⟨t,fun x => ?_⟩
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (ht (x.property v.val))
    exact ⟨⟨z,hz⟩,hxz⟩
  choose t ht using hs
  choose f hf using ht
  let label (x : X) (v : S) : t v := f v x
  have hx : (Set.univ : Set X).Finite := by
    apply Set.Finite.of_finite_fibers label (Set.toFinite _)
    rintro _ ⟨x,_,rfl⟩
    refine Set.Finite.of_injOn (f := fun y : X => y.val - x.val) ?_ ?_ hreg
    · intro y hy v
      rw [map_sub]
      by_cases hv : C v ⊆ LocalIntegers v
      · exact (LocalIntegers v).sub_mem (hv (y.property v)) (hv (x.property v))
      let w : S := ⟨v,hv⟩
      have he : f w y = f w x := congrFun (show label y = label x from hy.2) w
      have h₁ := hf w y
      rw [he] at h₁
      have h₂ := (LocalIntegers w.val).sub_mem h₁ (hf w x)
      rwa [sub_sub_sub_cancel_right] at h₂
    · exact fun _ _ _ _ he => Subtype.ext (sub_left_inj.mp he)
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hx)

section ScalarExtension
variable [Algebra F K] [Algebra F L]

def test (p : Reg n F) (x : MatGroup n K) := eval₂ (algebraMap F K) (entriesInv x) p

theorem map_test (p : Reg n F) (i : K →ₐ[F] L) (x : MatGroup n K) :
    i (test p x) = test p (Matrix.GeneralLinearGroup.map i.toRingHom x) := by
  have he : entriesInv (Matrix.GeneralLinearGroup.map i.toRingHom x) =
      i.toRingHom ∘ entriesInv x := by
    funext s
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  have hi : i.toRingHom.comp (algebraMap F K) = algebraMap F L :=
    RingHom.ext fun t => i.commutes t
  unfold test
  rw [he,← hi,← eval₂_comp_left]
  rfl

theorem sep_test (p : Reg n F) {u : MatGroup n (AlgebraicClosure F)} (hu : SepEntries u) :
    IsSeparable F (test p u) := by
  obtain ⟨x,hx⟩ := sep_lift u hu
  let E := separableClosure F (AlgebraicClosure F)
  change Matrix.GeneralLinearGroup.map E.val.toRingHom x = u at hx
  rw [← hx,← map_test]
  exact (test p x).property

end ScalarExtension

structure Tests (H : GroupModel F n) (ι : Type) where
  p : ι → Reg n F
  invariant : ∀ (K : Type) [Field K] [Algebra F K] (j : ι) (x y : MatGroup n K),
    y ∈ H.points K → test (p j) (x*y) = test (p j) x
  separate : ∀ x y : MatGroup n (AlgebraicClosure F), (∀ j, test (p j) x = test (p j) y) → x⁻¹*y ∈ H.geom

variable {ι : Type} (T : Tests H ι)

theorem Tests.rational {u : MatGroup n (AlgebraicClosure F)} (hu : Admissible H u) (j : ι) :
    test (T.p j) u ∈ Set.range (algebraMap F (AlgebraicClosure F)) := by
  apply fixed_sep (sep_test _ hu.1)
  intro g
  have he := T.invariant (AlgebraicClosure F) j u _ (hu.2.1 g)
  rw [mul_inv_cancel_left] at he
  exact (map_test (T.p j) g.toAlgHom u).trans he

def localValue (p : Reg n F) (v : ResearchSupport.Defs.Ramanujan.Place F) (b : MatGroup n (LocalField v)) :=
  eval₂ (embedLocal v) (entriesInv b⁻¹) p

theorem Tests.local_value (u : MatGroup n (AlgebraicClosure F)) {v : ResearchSupport.Defs.Ramanujan.Place F} {b : MatGroup n (LocalField v)}
    (hb : Chart H u v b) (j : ι) {x : F} (hx : algebraMap F (AlgebraicClosure F) x = test (T.p j) u) :
    embedLocal v x = localValue (T.p j) v b := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  obtain ⟨i,hi⟩ := hb
  let k := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  let B := Matrix.GeneralLinearGroup.map k.toRingHom b
  let U := Matrix.GeneralLinearGroup.map i.toRingHom u
  have h := T.invariant (AlgebraicClosure K) j B⁻¹ (B*U) hi
  rw [inv_mul_cancel_left] at h
  apply k.injective
  change k (algebraMap F K x) = k (test (T.p j) b⁻¹)
  rw [k.commutes,← i.commutes,hx,map_test,map_test,map_inv]
  exact h

theorem localValue_continuous (p : Reg n F) (v : ResearchSupport.Defs.Ramanujan.Place F) :
    Continuous (localValue p v) := by
  have he : Continuous (fun x : MatGroup n (LocalField v) => entriesInv x⁻¹) := by
    apply continuous_pi
    rintro ⟨b,i,j⟩
    cases b
    · change Continuous (fun x : MatGroup n (LocalField v) => ((x⁻¹)⁻¹).val i j)
      simp only [inv_inv]
      exact (show Continuous (fun x : MatGroup n (LocalField v) => x.val) from
        Units.continuous_val).matrix_elem i j
    · exact (show Continuous (fun x : MatGroup n (LocalField v) => (x⁻¹).val) from
        Units.continuous_coe_inv).matrix_elem i j
  have h := (MvPolynomial.continuous_eval (MvPolynomial.map (embedLocal v) p)).comp he
  have eq : localValue p v = fun b =>
      eval (entriesInv b⁻¹) (MvPolynomial.map (embedLocal v) p) :=
    funext fun _ => eval₂_eq_eval_map _ _ _
  rw [eq]
  exact h

theorem localValue_integral (hf : IntegralAway F) (p : Reg n F) :
    ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite, ∀ b ∈ integralGL (LocalIntegers v) n,
      localValue p v b ∈ LocalIntegers v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [hf a] with v hv b _
    rwa [localValue,eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hv hw b hb
    rw [localValue,eval₂_add]
    exact add_mem (hv b hb) (hw b hb)
  | mul_X p j hp =>
    filter_upwards [hp] with v hv b hb
    rw [localValue,eval₂_mul,eval₂_X]
    refine mul_mem (hv b hb) ?_
    unfold entriesInv
    rw [inv_inv]
    split
    · exact hb.2 _ _
    · exact hb.1 _ _

structure Bounds (H : GroupModel F n) where
  C : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Set (MatGroup n (LocalField v))
  compact : ∀ v, IsCompact (C v)
  integral : ∀ᶠ v in cofinite, C v ⊆ integralGL (LocalIntegers v) n
  normalize : ∀ u, Admissible H u → ∃ c : MatGroup n F,
    ∀ v, ∃ b ∈ C v, Chart H (base c * u) v b

theorem normalized (B : Bounds H) (u : MatGroup n (AlgebraicClosure F)) (hu : Admissible H u) :
    ∃ w : MatGroup n (AlgebraicClosure F), Admissible H w ∧ Same H u w ∧ ∀ v, ∃ b ∈ B.C v, Chart H w v b := by
  obtain ⟨c,hc⟩ := B.normalize _ hu
  refine ⟨base c*u,⟨sep_mul (base_sep c) hu.1,?_,?_⟩,⟨c⁻¹,?_⟩,hc⟩
  · intro g
    rw [map_mul,base_fixed,show (base c*u)⁻¹ * (base c*galMatrix g u) =
      u⁻¹*galMatrix g u by group]
    exact hu.2.1 g
  · intro v
    obtain ⟨b,_,hb⟩ := hc v
    exact ⟨b,hb⟩
  · rw [map_inv,show u⁻¹ * (base c)⁻¹ * (base c * u) = 1 by group]
    exact one_mem _

def values (B : Bounds H) (p : Reg n F) : Set F :=
  {x | ∀ v : ResearchSupport.Defs.Ramanujan.Place F, embedLocal v x ∈ localValue p v '' B.C v}

theorem finite_values (hreg : RegularFinite F) (hf : IntegralAway F)
    (B : Bounds H) (p : Reg n F) : (values B p).Finite := by
  apply scalar_finite hreg _ (fun v => (B.compact v).image (localValue_continuous p v))
  filter_upwards [B.integral,localValue_integral hf p] with v hv hw
  rintro _ ⟨b,hb,rfl⟩
  exact hw b (hv hb)

theorem Tests.key (B : Bounds H) (q : Classes H) :
    ∃ w : MatGroup n (AlgebraicClosure F), Same H (lift (rep q)) w ∧
      ∀ j, ∃ x : values B (T.p j), algebraMap F (AlgebraicClosure F) x.val = test (T.p j) w := by
  obtain ⟨w,hw,he,hc⟩ := normalized B _ (lift_admissible (rep q))
  refine ⟨w,he,fun j => ?_⟩
  obtain ⟨x,hx⟩ := T.rational hw j
  refine ⟨⟨x,?_⟩,hx⟩
  intro v
  obtain ⟨b,hb,hb'⟩ := hc v
  exact ⟨b,hb,(T.local_value w hb' j hx).symm⟩

include T in
theorem of_bounds [Finite ι] (hreg : RegularFinite F) (hf : IntegralAway F)
    (B : Bounds H) : Nonempty (PureInnerIndex H) := by
  apply index_iff.mpr
  choose w hw hf' using T.key B
  choose f h using hf'
  have (j : ι) : Finite (values B (T.p j)) := (finite_values hreg hf B _).to_subtype
  apply Finite.of_injective f
  intro x y he
  have hd : Same H (w x) (w y) := by
    refine ⟨1,?_⟩
    rw [map_one,mul_one]
    apply T.separate
    intro j
    rw [← h x,← h y,he]
  have hxy : Same H (lift (rep x)) (lift (rep y)) := (hw x).trans (hd.trans (hw y).symm)
  have heq : project (rep x) = project (rep y) := Quotient.sound hxy
  rwa [project_rep,project_rep] at heq

end InnerTransport.Pure
end

end InnerBounded

section InnerArithmetic

/-! Uniform scalar bounds for a family of compact local sets.
One specified place is allowed a variable scalar multiplier. -/
noncomputable section
open Filter GRSingle
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure.Scalar

variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

def curveEquiv (F : Type) [Field F] [Algebra k F] : ResearchSupport.Defs.Ramanujan.Place F ≃ AlgebraicCurve.Place k F where
  toFun v := Order.curve v k
  invFun w := ⟨w.toValuationSubring,inferInstance⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem lower (v : ResearchSupport.Defs.Ramanujan.Place F) (X : Set (LocalField v)) (hX : IsCompact X) :
    ∃ b : ℤ, (X ⊆ LocalIntegers v → b = 0) ∧ ∀ y : (LocalField v)ˣ,
      y.val ∈ X → 0 ≤ (Order.order v k y).toAdd + b := by
  by_cases hi : X ⊆ LocalIntegers v
  · exact ⟨0,fun _ => rfl,fun y hy => by
      rw [add_zero]; exact (Order.order_integral v k y).mpr (hi hy)⟩
  choose c hc using fun m : ℤ => Order.order_surjective v k (Multiplicative.ofAdd m)
  let U (m : ℤ) := {y : LocalField v | y * (c m).val ∈ LocalIntegers v}
  have ho (m) : IsOpen (U m) := (Valued.isOpen_valuationSubring (LocalField v)).preimage
    (continuous_id.mul continuous_const)
  have hu (y : (LocalField v)ˣ) (m) :
      y.val ∈ U m ↔ 0 ≤ (Order.order v k y).toAdd + m := by
    change Order.value v (y * c m).val ≤ 1 ↔ _
    rw [← Order.order_integral v k,map_mul,hc,toAdd_mul]
    rfl
  have hcover : X ⊆ ⋃ m, U m := by
    intro y _
    by_cases h : y = 0
    · refine Set.mem_iUnion.mpr ⟨0,?_⟩
      change y * _ ∈ LocalIntegers v
      rw [h,zero_mul]
      exact zero_mem _
    let z := Units.mk0 y h
    exact Set.mem_iUnion.mpr ⟨-(Order.order v k z).toAdd,(hu z _).mpr (by omega)⟩
  obtain ⟨s,hs⟩ := hX.elim_finite_subcover U ho hcover
  obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
  refine ⟨b,fun h => (hi h).elim,fun y hy => ?_⟩
  obtain ⟨m,hm,hym⟩ := Set.mem_iUnion₂.mp (hs hy)
  have hx := (hu y m).mp hym
  have hl : m ≤ b := hb hm
  omega

variable [AlgebraicCurve.IsCurveOver k F]

include k in
theorem almost : IntegralAway F := by
  intro x
  let e := curveEquiv k F
  have ht : {v | (e v).ord x ≠ 0}.Finite :=
    (GRSingle.Scalar.order_support (k := k) x).preimage e.injective.injOn
  filter_upwards [ht.eventually_cofinite_notMem] with v hv
  have h : (e v).ord x = 0 := not_not.mp hv
  change Order.value v (Order.emb v x) ≤ 1
  rw [Order.emb_value]
  exact (v.val.valuation_le_one_iff x).mpr ((e v).mem_toValuationSubring_of_ord_nonneg h.ge)

open AlgebraicCurve in
theorem rr_finite (hg : StichtenothGenusExists k F) (D : Divisor k F) :
    (LSpace D : Set F).Finite := by
  obtain ⟨⟨w⟩,_,γ,_,hγ⟩ := hg
  let m := |γ - Divisor.degree D| + 1
  let E := D + Finsupp.single w m
  have hm : 0 ≤ m := by unfold m; positivity
  have hle : D ≤ E := by
    intro v
    rw [show E = D + _ from rfl,Finsupp.add_apply]
    apply le_add_of_nonneg_right
    by_cases hv : v = w
    · rwa [hv,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hv]
  have hp : 0 < ell E := by
    have hmax := hγ.isMax E
    unfold E at hmax ⊢
    rw [map_add,Divisor.degree_single] at hmax
    have h₁ : m ≤ m * w.deg :=
      le_mul_of_one_le_right hm (by have := GRSingle.Scalar.deg_pos w; omega)
    have h₂ : γ - Divisor.degree D < m :=
      (le_abs_self _).trans_lt (by unfold m; omega)
    omega
  let : Module.Finite k (LSpace E) := Module.finite_of_finrank_pos hp
  let : Finite (LSpace E) := Module.finite_of_finite k
  apply (Set.finite_range (fun x : LSpace E => x.val)).subset
  exact fun x hx => ⟨⟨x,lSpace_mono hle hx⟩,rfl⟩

theorem windows (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (w : ResearchSupport.Defs.Ramanujan.Place F) (A : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Set (LocalField v))
    (hc : ∀ v, IsCompact (A v)) (hi : ∀ᶠ v in cofinite, A v ⊆ LocalIntegers v) :
    ∃ (b : ℤ) (W : ℕ → Set F), (∀ m, (W m).Finite) ∧
      ∀ x : F, x ≠ 0 → (∀ v, v ≠ w → embedLocal v x ∈ A v) →
      ∀ z : (LocalField w)ˣ, z.val * embedLocal w x ∈ A w →
        0 ≤ b + (Order.order w k z).toAdd ∧ x ∈ W (b + (Order.order w k z).toAdd).toNat := by
  let e := curveEquiv k F
  choose d hd hd' using fun v => lower k v (A v) (hc v)
  have hf : {v | d v ≠ 0}.Finite := (eventually_cofinite.mp hi).subset
    fun v hv h => hv (hd v h)
  have hf' : {q | d (e.symm q) ≠ 0}.Finite := hf.preimage e.symm.injective.injOn
  let D : AlgebraicCurve.Divisor k F := Finsupp.onFinset hf'.toFinset (d ∘ e.symm)
    (fun _ h => hf'.mem_toFinset.mpr h)
  have hD (v) : D (e v) = d v := by
    simp only [D,Finsupp.onFinset_apply,Function.comp_apply,e.symm_apply_apply]
  let b := |AlgebraicCurve.Divisor.degree D|
  let E (r : ℤ) := D + Finsupp.single (e w) r
  let W (m : ℕ) := (AlgebraicCurve.LSpace (E (m - b)) : Set F)
  refine ⟨b,W,fun m => rr_finite k hg _,?_⟩
  intro x hx haway z hz
  let r := (Order.order w k z).toAdd
  have he (q : AlgebraicCurve.Place k F) : -(E r) q ≤ q.ord x := by
    obtain ⟨v,rfl⟩ := e.surjective q
    unfold E
    rw [Finsupp.add_apply,hD]
    let a := Units.mk0 x hx
    by_cases hv : v = w
    · subst v
      rw [Finsupp.single_eq_same]
      have h := hd' w (z * Units.map (Order.emb w) a) hz
      rw [map_mul,toAdd_mul,Order.order_emb] at h
      change 0 ≤ r + (e w).ord x + d w at h
      omega
    rw [Finsupp.single_eq_of_ne (show e v ≠ e w from fun h => hv (e.injective h))]
    have h : 0 ≤ (Order.order v k (Units.map (Order.emb v) a)).toAdd + d v :=
      hd' v (Units.map (Order.emb v).toMonoidHom a) (haway v hv)
    rw [Order.order_emb v k a] at h
    change 0 ≤ (e v).ord x + d v at h
    omega
  have hb : 0 ≤ b + r := by
    obtain ⟨P,hP,hpd⟩ := AlgebraicCurve.HasPrincipalDivisors.exists_divisor (K := k) x hx
    have hlo := GRSingle.Scalar.nonnegative (E r + P) (fun v => by
      rw [Finsupp.add_apply,hP]; have := he v; omega)
    unfold E at hlo
    rw [map_add,map_add,AlgebraicCurve.Divisor.degree_single,hpd,add_zero] at hlo
    have h₀ : AlgebraicCurve.Divisor.degree D ≤ b := le_abs_self _
    by_cases hr : r ≤ 0
    · have h₁ : 1 ≤ ((e w).deg : ℤ) := by have := GRSingle.Scalar.deg_pos (e w); omega
      have h₂ := mul_le_mul_of_nonpos_left h₁ hr
      omega
    exact add_nonneg (abs_nonneg _) (le_of_not_ge hr)
  refine ⟨hb,?_⟩
  change x ∈ AlgebraicCurve.LSpace (E (((b + r).toNat : ℤ) - b))
  rw [Int.toNat_of_nonneg hb,add_sub_cancel_left]
  exact AlgebraicCurve.mem_lSpace_iff_ord.mpr (Or.inr he)

end InnerTransport.Pure.Scalar
end

/-! Dickson reduction of height inequalities to finitely many coordinates.
Unbounded weights are allowed. An admissible cocharacter can remove all
its positive weights at once, leaving the zero weights unchanged. -/
noncomputable section
open Field
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n} {ι D : Type}

theorem minimal_budgets [Finite ι] [AddGroup D] (b : ι → ℤ) (w : ι → D →+ ℤ) :
    ∃ S : Set (ι → ℕ), S.Finite ∧ ∀ d : D, ∃ m ∈ S, ∃ t : D, ∀ j,
      0 ≤ b j + w j d → 0 ≤ w j t ∧ (w j t = 0 → (b j + w j d).toNat = m j) := by
  let f : D → ι → ℕ := fun d i => (b i + w i d).toNat
  let S := {m | Minimal (· ∈ Set.range f) m}
  have hs : S.Finite := WellQuasiOrderedLE.finite_of_isAntichain
    (setOfPred_minimal_antichain (· ∈ Set.range f))
  refine ⟨S,hs,fun d => ?_⟩
  obtain ⟨m,hm,hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range f)).exists_le_minimal
    (Set.mem_range_self d)
  obtain ⟨r,hr⟩ := hmin.1
  refine ⟨m,hmin,d-r,fun j hj => ?_⟩
  have hle : (b j + w j r).toNat ≤ (b j + w j d).toNat := by
    have hl : m j ≤ f d j := hm j
    rw [← hr] at hl
    exact hl
  rw [← hr,map_sub]
  have hl := (Int.ofNat_le.mpr hle).trans_eq (Int.toNat_of_nonneg hj)
  change 0 ≤ w j d - w j r ∧ (w j d - w j r = 0 →
    (b j + w j d).toNat = (b j + w j r).toNat)
  omega

structure WeightedReduction (T : Tests H ι) (D : Type) [AddGroup D] where
  window : ι → ℕ → Set F
  finite : ∀ j m, (window j m).Finite
  budget : ι → ℤ
  weight : ι → D →+ ℤ
  reduce : ∀ u, Admissible H u → ∃ v, Admissible H v ∧ Same H u v ∧
    ∃ d, ∀ j x, algebraMap F (AlgebraicClosure F) x = test (T.p j) v → x ≠ 0 →
      0 ≤ budget j + weight j d ∧ x ∈ window j (budget j + weight j d).toNat
  specialize : ∀ u, Admissible H u → ∀ t : D,
    (∀ j, test (T.p j) u ≠ 0 → 0 ≤ weight j t) →
    ∃ v, Same H u v ∧ ∀ j, test (T.p j) v =
      if weight j t = 0 then test (T.p j) u else 0

variable [Finite ι] [AddGroup D] {T : Tests H ι}

theorem weighted_coordinates (R : WeightedReduction T D) :
    ∃ S : ι → Set (AlgebraicClosure F), (∀ j, (S j).Finite) ∧ ∀ u, Admissible H u →
      ∃ v, Same H u v ∧ ∀ j, test (T.p j) v ∈ S j := by
  obtain ⟨M,hM,hm⟩ := minimal_budgets R.budget R.weight
  let S (j : ι) := insert (0 : (AlgebraicClosure F)) (⋃ m ∈ M,
    algebraMap F (AlgebraicClosure F) '' R.window j (m j))
  have hS (j) : (S j).Finite :=
    (hM.biUnion fun _ _ => (R.finite _ _).image _).insert _
  refine ⟨S,hS,fun u hu => ?_⟩
  obtain ⟨v,hv,huv,d,hd⟩ := R.reduce u hu
  obtain ⟨m,hmm,t,ht⟩ := hm d
  have hpos (j) (hj : test (T.p j) v ≠ 0) : 0 ≤ R.budget j + R.weight j d := by
    obtain ⟨x,hx⟩ := T.rational hv j
    have hn : x ≠ 0 := by intro he; rw [← hx,he,map_zero] at hj; exact hj rfl
    exact (hd j x hx hn).1
  obtain ⟨z,hz,he⟩ := R.specialize v hv t fun j hj => (ht j (hpos j hj)).1
  refine ⟨z,huv.trans hz,fun j => ?_⟩
  rw [he]
  split
  · rename_i hzero
    by_cases h : test (T.p j) v = 0
    · rw [h]
      exact Set.mem_insert _ _
    obtain ⟨x,hx⟩ := T.rational hv j
    have hn : x ≠ 0 := by intro he; rw [← hx,he,map_zero] at h; exact h rfl
    have ha := (hd j x hx hn).2
    rw [(ht j (hpos j h)).2 hzero] at ha
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr
      ⟨m,hmm,x,ha,hx⟩)
  · exact Set.mem_insert _ _

theorem of_weighted (R : WeightedReduction T D) : Nonempty (PureInnerIndex H) := by
  apply index_iff.mpr
  obtain ⟨S,hS,h⟩ := weighted_coordinates R
  choose w hw hw' using fun q : Classes H => h _ (lift_admissible (rep q))
  have hs (j : ι) : Finite (S j) := (hS j).to_subtype
  let f : Classes H → (∀ j, S j) := fun q j => ⟨_,hw' q j⟩
  apply Finite.of_injective f
  intro x y he
  have hd : Same H (w x) (w y) := by
    refine ⟨1,?_⟩
    rw [map_one,mul_one]
    exact T.separate _ _ fun j => congrArg Subtype.val (congrFun he j)
  have hxy : Same H (lift (rep x)) (lift (rep y)) := (hw x).trans (hd.trans (hw y).symm)
  have heq : project (rep x) = project (rep y) := Quotient.sound hxy
  rwa [project_rep,project_rep] at heq

end InnerTransport.Pure
end

/-! Reduction to the geometry of one affine homogeneous space. -/
noncomputable section
open Field Filter GRSingle
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure.Reduction

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n} {ι : Type}

def IntegralCharts (H : GroupModel F n) : Prop :=
  ∀ u, Admissible H u → ∀ᶠ v in cofinite, ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b

theorem charts (hi : IntegralCharts H) (u : MatGroup n (AlgebraicClosure F)) (hu : Admissible H u) :
    ∃ b : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, MatGroup n (LocalField v), (∀ v, Chart H u v (b v)) ∧
    ∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) n := by
  let P (v : ResearchSupport.Defs.Ramanujan.Place F) := ∃ b ∈ integralGL (LocalIntegers v) n, Chart H u v b
  have h (v) : ∃ b, Chart H u v b ∧ (P v → b ∈ integralGL (LocalIntegers v) n) := by
    by_cases hv : P v
    · obtain ⟨b,hb,hc⟩ := hv
      exact ⟨b,hc,fun _ => hb⟩
    · obtain ⟨b,hb⟩ := hu.2.2 v
      exact ⟨b,hb,fun h => (hv h).elim⟩
  choose b hch hi' using h
  exact ⟨b,hch,(hi u hu).mono hi'⟩

theorem chart_shift (u : MatGroup n (AlgebraicClosure F)) (c : MatGroup n F) (v : ResearchSupport.Defs.Ramanujan.Place F)
    (b : MatGroup n (LocalField v)) (h : Chart H u v b) :
    Chart H (base c⁻¹ * u) v (b * atLocal v c) := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  obtain ⟨i,hi⟩ := h
  let k := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  have he : Matrix.GeneralLinearGroup.map i.toRingHom (base c) = base (atLocal v c) := by
    apply Units.ext
    ext r s
    exact (i.commutes (c.val r s)).trans (k.commutes (c.val r s)).symm
  refine ⟨i,?_⟩
  change base (b * atLocal v c) * Matrix.GeneralLinearGroup.map i.toRingHom (base c⁻¹ * u) ∈ _
  rw [map_mul,map_mul,map_inv,map_inv,he,← mul_assoc,mul_inv_cancel_right]
  exact hi

theorem shift (u : MatGroup n (AlgebraicClosure F)) (hu : Admissible H u) (c : MatGroup n F) :
    Admissible H (base c⁻¹ * u) ∧ Same H u (base c⁻¹ * u) := by
  refine ⟨⟨sep_mul (base_sep _) hu.1,?_,?_⟩,⟨c,?_⟩⟩
  · intro g
    rw [map_mul,base_fixed,show (base c⁻¹ * u)⁻¹ * (base c⁻¹ * galMatrix g u) =
      u⁻¹ * galMatrix g u by group]
    exact hu.2.1 g
  · intro v
    obtain ⟨b,hb⟩ := hu.2.2 v
    exact ⟨_,chart_shift _ _ _ _ hb⟩
  · rw [map_inv,show u⁻¹ * base c * ((base c)⁻¹ * u) = 1 by group]
    exact one_mem _

def weight (a : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun d := ∑ i, a i * d i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

def character (a : Fin n → ℤ) (t : Fin n → Fˣ) : Fˣ := ∏ i, t i ^ a i

structure AffineTests (H : GroupModel F n) (ι : Type) extends Tests H ι where
  exponent : ι → Fin n → ℤ
  homogeneous : ∀ (K : Type) [Field K] [Algebra F K] (j : ι) (t : Fin n → Fˣ)
    (x : MatGroup n K),
    test (p j) ((Matrix.GeneralLinearGroup.map (algebraMap F K) (torus t))⁻¹ * x) =
      algebraMap F K (character (exponent j) t).val * test (p j) x
  specialize : ∀ u, Admissible H u → ∀ t : Fin n → ℤ,
    (∀ j, test (p j) u ≠ 0 → 0 ≤ weight (exponent j) t) →
    ∃ v, Same H u v ∧ ∀ j, test (p j) v =
      if weight (exponent j) t = 0 then test (p j) u else 0

variable (T : AffineTests H ι) {k : Type} [Field k] [Finite k] [Algebra k F]

theorem AffineTests.local_homogeneous (v : ResearchSupport.Defs.Ramanujan.Place F) (j : ι) (b : MatGroup n (LocalField v))
    (t : Fin n → Fˣ) :
    localValue (T.p j) v (b * atLocal v (torus t)) =
      embedLocal v (character (T.exponent j) t).val * localValue (T.p j) v b := by
  let K := LocalField v
  let : Algebra F K := (embedLocal v).toAlgebra
  unfold localValue
  rw [mul_inv_rev]
  exact T.homogeneous K j t b⁻¹

theorem char_order (k : Type) [Field k] [Finite k] [Algebra k F] (v : ResearchSupport.Defs.Ramanujan.Place F)
    (a : Fin n → ℤ) (t : Fin n → Fˣ) :
    (Order.order v k (Units.map (Order.emb v) (character a t))).toAdd =
      weight a (fun i => (Order.curve v k).ord (t i).val) := by
  unfold character
  simp only [map_prod,map_zpow,toAdd_prod,toAdd_zpow,
    Order.order_emb,zsmul_eq_mul]
  rfl

variable [AlgebraicCurve.IsCurveOver k F]

include T in
theorem finite_index [Finite ι] (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v)))
    (hi : IntegralCharts H) :
    Nonempty (PureInnerIndex H) := by
  let w := (places k F).symm (Classical.choice hg.1)
  obtain ⟨C,hC⟩ := reduce hg hc w n
  let A (j : ι) (v : ResearchSupport.Defs.Ramanujan.Place F) := localValue (T.p j) v '' C.C v
  have hA (j v) : IsCompact (A j v) := (C.compact v).image (localValue_continuous _ _)
  have hI (j) : ∀ᶠ v in cofinite, A j v ⊆ LocalIntegers v := by
    filter_upwards [C.integral,localValue_integral (Scalar.almost k) (T.p j)] with v hv hw
    rintro _ ⟨b,hb,rfl⟩
    exact hw b (hv hb)
  choose budget W hW hbound using fun j => Scalar.windows k hg w (A j) (hA j) (hI j)
  apply of_weighted (T := T.toTests) (D := Fin n → ℤ)
  refine ⟨W,hW,budget,fun j => weight (T.exponent j),?_,T.specialize⟩
  intro u hu
  obtain ⟨b,hb,hb'⟩ := charts hi u hu
  obtain ⟨c,t,hct⟩ := hC b hb'
  let y := base c⁻¹ * u
  let b' (v : ResearchSupport.Defs.Ramanujan.Place F) := b v * atLocal v c
  have localChart (v) : Chart H y v (b' v) := chart_shift u c v _ (hb v)
  obtain ⟨hy,huy⟩ := shift u hu c
  refine ⟨y,hy,huy,fun i => (Order.curve w k).ord (t i).val,?_⟩
  intro j x hx hn
  have haway (v : ResearchSupport.Defs.Ramanujan.Place F) (hv : v ≠ w) : embedLocal v x ∈ A j v := by
    refine ⟨b' v,?_,(T.toTests.local_value y (localChart v) j hx).symm⟩
    have h := hct v
    rw [scaled,ite_eq_right hv,mul_one] at h
    exact h
  let z : (LocalField w)ˣ := Units.map (Order.emb w) (character (T.exponent j) t)
  have hz : z.val * embedLocal w x ∈ A j w := by
    refine ⟨b' w * atLocal w (torus t),?_,?_⟩
    · have h := hct w
      rw [scaled,ite_eq_left rfl] at h
      exact h
    rw [T.local_homogeneous,T.toTests.local_value y (localChart w) j hx]
    rfl
  have h := hbound j x hn haway z hz
  unfold z at h
  rw [char_order] at h
  exact h

end InnerTransport.Pure.Reduction
end

end InnerArithmetic

section InnerGeometry

/-!
The remaining representation criterion is over fields and polynomials.
There are no cocycles or adeles in its geometric hypotheses.
-/
noncomputable section
open Field GRSingle
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100
open scoped Classical

namespace InnerTransport.Pure.Reduction

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n} {I A : Type}

def Realizes (T : Tests H I) (u : MatGroup n (AlgebraicClosure F)) (x : I → F) : Prop :=
  ∀ j, algebraMap F (AlgebraicClosure F) (x j) = test (T.p j) u

def Locus (T : Tests H I) := {x | ∃ u, Realizes T u x}

def Orbit (T : Tests H I) (u : MatGroup n (AlgebraicClosure F)) :=
  {x | ∃ c : MatGroup n F, Realizes T (base c * u) x}

variable [Fintype I] [Fintype A]

structure Representation (T : Tests H I) (A : Type) [Fintype A] where
  exponent : I → Fin n → ℤ
  homogeneous : ∀ (K : Type) [Field K] [Algebra F K] (j : I) (t : Fin n → Fˣ)
    (x : MatGroup n K),
    test (T.p j) ((Matrix.GeneralLinearGroup.map (algebraMap F K) (torus t))⁻¹ * x) =
      algebraMap F K (character (exponent j) t).val * test (T.p j) x
  steps : Root.Steps F I A
  compatible : ∀ t : Fin n → ℤ, ∃ d : A → ℤ,
    steps.Compatible (fun j => weight (exponent j) t) d
  move : ∀ a s, ∃ c : MatGroup n F, ∀ u x,
    Realizes T u x → Realizes T (base c * u) (steps.step a s x)
  smooth : steps.Smooth (Locus T)

theorem char_pow (a d : Fin n → ℤ) (s : Fˣ) :
    character a (fun i => s ^ d i) = s ^ (weight a d) := by
  have h (S : Finset (Fin n)) :
      (∏ i ∈ S, (s ^ d i) ^ a i) = s ^ (∑ i ∈ S, a i * d i) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty,zpow_zero]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add,← zpow_mul,
        mul_comm (d i) (a i),ih]
  exact h Finset.univ

variable {T : Tests H I} (R : Representation T A)

theorem Representation.stable (u : MatGroup n (AlgebraicClosure F)) : R.steps.Stable (Orbit T u) := by
  rintro x ⟨c,hc⟩ a s
  obtain ⟨g,hg⟩ := R.move a s
  refine ⟨g*c,?_⟩
  rw [map_mul,mul_assoc]
  exact hg _ _ hc

open Root.Steps in
theorem Representation.curve (x : I → F) (hx : x ∈ Locus T) (t : Fin n → ℤ)
    (hp : ∀ j, x j ≠ 0 → 0 ≤ weight (R.exponent j) t) (s : F) (hs : s ≠ 0) :
    dilate (fun j => weight (R.exponent j) t) s x ∈ Locus T := by
  obtain ⟨u,hu⟩ := hx
  let z := Units.mk0 s hs
  let v (i) := z ^ t i
  refine ⟨(base (torus v))⁻¹ * u,fun j => ?_⟩
  unfold base
  rw [dilate,map_mul,hu,R.homogeneous (AlgebraicClosure F) j v u,mul_comm]
  by_cases hz : x j = 0
  · rw [← hu,hz,map_zero,mul_zero,mul_zero]
  have h := hp j hz
  unfold v
  rw [char_pow,Units.val_zpow_eq_zpow_val,← Int.toNat_of_nonneg h,zpow_natCast]
  rfl

open Root.Steps in
theorem Representation.limit [Infinite F] (u : MatGroup n (AlgebraicClosure F)) (hu : Admissible H u)
    (t : Fin n → ℤ) (hp : ∀ j, test (T.p j) u ≠ 0 → 0 ≤ weight (R.exponent j) t) :
    ∃ v, Same H u v ∧ ∀ j, test (T.p j) v =
      if weight (R.exponent j) t = 0 then test (T.p j) u else 0 := by
  choose x hx using fun j => T.rational hu j
  let w (j : I) := weight (R.exponent j) t
  let Y := Orbit T u
  have hx' : x ∈ Y := ⟨1,by rw [map_one,one_mul]; exact hx⟩
  have hpos (i) (hi : x i ≠ 0) : 0 ≤ w i := by
    apply hp i
    rw [← hx]
    exact (map_ne_zero _).mpr hi
  obtain ⟨d,hd⟩ := R.compatible t
  have hc (y) (hy : y ∈ Y) (h : ∀ i, y i ≠ 0 → 0 ≤ w i) (s : F) (hs : s ≠ 0) :
      dilate w s y ∈ Locus T := by
    obtain ⟨c,hc⟩ := hy
    exact R.curve y ⟨_,hc⟩ t h s hs
  obtain ⟨c,hc⟩ := R.steps.projection hd (R.steps.lift_of_smooth R.smooth)
    (R.stable u) hc hx' hpos
  refine ⟨base c*u,⟨c⁻¹,?_⟩,fun j => ?_⟩
  · rw [map_inv,show u⁻¹ * (base c)⁻¹ * (base c * u) = 1 by group]
    exact one_mem _
  rw [← hc,constant,← hx]
  split
  · rfl
  exact map_zero _

def Representation.affine [Infinite F] : AffineTests H I where
  toTests := T
  exponent := R.exponent
  homogeneous := R.homogeneous
  specialize := R.limit

def HasRepresentation (H : GroupModel F n) : Prop :=
  ∃ (I A : Type) (_i : Fintype I) (_a : Fintype A) (T : Tests H I), Nonempty (Representation T A)

variable {k : Type} [Field k] [Finite k] [Algebra k F] [AlgebraicCurve.IsCurveOver k F]

theorem of_representation [Infinite F] (hg : AlgebraicCurve.StichtenothGenusExists k F)
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v)))
    (hi : IntegralCharts H) (hr : HasRepresentation H) :
    Nonempty (PureInnerIndex H) := by
  obtain ⟨I,A,fi,fa,T,⟨R⟩⟩ := hr
  exact finite_index R.affine hg hc hi

end InnerTransport.Pure.Reduction
end

end InnerGeometry

section GRGeometric

/-! Descent of tangent equations and first-order solutions from any field extension.
There is no assumption of perfectness or density of rational points. -/
noncomputable section
open Polynomial
open scoped Classical

namespace GRSingle.Root.Descent

variable {F K I A : Type} [Field F] [Field K] [Algebra F K]

def extPoint (K : Type) [Field K] [Algebra F K] (x : I → F) :=
  fun i => algebraMap F K (x i)

theorem times (f : K →ₗ[F] F) (x : K) (a : F) :
    f (x * algebraMap F K a) = f x * a := by
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem line_first (P : MvPolynomial I K) (x v : I → K) (i : I) :
    (Root.restrict (P * MvPolynomial.X i) (line x v)).coeff 1 =
      MvPolynomial.eval x P * v i + (Root.restrict P (line x v)).coeff 1 * x i := by
  have he : Root.restrict (P * MvPolynomial.X i) (line x v) =
      Root.restrict P (line x v) * line x v i := by
    rw [Root.restrict,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    rfl
  have h₀ : (fun j => (line x v j).coeff 0) = x := by funext j; simp [line]
  have h₁ (j) : (line x v j).coeff 1 = v j := by simp [line]
  rw [he,sparse _ _ one_pos (by intros; omega),c_zero,h₀,h₁,
    show (line x v i).coeff 0 = x i from congrFun h₀ i]

theorem contract (f : K →ₗ[F] F) (P : MvPolynomial I K) :
    ∃ Q : MvPolynomial I F, (∀ x, f (MvPolynomial.eval (extPoint K x) P) =
      MvPolynomial.eval x Q) ∧ ∀ x v,
      f ((Root.restrict P (line (extPoint K x) (extPoint K v))).coeff 1) =
        (Root.restrict Q (line x v)).coeff 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨MvPolynomial.C (f c),fun x => ?_,fun x v => ?_⟩
    · rw [MvPolynomial.eval_C,MvPolynomial.eval_C]
    simp [Root.restrict]
  | add P Q hP hQ =>
    obtain ⟨P',hP,hP'⟩ := hP
    obtain ⟨Q',hQ,hQ'⟩ := hQ
    refine ⟨P'+Q',fun x => ?_,fun x v => ?_⟩
    · rw [map_add,map_add,hP,hQ,map_add]
    have hm {L : Type} [Field L] (A B : MvPolynomial I L) (p : I → Polynomial L) :
        Root.restrict (A+B) p = Root.restrict A p + Root.restrict B p := MvPolynomial.eval₂_add ..
    rw [hm,hm,coeff_add,coeff_add,map_add,hP',hQ']
  | mul_X P i hP =>
    obtain ⟨Q,hQ,hQ'⟩ := hP
    refine ⟨Q * MvPolynomial.X i,fun x => ?_,fun x v => ?_⟩
    · rw [map_mul,MvPolynomial.eval_X]
      change f (_ * algebraMap F K (x i)) = _
      rw [times,hQ,map_mul,MvPolynomial.eval_X]
    rw [line_first,map_add,line_first]
    change f (_ * algebraMap F K (v i)) + f (_ * algebraMap F K (x i)) = _
    rw [times,times,hQ,hQ']

theorem tangent {S : Set (I → K)} {x v : I → F}
    (h : Tangent (extPoint K ⁻¹' S) x v) : Tangent S (extPoint K x) (extPoint K v) := by
  intro P hP
  have hd (f : K →ₗ[F] F) :
      f (MvPolynomial.eval (extPoint K x) P) = 0 ∧
      f ((Root.restrict P (line (extPoint K x) (extPoint K v))).coeff 1) = 0 := by
    obtain ⟨Q,hQ,hQ'⟩ := contract f P
    rw [hQ,hQ']
    apply h Q
    intro y hy
    rw [← hQ,hP _ hy,map_zero]
  exact ⟨(Module.forall_dual_apply_eq_zero_iff F _).mp (fun f => (hd f).1),
    (Module.forall_dual_apply_eq_zero_iff F _).mp (fun f => (hd f).2)⟩

def extension (K : Type) [Field K] [Algebra F K] (R : Root.Steps F I A) :
    Root.Steps K I A where
  degree := R.degree
  C a m j i := algebraMap F K (R.C a m j i)

variable [Fintype I] [Fintype A]

omit [Fintype A] in
theorem piece (R : Root.Steps F I A) (a : A) (x : I → F) (j : I) :
    (extension K R).piece a 0 (extPoint K x) j = algebraMap F K (R.piece a 0 x j) := by
  simp only [Root.Steps.piece,extension,extPoint,map_sum,map_mul]

theorem smooth {S : Set (I → K)} {R : Root.Steps F I A}
    (hs : (extension K R).Smooth S) : R.Smooth (extPoint K ⁻¹' S) := by
  intro x v h
  obtain ⟨c,hc⟩ := hs _ _ (tangent h)
  obtain ⟨f,hf⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have he (u : F) : f (algebraMap F K u) = u := DFunLike.congr_fun hf u
  refine ⟨fun a => f (c a),fun j hj => ?_⟩
  have hz : extPoint K x j = 0 := by rw [extPoint,hj,map_zero]
  have hu := congrArg f (hc j hz)
  change f (algebraMap F K (v j)) = _ at hu
  rw [he,map_sum] at hu
  rw [hu]
  exact Finset.sum_congr rfl fun a _ => by rw [piece,times]

end GRSingle.Root.Descent
end

end GRGeometric

section InnerCurve

/-! The arithmetic assumptions follow from the function field presentation. -/
noncomputable section
open GRSingle
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100

namespace InnerTransport.Pure.Reduction

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

theorem of_function_field (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F]
    (hc : ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsCompact (LocalIntegers v : Set (LocalField v)))
    (hi : IntegralCharts H) (hr : HasRepresentation H) :
    Nonempty (PureInnerIndex H) := by
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  obtain ⟨v⟩ := Parameter.exists_place_of_coordinate k F t ht hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  have hg := genusFromParameter (Order.curve v k) t ht hf hs
  exact of_representation hg hc hi hr

end InnerTransport.Pure.Reduction
end

end InnerCurve

section InnerBridge

/-! Connect the polynomial orbit criterion to the verified local charts. -/
noncomputable section
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3Integral100

namespace InnerTransport.Pure.Reduction
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}

theorem charts_of_irreducible (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (h : ZIrreducible H.geom) : IntegralCharts H := by
  intro u hu
  exact InnerFormsIntegral100.integral_charts k h hu.1 hu.2.1

theorem of_model (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] (G : QuasiSplitModel F n) (h : HasRepresentation G.group) :
    Nonempty (PureInnerIndex G.group) :=
  of_function_field k (InnerFormsIntegral100.integers_compact k)
    (charts_of_irreducible k G.reductive.2.1) h

end InnerTransport.Pure.Reduction
end

end InnerBridge
