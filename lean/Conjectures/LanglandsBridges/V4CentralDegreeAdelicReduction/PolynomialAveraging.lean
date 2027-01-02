import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/PolynomialAveraging.lean 53bafd713e972ecd15ff26fe4b0103b2c90511abb02f50eaeb3587259df45b50
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section InterfacePI

noncomputable section
namespace PIIntegral100
open MvPolynomial
variable {K : Type} [Field K]
abbrev MatG (n : ℕ) (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin n) K
abbrev Slot (n : ℕ) := Bool × Fin n × Fin n

def coord {n : ℕ} (x : MatG n K) (i : Slot n) : K :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

def RegOn {X I : Type} (c : X → I → K) (f : X → K) : Prop :=
  ∃ p : MvPolynomial I K, ∀ x, f x = eval (c x) p

def PLift {G I : Type} [Group G] (c : G → I → K) : Prop :=
  ∀ (s : Finset (MvPolynomial I K)), ∃ P : MvPolynomial G K,
    eval (fun _ => 0) P = 0 ∧ eval (fun _ => 1) P = 1 ∧
    ∀ (f : G → K), f ∈ Submodule.span K ((fun p g => eval (c g) p) '' (s : Set _)) →
      ∀ h : G, eval (fun g => f (g*h)) P = eval f P

abbrev Blocks {ι : Type} (d : ι → ℕ) (K : Type) [Field K] := ∀ i, MatG (d i) K
abbrev BSlot {ι : Type} (d : ι → ℕ) := Σ i, Slot (d i)
def bcoord {ι : Type} {d : ι → ℕ} (x : Blocks d K) (i : BSlot d) := coord (x i.1) i.2

def Irred {G : Type} [Group G] {n : ℕ} (ρ : G →* MatG n K) : Prop :=
  ∀ W : Submodule K (Fin n → K), (∀ g : G, ∀ x ∈ W, (ρ g).val.mulVec x ∈ W) →
    W = ⊥ ∨ W = ⊤

end PIIntegral100
end

end InterfacePI

section BKDefs

noncomputable section
namespace PIIntegral100.BK
open MvPolynomial
variable {K : Type} [Field K] {ι : Type} {d : ι → ℕ} {G : Type} [Group G]

/-- A polynomial which detects a nonzero semi-invariant and is invariant for
the corresponding twisted action on a prescribed finite-dimensional family. -/
def HasInvariant (ρ : G →* Blocks d K) : Prop :=
  ∀ (χ : G → K) (D : Blocks d K → K), RegOn bcoord D → D 1 ≠ 0 →
    (∀ g x, D (x * ρ g) = χ g * D x) →
    ∀ s : Finset (MvPolynomial (BSlot d) K),
      ∃ P : MvPolynomial (Blocks d K) K, eval 0 P = 0 ∧ eval D P = 1 ∧
        ∀ f : Blocks d K → K,
          f ∈ Submodule.span K ((fun q x => eval (bcoord x) q) '' (s : Set _)) →
          ∀ g, eval (fun x => f (x * ρ g) / χ g) P = eval f P

end PIIntegral100.BK
end

end BKDefs

section BKMinorSpace

/-! Finite spaces of regular functions stable under right translation. -/

noncomputable section
namespace PIIntegral100.BK.Minor

open MvPolynomial Submodule
variable {K : Type} [Field K] {I S J : Type}

section Regular
variable {c : S → I → K} {f h : S → K}

theorem regConst (a : K) : RegOn c (fun _ => a) :=
  ⟨C a, fun _ => (eval_C _).symm⟩

theorem regVar (i : I) : RegOn c (fun x => c x i) :=
  ⟨X i, fun _ => (eval_X _).symm⟩

theorem regAdd (hf : RegOn c f) (hh : RegOn c h) :
    RegOn c (fun x => f x + h x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hh
  exact ⟨p + q, fun x => by simp only [map_add, hp, hq]⟩

theorem regMul (hf : RegOn c f) (hh : RegOn c h) :
    RegOn c (fun x => f x * h x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hh
  exact ⟨p * q, fun x => by simp only [map_mul, hp, hq]⟩

theorem regSum [Fintype J] {f : J → S → K} (hf : ∀ j, RegOn c (f j)) :
    RegOn c (fun x => ∑ j, f j x) := by
  choose p hp using hf
  exact ⟨∑ j, p j, fun x => by simp only [map_sum, hp]⟩

theorem regEval {r : S → J → K} (hr : ∀ j, RegOn c (fun x => r x j))
    (p : MvPolynomial J K) : RegOn c (fun x => eval (r x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (regConst (c := c) a)
  | add p q hp hq => simpa only [map_add] using regAdd hp hq
  | mul_X p j hp => simpa only [map_mul, eval_X] using regMul hp (hr j)

theorem regDet [Fintype J] [DecidableEq J] {A : S → Matrix J J K}
    (hA : ∀ i j, RegOn c (fun x => A x i j)) :
    RegOn c (fun x => (A x).det) := by
  choose p hp using hA
  refine ⟨(Matrix.of p).det, fun x => ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => hp i j x)

end Regular

variable {M : Type}

/-- A linear functional on a finite space which kills the common kernel
is a polynomial (in fact linear) in the given observations. -/
theorem observable {W : Submodule K (M → K)} (hW : W.FG)
    (L : I → (M → K) →ₗ[K] K) (U : (M → K) →ₗ[K] K)
    (hu : ∀ w ∈ W, (∀ i, L i w = 0) → U w = 0) :
    RegOn (fun w : W => fun i => L i w) (fun w : W => U w) := by
  let : Module.Finite K W := Module.Finite.iff_fg.mpr hW
  let l := fun i => (L i).comp W.subtype
  have ht : U.comp W.subtype ∈ span K (Set.range l) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro w hw
    exact hu w w.property fun i => (Submodule.mem_iInf _).mp hw i
  change RegOn (fun w : W => fun i => L i w) (fun w => (U.comp W.subtype) w)
  generalize U.comp W.subtype = T at ht ⊢
  induction ht using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact regVar (c := fun w : W => fun i => L i w) i
  | zero => exact regConst 0
  | add _ _ _ _ ih jh => exact regAdd ih jh
  | smul a _ _ ih => exact regMul (regConst a) ih

def point (x : M) : (M → K) →ₗ[K] K where
  toFun w := w x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Group M]

def right (x : M) : Module.End K (M → K) where
  toFun w y := w (y * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem right_apply (x : M) (w : M → K) (y : M) :
    right x w y = w (y * x) := rfl

theorem right_one (w : M → K) : right (1 : M) w = w := by
  funext y
  rw [right_apply, mul_one]

theorem right_const (x : M) (a : K) : right x (fun _ => a) = (fun _ => a) := rfl

theorem right_mul (x y : M) (w : M → K) : right (x*y) w = right x (right y w) := by
  funext z
  simp only [right_apply, mul_assoc]

structure Good (c : M → I → K) (W : Submodule K (M → K)) : Prop where
  fg : W.FG
  stable : ∀ w ∈ W, ∀ x : M, right x w ∈ W
  regular : ∀ w ∈ W, ∀ x : M, RegOn c (fun y => w (x*y))

variable {c : M → I → K} {W V : Submodule K (M → K)}

theorem Good.coeff (hw : Good c W) (L : (M → K) →ₗ[K] K) {u : M → K} (hu : u ∈ W) :
    RegOn c (fun x => L (right x u)) := by
  obtain ⟨p, hp⟩ := observable hw.fg point L (by
    intro w _ he
    have hz : w = 0 := funext he
    rw [hz, map_zero])
  obtain ⟨q, hq⟩ := regEval (r := fun y x => u (x*y)) (hw.regular u hu) p
  exact ⟨q, fun y => (hp ⟨right y u, hw.stable u hu y⟩).trans (hq y)⟩

theorem Good.sup (hw : Good c W) (hv : Good c V) : Good c (W ⊔ V) := by
  refine ⟨hw.fg.sup hv.fg, ?_, ?_⟩
  · intro w h x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hw.stable a ha x, _, hv.stable b hb x, rfl⟩
  · intro w h x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    exact regAdd (hw.regular a ha x) (hv.regular b hb x)

theorem Good.mul (hw : Good c W) (hv : Good c V) : Good c (W * V) := by
  refine ⟨hw.fg.mul hv.fg, ?_, ?_⟩
  · intro w h x
    refine Submodule.mul_induction_on (C := fun w => right x w ∈ W * V) h ?_ ?_
    · exact fun a ha b hb => Submodule.mul_mem_mul (hw.stable a ha x) (hv.stable b hb x)
    · exact fun _ _ ih jh => Submodule.add_mem _ ih jh
  · intro w h x
    refine Submodule.mul_induction_on (C := fun w => RegOn c (fun y => w (x*y))) h ?_ ?_
    · exact fun a ha b hb => regMul (hw.regular a ha x) (hv.regular b hb x)
    · exact fun _ _ ih jh => regAdd ih jh

theorem good_span [Finite J] (f : J → M → K)
    (h : ∀ i x, right x (f i) ∈ span K (Set.range f))
    (r : ∀ i x, RegOn c (fun y => f i (x*y))) : Good c (span K (Set.range f)) := by
  refine ⟨fg_span (Set.finite_range _), ?_, ?_⟩
  · intro w hw x
    induction hw using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨i, rfl⟩ := hu
      exact h i x
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih jh => exact Submodule.add_mem _ ih jh
    | smul a _ _ ih => exact Submodule.smul_mem _ a ih
  · intro w hw x
    induction hw using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨i, rfl⟩ := hu
      exact r i x
    | zero => exact regConst 0
    | add _ _ _ _ ih jh => exact regAdd ih jh
    | smul a _ _ ih => exact regMul (regConst a) ih

theorem good_constant (c : M → I → K) (a : K) :
    ∃ W, Good c W ∧ (fun _ => a) ∈ W := by
  let f := fun (_ : Unit) (_ : M) => a
  have hm : f () ∈ span K (Set.range f) := subset_span ⟨(), rfl⟩
  exact ⟨_, good_span f (fun _ _ => hm) (fun _ _ => regConst a), hm⟩

section Blocks
variable {ι : Type} {d : ι → ℕ}

theorem block_formula (i : ι) (s : Slot (d i)) :
    ∃ a b : Fin (d i) → Slot (d i), ∀ x y : Blocks d K,
      bcoord (x*y) ⟨i,s⟩ = ∑ k, bcoord x ⟨i,a k⟩ * bcoord y ⟨i,b k⟩ := by
  obtain ⟨t, r, j⟩ := s
  cases t with
  | false =>
    refine ⟨fun k => (false,k,j), fun k => (false,r,k), fun x y => ?_⟩
    simp only [bcoord, coord, Bool.false_eq_true, ite_false, Pi.mul_apply,
      mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  | true =>
    refine ⟨fun k => (true,r,k), fun k => (true,k,j), fun x y => ?_⟩
    simp only [bcoord, coord, ite_true, Pi.mul_apply, Units.val_mul, Matrix.mul_apply]

theorem good_variable (s : BSlot d) :
    ∃ W, Good (bcoord (K := K) (d := d)) W ∧ (fun x => bcoord x s) ∈ W := by
  obtain ⟨i, t⟩ := s
  let f := fun s : Slot (d i) => fun x : Blocks d K => bcoord x ⟨i,s⟩
  let W := span K (Set.range f)
  have hf (j) : f j ∈ W := subset_span ⟨j, rfl⟩
  refine ⟨W, good_span f ?_ ?_, hf t⟩
  · intro j y
    obtain ⟨a, b, h⟩ := block_formula (K := K) (d := d) i j
    have he : right y (f j) = ∑ k, (f (b k) y) • f (a k) := by
      funext x
      rw [Finset.sum_apply]
      exact (h x y).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [he]
    exact W.sum_mem fun k _ => W.smul_mem _ (hf _)
  · intro j x
    obtain ⟨a, b, h⟩ := block_formula (K := K) (d := d) i j
    have he : (fun y => f j (x*y)) = (fun y => ∑ k, f (a k) x * f (b k) y) := funext (h x)
    rw [he]
    exact regSum (f := fun k y => f (a k) x * f (b k) y)
      (fun k => regMul (regConst _) (regVar (c := bcoord) ⟨i,b k⟩))

theorem good_poly (p : MvPolynomial (BSlot d) K) :
    ∃ W, Good (bcoord (K := K) (d := d)) W ∧ (fun x => eval (bcoord x) p) ∈ W := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using good_constant (bcoord (d := d)) a
  | add p q hp hq =>
    obtain ⟨W, hw, hm⟩ := hp
    obtain ⟨V, hv, hn⟩ := hq
    simp only [map_add]
    exact ⟨_, hw.sup hv, Submodule.mem_sup.mpr ⟨_, hm, _, hn, rfl⟩⟩
  | mul_X p s hp =>
    obtain ⟨W, hw, hm⟩ := hp
    obtain ⟨V, hv, hn⟩ := good_variable (K := K) s
    simp only [map_mul, eval_X]
    exact ⟨_, hw.mul hv, Submodule.mul_mem_mul hm hn⟩

theorem good_family (s : Finset (MvPolynomial (BSlot d) K)) :
    ∃ W, Good (bcoord (K := K) (d := d)) W ∧ (1 : Blocks d K → K) ∈ W ∧
      ∀ p ∈ s, (fun x => eval (bcoord x) p) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨W, hw, h⟩ := good_constant (bcoord (K := K) (d := d)) 1
    exact ⟨W, hw, h, by simp⟩
  | insert p s _ ih =>
    obtain ⟨W, hw, h1, hm⟩ := ih
    obtain ⟨V, hv, hn⟩ := good_poly p
    refine ⟨W ⊔ V, hw.sup hv, (le_sup_left : W ≤ W ⊔ V) h1, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (le_sup_right : V ≤ W ⊔ V) hn
    · exact (le_sup_left : W ≤ W ⊔ V) (hm q hq)

end Blocks
end PIIntegral100.BK.Minor
end

end BKMinorSpace

section BKMinorDet

/-! The determinant of the translates of a relation basis with one extra column. -/

noncomputable section
namespace PIIntegral100.BK.Minor

open Submodule
variable {K : Type} [Field K] {M : Type} [Group M] {N : Type} [Fintype N] [DecidableEq N]

def columnDet (A : Matrix N N K) (j : N) : (N → K) →ₗ[K] K where
  toFun v := (A.updateCol j v).det
  map_add' := Matrix.det_updateCol_add A j
  map_smul' := Matrix.det_updateCol_smul A j

variable {J : Submodule K (M → K)} (b : Module.Basis N K J)
  (L : Option N → (M → K) →ₗ[K] K)

/-- A regular matrix. Column none is free, the other columns come from the relation basis. -/
def frame (u : M → K) (x : M) : Matrix (Option N) (Option N) K :=
  Matrix.of fun i j => L i (right x (Option.elim' u (fun k => (b k).val) j))

def minorMap : (M → K) →ₗ[K] (M → K) :=
  LinearMap.pi fun x => (columnDet (frame b L 0 x) none).comp
    (LinearMap.pi fun i => (L i).comp (right x))

theorem minor_apply (u : M → K) (x : M) : minorMap b L u x = (frame b L u x).det := by
  change ((frame b L 0 x).updateCol none (fun i => L i (right x u))).det = _
  apply congrArg Matrix.det
  ext i j
  cases j with
  | none => rw [Matrix.updateCol_self]; rfl
  | some j => rw [Matrix.updateCol_ne (by simp)]; rfl

theorem minor_vanish {u : M → K} (hu : u ∈ J) : minorMap b L u = 0 := by
  have h : (minorMap b L).comp J.subtype = 0 := by
    apply b.ext
    intro j
    funext x
    change minorMap b L (b j).val x = 0
    rw [minor_apply]
    exact Matrix.det_zero_of_column_eq (i := none) (j := some j) (by simp) (fun _ => rfl)
  exact DFunLike.congr_fun h ⟨u,hu⟩

theorem minor_reg {I : Type} {c : M → I → K} {W : Submodule K (M → K)}
    (hw : Good c W) (hj : J ≤ W) {u : M → K} (hu : u ∈ W) :
    RegOn c (minorMap b L u) := by
  rw [show minorMap b L u = fun x => (frame b L u x).det from funext (minor_apply b L u)]
  apply regDet (A := frame b L u)
  intro i j
  cases j with
  | none => exact hw.coeff (L i) hu
  | some j => exact hw.coeff (L i) (hj (b j).property)

theorem normalize (h1 : (1 : M → K) ∉ J) :
    ∃ L : Option N → (M → K) →ₗ[K] K, minorMap b L 1 1 = 1 := by
  let l := Option.elim' (0 : J →ₗ[K] K) b.coord
  choose L hL hL1 using fun i : Option N =>
    (l i).exists_extend_of_notMem h1 (if i = none then 1 else 0)
  have hl (i : Option N) (j : N) : L i (b j).val = l i (b j) :=
    DFunLike.congr_fun (hL i) (b j)
  have hA : frame b L 1 1 = 1 := by
    ext i j
    rw [Matrix.one_apply]
    cases j with
    | none =>
      change L i (right 1 1) = _
      rw [right_one, hL1]
    | some j =>
      change L i (right 1 (b j).val) = _
      rw [right_one, hl]
      cases i with
      | none => simp [l]
      | some i =>
        change b.coord i (b j) = _
        rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
        simp [eq_comm]
  exact ⟨L, by rw [minor_apply, hA, Matrix.det_one]⟩

def weight (y : M) (hy : ∀ u ∈ J, right y u ∈ J) :
    Matrix (Option N) (Option N) K :=
  Matrix.of fun i j => Option.elim' (Option.elim' 1 (fun _ => 0) i)
    (fun k => Option.elim' 0
      (fun t => b.repr ⟨right y (b k).val, hy _ (b k).property⟩ t) i) j

omit [DecidableEq N] in
theorem frame_mul (u : M → K) (x y : M) (hy : ∀ w ∈ J, right y w ∈ J) :
    frame b L u (x*y) = frame b L (right y u) x * weight b y hy := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases j with
  | none => simp [frame, weight, right_mul]
  | some j =>
    let v : J := ⟨right y (b j).val, hy _ (b j).property⟩
    have he := congrArg ((L i).comp ((right x).comp J.subtype)) (b.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] at he
    simp only [frame, weight, Matrix.of_apply, Option.elim'_some, Option.elim'_none,
      mul_zero, zero_add, right_mul]
    exact he.symm.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

theorem minor_mul (u : M → K) (x y : M) (hy : ∀ w ∈ J, right y w ∈ J) :
    minorMap b L u (x*y) = (weight b y hy).det * minorMap b L (right y u) x := by
  rw [minor_apply, minor_apply, frame_mul b L u x y hy, Matrix.det_mul, mul_comm]

variable {I : Type} {c : M → I → K} {W : Submodule K (M → K)}
variable {G : Type} [Group G]

def restrict (ρ : G →* M) : (M → K) →ₗ[K] (G → K) where
  toFun w g := w (ρ g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map kills the kernel of restriction, and is equivariant up to the determinant
of right translation on that kernel. -/
theorem plucker (hw : Good c W) (ρ : G →* M) :
    ∃ (D : (M → K) →ₗ[K] (M → K)) (χ : G → K),
      D 1 1 = 1 ∧
      (∀ u ∈ W, (∀ g, u (ρ g) = 0) → D u = 0) ∧
      (∀ u ∈ W, RegOn c (D u)) ∧
      ∀ g u x, D u (x * ρ g) = χ g * D (right (ρ g) u) x := by
  let J := W ⊓ LinearMap.ker (restrict ρ)
  have hj : J ≤ W := inf_le_left
  let : Module.Finite K J := Module.Finite.iff_fg.mpr (hw.fg.of_le hj)
  let b := Module.finBasis K J
  have h1 : (1 : M → K) ∉ J := by
    intro h
    exact (one_ne_zero : (1 : K) ≠ 0) (congrFun (LinearMap.mem_ker.mp h.2) 1)
  have hy (g : G) : ∀ u ∈ J, right (ρ g) u ∈ J := by
    intro u hu
    refine ⟨hw.stable u hu.1 _, LinearMap.mem_ker.mpr ?_⟩
    funext t
    change u (ρ t * ρ g) = 0
    rw [← map_mul]
    exact congrFun (LinearMap.mem_ker.mp hu.2) (t*g)
  obtain ⟨L, hL⟩ := normalize b h1
  refine ⟨minorMap b L, fun g => (weight b (ρ g) (hy g)).det, hL, ?_, ?_, ?_⟩
  · exact fun u hu hz => minor_vanish b L ⟨hu, LinearMap.mem_ker.mpr (funext hz)⟩
  · exact fun u hu => minor_reg b L hw hj hu
  · exact fun g u x => minor_mul b L u x _ (hy g)

end PIIntegral100.BK.Minor
end

end BKMinorDet

section BKMinor

/-! Transfer the twisted invariant of a nonvanishing determinant to functions on G. -/

noncomputable section
namespace PIIntegral100.BK

open MvPolynomial
variable {K : Type} [Field K] {M I G : Type} [Group G]
namespace Minor

theorem cover {c : M → I → K} {W : Submodule K (M → K)}
    (hw : W.FG) (D : (M → K) →ₗ[K] (M → K)) (hr : ∀ u ∈ W, RegOn c (D u)) :
    ∃ s : Finset (MvPolynomial I K), ∀ u ∈ W,
      D u ∈ Submodule.span K ((fun q x => eval (c x) q) '' (s : Set _)) := by
  classical
  let : Module.Finite K W := Module.Finite.iff_fg.mpr hw
  let b := Module.finBasis K W
  choose p hp using fun j => hr _ (b j).property
  refine ⟨Finset.univ.image p, ?_⟩
  intro u hu
  let v : W := ⟨u,hu⟩
  change (D.comp W.subtype) v ∈ _
  rw [← b.sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨p j, Finset.mem_image_of_mem p (Finset.mem_univ j), (funext (hp j)).symm⟩)

variable [Group M]

theorem descend {W : Submodule K (M → K)} (hw : W.FG) (ρ : G →* M)
    (D : (M → K) →ₗ[K] (M → K))
    (hk : ∀ u ∈ W, (∀ g, u (ρ g) = 0) → D u = 0)
    (P : MvPolynomial M K) :
    ∃ Q : MvPolynomial G K, ∀ u ∈ W, eval (restrict ρ u) Q = eval (D u) P := by
  have h (x : M) : RegOn (fun u : W => restrict ρ u) (fun u => D u x) := by
    refine observable hw (fun g => point (ρ g)) ((point x).comp D) ?_
    intro u hu hz
    exact congrFun (hk u hu hz) x
  obtain ⟨Q, hQ⟩ := regEval (r := fun u : W => D u) h P
  exact ⟨Q, fun u hu => (hQ ⟨u,hu⟩).symm⟩

end Minor

open Minor

/-- For arbitrary block projections, the twisted invariant property on the ambient
product gives invariant polynomial functionals on the restricted coordinate ring. -/
theorem plift {ι : Type} {d : ι → ℕ} (ρ : G →* Blocks d K) (hinv : HasInvariant ρ) :
    PLift (fun g => bcoord (ρ g)) := by
  intro s
  obtain ⟨W, hw, h1, hs⟩ := good_family s
  obtain ⟨D, χ, hd, hk, hr, hc⟩ := plucker hw ρ
  have hχ (g : G) (x : Blocks d K) : D 1 (x * ρ g) = χ g * D 1 x := hc g 1 x
  have hne (g : G) : χ g ≠ 0 := by
    intro h
    have he := hχ g (ρ g)⁻¹
    rw [inv_mul_cancel, hd, h, zero_mul] at he
    exact one_ne_zero he
  obtain ⟨t, ht⟩ := cover hw.fg D hr
  obtain ⟨P, hp0, hp1, hp⟩ := hinv χ (D 1) (hr 1 h1) (by rw [hd]; exact one_ne_zero) hχ t
  obtain ⟨Q, hQ⟩ := descend hw.fg ρ D hk P
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact (hQ 0 W.zero_mem).trans (by rw [map_zero, hp0])
  · exact (hQ 1 h1).trans hp1
  · have hsub : Submodule.span K
        ((fun p g => eval (bcoord (ρ g)) p) '' (s : Set _)) ≤ W.map (Minor.restrict ρ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨_, hs p hp, rfl⟩
    intro f hf g
    obtain ⟨u,hu,rfl⟩ := hsub hf
    have he : (fun t => Minor.restrict ρ u (t*g)) = Minor.restrict ρ (right (ρ g) u) := by
      funext t
      change u (ρ (t*g)) = u (ρ t * ρ g)
      rw [map_mul]
    have he' : D (right (ρ g) u) = fun x => D u (x * ρ g) / χ g := by
      funext x
      apply (eq_div_iff (hne g)).mpr
      rw [hc, mul_comm]
    rw [he, hQ _ (hw.stable u hu _), hQ u hu, he']
    exact hp (D u) (ht u hu) g

end PIIntegral100.BK
end

end BKMinor

section BKStepFamily

/-! Uniform finite spans of regular functions, with arbitrary auxiliary parameters. -/

noncomputable section
namespace PIIntegral100.BK
open MvPolynomial
open scoped Classical Pointwise
variable {K : Type} [Field K] {A Y J I L : Type} [Monoid J]

def tests (c : Y → I → K) : MvPolynomial I K →* (Y → K) where
  toFun q y := eval (c y) q
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def packet (b : J →* (Y → K)) (s : Finset J) : Submodule K (Y → K) :=
  Submodule.span K (b '' (s : Set J))

def Bdd (b : J →* (Y → K)) (F : A → Y → K) : Prop :=
  ∃ s : Finset J, ∀ a, F a ∈ packet b s

variable {b : J →* (Y → K)} {F H : A → Y → K}

lemma packet_mono {s t : Finset J} (h : s ⊆ t) : packet b s ≤ packet b t :=
  Submodule.span_mono (Set.image_mono h)

lemma packet_mem {s : Finset J} (j : J) (hj : j ∈ s) : b j ∈ packet b s :=
  Submodule.subset_span ⟨j,hj,rfl⟩

lemma Bdd.basic (b : J →* (Y → K)) (j : J) : Bdd b (fun _ : A => b j) :=
  ⟨{j},fun _ => packet_mem j (Finset.mem_singleton_self _)⟩

lemma Bdd.const (b : J →* (Y → K)) (u : A → K) :
    Bdd b (fun a _ => u a) := by
  refine ⟨{1},fun a => ?_⟩
  have h := (packet b {1}).smul_mem (u a) (packet_mem 1 (Finset.mem_singleton_self _))
  have e : u a • (1 : Y → K) = fun _ => u a := funext fun _ => mul_one _
  rwa [map_one, e] at h

lemma Bdd.coord (c : Y → I → K) (i : I) :
    Bdd (tests c) (fun (_ : A) y => c y i) := by
  have e : tests c (X i) = fun y => c y i := funext fun _ => eval_X _
  rw [← e]
  exact Bdd.basic _ _

lemma Bdd.add (hF : Bdd b F) (hH : Bdd b H) :
    Bdd b (fun a y => F a y + H a y) := by
  obtain ⟨s,hs⟩ := hF
  obtain ⟨t,ht⟩ := hH
  refine ⟨s ∪ t,fun a => ?_⟩
  exact (packet b _).add_mem
    (packet_mono Finset.subset_union_left (hs a)) (packet_mono Finset.subset_union_right (ht a))

lemma Bdd.mul (hF : Bdd b F) (hH : Bdd b H) :
    Bdd b (fun a y => F a y * H a y) := by
  obtain ⟨s,hs⟩ := hF
  obtain ⟨t,ht⟩ := hH
  have h : packet b s * packet b t ≤ packet b (s * t) := by
    unfold packet
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨i*j, Finset.mul_mem_mul hi hj, map_mul b i j⟩
  exact ⟨s * t,fun a => h (Submodule.mul_mem_mul (hs a) (ht a))⟩

lemma Bdd.sum {U : Type} (s : Finset U) (f : U → A → Y → K)
    (h : ∀ u, Bdd b (f u)) : Bdd b (fun a y => ∑ u ∈ s, f u a y) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const b (fun _ : A => (0 : K))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Bdd.poly (z : A → Y → I → K) (hz : ∀ i, Bdd b (fun a y => z a y i))
    (q : MvPolynomial I K) : Bdd b (fun a y => eval (z a y) q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact Bdd.const _ _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (hz i)

lemma Bdd.family {X : Type} (c : X → I → K) (s : Finset (MvPolynomial I K))
    (f : A → X → K) (hf : ∀ a, f a ∈ packet (tests c) s)
    (z : A → Y → X) (hz : ∀ i, Bdd b (fun a y => c (z a y) i)) :
    Bdd b (fun a y => f a (z a y)) := by
  choose t ht using (fun q => Bdd.poly (fun a y => c (z a y)) hz q)
  let U := packet b (s.biUnion t)
  refine ⟨s.biUnion t,fun a => ?_⟩
  have aux (g : X → K) (hg : g ∈ packet (tests c) s) : (fun y => g (z a y)) ∈ U := by
    unfold packet at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q,hq,rfl⟩ := hg
      exact packet_mono (Finset.subset_biUnion_of_mem t hq) (ht q a)
    | zero => exact U.zero_mem
    | add _ _ _ _ h₁ h₂ => exact U.add_mem h₁ h₂
    | smul r _ _ h => exact U.smul_mem r h
  exact aux _ (hf a)

lemma packet_reg {c : Y → I → K} {s : Finset (MvPolynomial I K)} {f : Y → K}
    (hf : f ∈ packet (tests c) s) : RegOn c f := by
  unfold packet at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨q,_,rfl⟩ := h
    exact ⟨q,fun _ => rfl⟩
  | zero => exact ⟨0,fun _ => (map_zero _).symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q, fun y => by rw [map_add, Pi.add_apply, hp, hq]⟩
  | smul r f _ hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨C r*p, fun y => by rw [map_mul,eval_C,Pi.smul_apply,smul_eq_mul,hp]⟩

variable {ι : Type} {d : ι → ℕ}

def BMat (b : J →* (Y → K)) (z : A → Y → Blocks d K) : Prop :=
  ∀ i, Bdd b (fun a y => bcoord (z a y) i)

lemma BMat.const (b : J →* (Y → K)) (z : A → Blocks d K) :
    BMat b (fun a _ => z a) := fun i => Bdd.const b (fun a => bcoord (z a) i)

lemma BMat.mul {x z : A → Y → Blocks d K} (hx : BMat b x) (hz : BMat b z) :
    BMat b (fun a y => x a y * z a y) := by
  rintro ⟨i,u,j,k⟩
  cases u
  · change Bdd b (fun a y => ((x a y i * z a y i)⁻¹).val j k)
    simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact Bdd.sum Finset.univ
      (fun l a y => ((z a y i)⁻¹).val j l * ((x a y i)⁻¹).val l k)
      (fun l => (hz ⟨i,false,j,l⟩).mul (hx ⟨i,false,l,k⟩))
  · change Bdd b (fun a y => (x a y i * z a y i).val j k)
    simp only [Units.val_mul, Matrix.mul_apply]
    exact Bdd.sum Finset.univ
      (fun l a y => (x a y i).val j l * (z a y i).val l k)
      (fun l => (hx ⟨i,true,j,l⟩).mul (hz ⟨i,true,l,k⟩))

lemma BMat.single [DecidableEq ι] (i : ι) (S : Subgroup (MatG (d i) K)) :
    BMat (tests (fun s : S => coord s.val))
      (fun (_ : A) (s : S) => (Pi.mulSingle i s.val : Blocks d K)) := by
  rintro ⟨j,l⟩
  by_cases he : j = i
  · subst j
    simp only [bcoord,Pi.mulSingle_eq_same]
    exact Bdd.coord _ _
  · simp only [bcoord,Pi.mulSingle_eq_of_ne he]
    exact Bdd.const _ _

end PIIntegral100.BK
end

end BKStepFamily

section SAInLift

/-!
An equivariant retraction from invertible matrices onto the determinant-one subgroup.
Dividing the first row by the determinant commutes with every right translation
by this subgroup, also in characteristics dividing the matrix size. Clearing
the resulting denominators extends each regular function to a matrix polynomial.
-/

noncomputable section
namespace PIIntegral100.SA
open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

abbrev Entry (n : ℕ) := Fin n × Fin n
abbrev MatPoly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Entry n) K

def entries (g : MatG n K) : Entry n → K := fun ij => g.val ij.1 ij.2

def detPoly (n : ℕ) (K : Type) [Field K] : MatPoly n K :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) K).det

lemma eval_detPoly (g : MatG n K) :
    eval (entries g) (detPoly n K) = g.val.det := by
  rw [detPoly, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.mvPolynomialX_mapMatrix_eval g.val)

private def stretch (n : ℕ) (u : Kˣ) : MatG (n+1) K :=
  ⟨Matrix.diagonal (fun i => if i = 0 then u.val else 1),
    Matrix.diagonal (fun i => if i = 0 then (u⁻¹).val else 1),
    by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i
      split_ifs <;> simp,
    by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
      funext i
      split_ifs <;> simp⟩

private lemma stretch_det (n : ℕ) (u : Kˣ) :
    (stretch n u).val.det = u.val := by
  simp [stretch, Matrix.det_diagonal]

private lemma det_smul_inv (g : MatG n K) :
    g.val.det • (g⁻¹).val = g.val.adjugate := by
  calc
    _ = (g.val.det • (1 : Matrix (Fin n) (Fin n) K)) * (g⁻¹).val := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    _ = _ := by
      rw [← Matrix.adjugate_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private lemma eval_adjugate (g : MatG n K) (i j : Fin n) :
    eval (entries g) ((Matrix.mvPolynomialX (Fin n) (Fin n) K).adjugate i j) =
      g.val.det * (g⁻¹).val i j := by
  change ((eval (entries g)).mapMatrix
    (Matrix.mvPolynomialX (Fin n) (Fin n) K).adjugate) i j = _
  rw [RingHom.map_adjugate]
  have h : (eval (entries g)).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) K) =
      g.val := Matrix.mvPolynomialX_mapMatrix_eval _
  rw [h, ← det_smul_inv, Matrix.smul_apply, smul_eq_mul]

variable (S : Subgroup (MatG (n+1) K))
  (hS : ∀ g : MatG (n+1) K, g ∈ S ↔ g.val.det = 1)

/-- Scale the initial row by the inverse determinant. -/
def retractSL (g : MatG (n+1) K) : S :=
  ⟨stretch n (Matrix.GeneralLinearGroup.det g)⁻¹ * g, by
    rw [hS, Units.val_mul, Matrix.det_mul, stretch_det]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)⟩

lemma retractSL_mul (g : MatG (n+1) K) (h : S) :
    retractSL S hS (g * h.val) = retractSL S hS g * h := by
  have hd : Matrix.GeneralLinearGroup.det h.val = 1 :=
    Units.ext ((hS _).mp h.property)
  apply Subtype.ext
  change stretch n (Matrix.GeneralLinearGroup.det (g * h.val))⁻¹ * (g * h.val) =
    (stretch n (Matrix.GeneralLinearGroup.det g)⁻¹ * g) * h.val
  rw [map_mul, hd, mul_one, mul_assoc]

lemma cleared_slot (s : Slot (n+1)) :
    ∃ q : MatPoly (n+1) K, ∀ g : MatG (n+1) K,
      eval (entries g) q = g.val.det * coord (retractSL S hS g).val s := by
  rcases s with ⟨b, i, j⟩
  cases b
  · refine ⟨(Matrix.mvPolynomialX (Fin (n+1)) (Fin (n+1)) K).adjugate i j *
        (if j = 0 then detPoly (n+1) K else 1), fun g => ?_⟩
    rw [map_mul, eval_adjugate]
    change _ = g.val.det *
      ((stretch n (Matrix.GeneralLinearGroup.det g)⁻¹ * g)⁻¹).val i j
    rw [mul_inv_rev, Units.val_mul]
    change _ = g.val.det * ((g⁻¹).val *
      Matrix.diagonal (fun l : Fin (n+1) => if l = 0 then g.val.det else 1)) i j
    rw [Matrix.mul_diagonal, mul_assoc]
    split_ifs <;> simp [eval_detPoly]
  · refine ⟨(if i = 0 then 1 else detPoly (n+1) K) * X (i,j), fun g => ?_⟩
    rw [map_mul, eval_X]
    change _ * g.val i j = g.val.det *
      ((stretch n (Matrix.GeneralLinearGroup.det g)⁻¹).val * g.val) i j
    change _ = g.val.det * (Matrix.diagonal
      (fun l : Fin (n+1) =>
        if l = 0 then ((Matrix.GeneralLinearGroup.det g)⁻¹).val else 1) * g.val) i j
    rw [Matrix.diagonal_mul, ← mul_assoc]
    split_ifs
    · rw [map_one, show g.val.det * ((Matrix.GeneralLinearGroup.det g)⁻¹).val = 1
        from Units.mul_inv (Matrix.GeneralLinearGroup.det g)]
    · rw [eval_detPoly, mul_one]

/-- A function extends to the matrix space after multiplying by a power of det. -/
def Extends (a : MatG n K → K) (e : ℕ) : Prop :=
  ∃ q : MatPoly n K, ∀ g : MatG n K, eval (entries g) q = g.val.det ^ e * a g

lemma Extends.mono {a : MatG n K → K} {e e' : ℕ} (ha : Extends a e) (le : e ≤ e') :
    Extends a e' := by
  obtain ⟨q, hq⟩ := ha
  refine ⟨detPoly n K ^ (e' - e) * q, fun g => ?_⟩
  rw [map_mul, map_pow, eval_detPoly, hq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel le]

lemma extends_poly (p : MvPolynomial (Slot (n+1)) K) :
    ∃ e, Extends (fun g => eval (coord (retractSL S hS g).val) p) e := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨0, C x, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    obtain ⟨u, hu⟩ := ha.mono (le_max_left a b)
    obtain ⟨v, hv⟩ := hb.mono (le_max_right a b)
    refine ⟨max a b, u + v, fun g => ?_⟩
    simp only [map_add, hu, hv, mul_add]
  | mul_X p i hp =>
    obtain ⟨a, u, hu⟩ := hp
    obtain ⟨v, hv⟩ := cleared_slot S hS i
    refine ⟨a+1, u * v, fun g => ?_⟩
    simp only [map_mul, hu, hv, eval_X, pow_succ]
    rw [mul_mul_mul_comm]

end PIIntegral100.SA
end

end SAInLift

section SAInEval

/-!
Interpolation on the open set of invertible matrices. A polynomial expression in
the coefficients of the extension can be rewritten as a polynomial expression
in finitely many values on the determinant-one subgroup. We use the same
expression for all right translates, by bounding their total degrees uniformly.
-/

noncomputable section
namespace PIIntegral100.SA
open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

def rt (h : MatG n K) : MatPoly n K →ₐ[K] MatPoly n K :=
  aeval fun ij => ∑ k, X (ij.1, k) * C (h.val k ij.2)

lemma eval_rt (g h : MatG n K) (q : MatPoly n K) :
    eval (entries g) (rt h q) = eval (entries (g * h)) q := by
  let L : Entry n → MatPoly n K := fun ij => ∑ k, X (ij.1, k) * C (h.val k ij.2)
  change aeval (entries g) (bind₁ L q) = aeval (entries (g * h)) q
  rw [aeval_bind₁]
  have hx : (fun ij => aeval (entries g) (L ij)) = entries (g * h) := by
    funext ij
    simp only [L, aeval_eq_eval, map_sum, map_mul, eval_X, eval_C]
    rfl
  rw [hx]

lemma rt_bound (q : MatPoly n K) :
    ∃ D : ℕ, ∀ h : MatG n K, (rt h q).totalDegree ≤ D := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun h => ?_⟩
    rw [rt, aeval_C]
    exact (totalDegree_C c).le
  | add u v hu hv =>
    obtain ⟨d, hd⟩ := hu
    obtain ⟨e, he⟩ := hv
    refine ⟨max d e, fun h => ?_⟩
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le_max (hd h) (he h))
  | mul_X u i hu =>
    obtain ⟨d, hd⟩ := hu
    refine ⟨d + 1, fun h => ?_⟩
    rw [map_mul]
    refine (totalDegree_mul ..).trans (Nat.add_le_add (hd h) ?_)
    rw [rt, aeval_X]
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (by simp)

section Interpolation
variable [Infinite K] {S : Type}

private lemma read_linear (D : ℕ) (a : MatG n K → S) (w : MatG n K → K)
    (φ : restrictTotalDegree (Entry n) K D →ₗ[K] K) :
    ∃ u : MvPolynomial S K, ∀ (f : S → K) (q : restrictTotalDegree (Entry n) K D),
      (∀ g, eval (entries g) q.val = w g * f (a g)) → eval f u = φ q := by
  let V := restrictTotalDegree (Entry n) K D
  let ev : MatG n K → V →ₗ[K] K :=
    fun g => (aeval (entries g)).toLinearMap.comp V.subtype
  have hspan : φ ∈ Submodule.span K (Set.range ev) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro q hq
    have hz : q = 0 := by
      apply Subtype.ext
      change q.val = 0
      apply MvPolynomial.eq_of_eval_eq_on_gl
      intro g
      rw [map_zero]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hq g)
    rw [hz]
    exact Submodule.zero_mem _
  induction hspan using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨g, rfl⟩ := hψ
    refine ⟨C (w g) * X (a g), fun f q hq => ?_⟩
    rw [map_mul, eval_C, eval_X]
    exact (hq g).symm
  | zero => exact ⟨0, by intros; rw [map_zero, LinearMap.zero_apply]⟩
  | add ψ χ _ _ ih jh =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := jh
    refine ⟨u + v, fun f q hq => ?_⟩
    rw [map_add, hu f q hq, hv f q hq, LinearMap.add_apply]
  | smul c ψ _ ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨C c * u, fun f q hq => ?_⟩
    rw [map_mul, eval_C, hu f q hq, LinearMap.smul_apply, smul_eq_mul]

/-- Uniform interpolation for every matrix polynomial in the chosen degree range
whose values at invertible matrices have the specified form. -/
lemma read_coeffs (D : ℕ) (a : MatG n K → S) (w : MatG n K → K)
    (P : MvPolynomial (Entry n →₀ ℕ) K) :
    ∃ u : MvPolynomial S K, ∀ (f : S → K) (q : MatPoly n K), q.totalDegree ≤ D →
      (∀ g, eval (entries g) q = w g * f (a g)) →
      eval f u = eval (fun d => q.coeff d) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp⟩
  | add P Q ih jh =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := jh
    refine ⟨u + v, fun f q hD hq => ?_⟩
    rw [map_add, hu f q hD hq, hv f q hD hq, map_add]
  | mul_X P d ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := read_linear D a w
      ((lcoeff K d).comp (restrictTotalDegree (Entry n) K D).subtype)
    refine ⟨u * v, fun f q hD hq => ?_⟩
    rw [map_mul, hu f q hD hq, map_mul, eval_X]
    exact congrArg (fun z => eval (fun m => q.coeff m) P * z)
      (hv f ⟨q, (mem_restrictTotalDegree _ _ _).mpr hD⟩ hq)

end Interpolation
end PIIntegral100.SA
end

end SAInEval

section SAOpDefs

noncomputable section
namespace PIIntegral100.SA
open MvPolynomial

/-- Normalized polynomial invariant on the coefficient space of matrix polynomials. -/
def Average (K : Type) [Field K] (n p r : ℕ) : Prop :=
  ∃ P : MvPolynomial ((Fin (n+1) × Fin (n+1)) →₀ ℕ) K,
    let F := fun f : MvPolynomial (Fin (n+1) × Fin (n+1)) K => eval (fun d => f.coeff d) P
    F 0 = 0 ∧
    F ((Matrix.of fun i j : Fin (n+1) => X (i,j)).det ^ (p^r - 1)) = 1 ∧
    ∀ (f : MvPolynomial (Fin (n+1) × Fin (n+1)) K)
      (g : Matrix (Fin (n+1)) (Fin (n+1)) K), g.det = 1 →
      F (aeval (fun ij => ∑ k, X (ij.1,k) * C (g k ij.2)) f) = F f

end PIIntegral100.SA
end

end SAOpDefs

section SAInBridge

/-!
Pass from an invariant polynomial on matrix coefficients to a polynomial
on evaluations over the determinant-one subgroup. Only a single denominator
and a single bound on total degree are needed for any given finite family.
-/

noncomputable section
namespace PIIntegral100.SA
open MvPolynomial

variable {K : Type} [Field K] {n p : ℕ}

private def Bounded (D : ℕ) (q : MatPoly n K) : Prop :=
  q.totalDegree ≤ D ∧ ∀ h : MatG n K, (rt h q).totalDegree ≤ D

private lemma Bounded.add {u v : MatPoly n K} {D : ℕ}
    (hu : Bounded D u) (hv : Bounded D v) : Bounded D (u + v) := by
  refine ⟨(totalDegree_add ..).trans (max_le hu.1 hv.1), fun h => ?_⟩
  rw [map_add]
  exact (totalDegree_add ..).trans (max_le (hu.2 h) (hv.2 h))

private lemma Bounded.scale {q : MatPoly n K} {D : ℕ}
    (hq : Bounded D q) (c : K) : Bounded D (C c * q) := by
  refine ⟨(totalDegree_mul ..).trans ?_, fun h => ?_⟩
  · rw [totalDegree_C, zero_add]
    exact hq.1
  · rw [map_mul, show rt h (C c) = C c from aeval_C _ _]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact hq.2 h

section
variable (S : Subgroup (MatG (n+1) K))
  (hS : ∀ g : MatG (n+1) K, g ∈ S ↔ g.val.det = 1)

private lemma uniform_extends (p : ℕ) [Fact p.Prime]
    (s : Finset (MvPolynomial (Slot (n+1)) K)) :
    ∃ r D : ℕ, (detPoly (n+1) K ^ (p^r-1)).totalDegree ≤ D ∧
      ∀ f : S → K, f ∈ Submodule.span K
        ((fun u (x : S) => eval (coord x.val) u) '' (s : Set _)) →
      ∃ q : MatPoly (n+1) K, Bounded D q ∧
        ∀ g : MatG (n+1) K,
          eval (entries g) q = g.val.det ^ (p^r-1) * f (retractSL S hS g) := by
  classical
  choose e he using extends_poly S hS
  let r := s.sup e
  let E := p^r - 1
  have hr : r ≤ E := by
    have hlt : r < p^r :=
      (show r < 2^r from Nat.lt_two_pow_self).trans_le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r)
    unfold E
    omega
  have hm := fun u => (he u).mono (le_max_right E (e u))
  unfold Extends at hm
  choose q hq using hm
  choose L hL using fun u => rt_bound (q u)
  let b := fun u => max (q u).totalDegree (L u)
  let D := max (detPoly (n+1) K ^ E).totalDegree (s.sup b)
  refine ⟨r, D, le_max_left _ _, ?_⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    have he' : e u ≤ E := (Finset.le_sup (f := e) hu).trans hr
    have hb : b u ≤ D := (Finset.le_sup (f := b) hu).trans (le_max_right _ _)
    refine ⟨q u, ⟨(le_max_left _ _).trans hb, fun h =>
      (hL u h).trans ((le_max_right _ _).trans hb)⟩, ?_⟩
    simpa only [max_eq_left he'] using hq u
  | zero =>
    refine ⟨0, ⟨by simp, by simp⟩, fun g => ?_⟩
    simp
  | add f f' _ _ ih jh =>
    obtain ⟨u, hu, heu⟩ := ih
    obtain ⟨v, hv, hev⟩ := jh
    refine ⟨u + v, hu.add hv, fun g => ?_⟩
    rw [map_add, heu, hev, Pi.add_apply, mul_add]
  | smul c f _ ih =>
    obtain ⟨u, hu, heu⟩ := ih
    refine ⟨C c * u, hu.scale c, fun g => ?_⟩
    rw [map_mul, eval_C, heu, Pi.smul_apply, smul_eq_mul, mul_left_comm]

include hS in
lemma plift_of_average [Infinite K] [Fact p.Prime]
    (havg : ∀ r, Average K n p r) :
    PLift (fun x : S => coord x.val) := by
  intro s
  obtain ⟨r, D, hd, hs⟩ := uniform_extends S hS p s
  obtain ⟨P, h0, h1, hi⟩ := havg r
  obtain ⟨u, hu⟩ := read_coeffs D (retractSL S hS)
    (fun g => g.val.det ^ (p^r-1)) P
  refine ⟨u, ?_, ?_, ?_⟩
  · exact (hu _ 0 (by simp) (by simp)).trans h0
  · exact (hu _ (detPoly (n+1) K ^ (p^r-1)) hd (by simp [eval_detPoly])).trans h1
  · intro f hf h
    obtain ⟨q, hq, hval⟩ := hs f hf
    have hdet : h.val.val.det = 1 := (hS _).mp h.property
    have hrt (g : MatG (n+1) K) :
        eval (entries g) (rt h.val q) =
          g.val.det ^ (p^r-1) * f (retractSL S hS g * h) := by
      rw [eval_rt, hval, retractSL_mul, Units.val_mul, Matrix.det_mul, hdet, mul_one]
    rw [hu _ _ (hq.2 h.val) hrt, hu f q hq.1 hval]
    exact hi q h.val.val hdet

end

lemma plift_zero (S : Subgroup (MatG 0 K)) : PLift (fun x : S => coord x.val) := by
  intro s
  refine ⟨X 1, by simp, by simp, ?_⟩
  intro f _ h
  have hh : h = 1 := Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
  simp [hh]

lemma plift_of_averages [Infinite K] [Fact p.Prime]
    (havg : ∀ m r, Average K m p r) (n : ℕ) (S : Subgroup (MatG n K))
    (hS : ∀ x : MatG n K, x ∈ S ↔ x.val.det = 1) :
    PLift (fun x : S => coord x.val) := by
  cases n with
  | zero => exact plift_zero S
  | succ n => exact plift_of_average S hS (p := p) (havg n)

end PIIntegral100.SA
end

end SAInBridge

section SAOpTop

noncomputable section
namespace PIIntegral100.SA

open MvPolynomial

variable {K : Type} [Field K] {I J N : Type}

/-- Top surviving multi-index for the truncation by powers `X i ^ (d+1)`. -/
def ceilingExp (A : Type) [Fintype A] (d : ℕ) : A →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => d)

@[simp] theorem ceilingExp_apply [Fintype I] (d : ℕ) (i : I) : ceilingExp I d i = d := rfl

/-- Multiplication by a `q`-th power cannot contribute to a coefficient below the bound. -/
theorem high_power [Fintype I] (i : I) (q : ℕ) (hq : 0 < q) (F : MvPolynomial I K)
    (m : I →₀ ℕ) (hm : m ≤ ceilingExp I (q-1)) : (F * X i ^ q).coeff m = 0 := by
  classical
  have hn : ¬ Finsupp.single i q ≤ m := by
    rw [Finsupp.single_le_iff]
    have hi : m i ≤ q - 1 := hm i
    omega
  rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right hn]

theorem split_high [Fintype I] {q : ℕ} {a : I →₀ ℕ} (ha : ¬ a ≤ ceilingExp I (q-1))
    (c : K) : ∃ (i : I) (f : MvPolynomial I K), monomial a c = f * X i ^ q := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, a i ≤ q-1 from ha)
  have hs : Finsupp.single i q ≤ a := Finsupp.single_le_iff.mpr (by omega)
  refine ⟨i, monomial (a - Finsupp.single i q) c, ?_⟩
  rw [← monomial_add_single, tsub_add_cancel_of_le hs]

variable [Fintype N]

/-- Substitute the entries of `xg` in a polynomial in the entries of a rectangular matrix `x`. -/
def rightAct (A : Type) (g : Matrix N N K) :
    MvPolynomial (A × N) K →ₐ[K] MvPolynomial (A × N) K :=
  aeval (fun ij => ∑ k, X (ij.1,k) * C (g k ij.2))

theorem rightAct_X (g : Matrix N N K) (ij : I × N) :
    rightAct I g (X ij) = ∑ k, X (ij.1,k) * C (g k ij.2) := aeval_X _ _

theorem rightAct_mul (g h : Matrix N N K) (f : MvPolynomial (I × N) K) :
    rightAct I (g*h) f = rightAct I g (rightAct I h f) := by
  have H : rightAct I (g*h) = (rightAct I g).comp (rightAct I h) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp only [AlgHom.comp_apply, rightAct, aeval_X, Matrix.mul_apply, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul, aeval_C, MvPolynomial.algebraMap_eq, mul_assoc]
    exact Finset.sum_comm
  exact DFunLike.congr_fun H f

theorem rightAct_one [DecidableEq N] (f : MvPolynomial (I × N) K) :
    rightAct I 1 f = f := by
  have H : rightAct I (1 : Matrix N N K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [rightAct_X, Matrix.one_apply]
  exact DFunLike.congr_fun H f

theorem rightAct_rename (g : Matrix N N K) (h : I → J) (f : MvPolynomial (I × N) K) :
    rightAct J g (rename (fun ij => (h ij.1,ij.2)) f) =
      rename (fun ij => (h ij.1,ij.2)) (rightAct I g f) := by
  let e := rename (R := K) (fun ij : I × N => (h ij.1,ij.2))
  have H : (rightAct J g).comp e = e.comp (rightAct I g) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [e, rightAct_X]
  exact DFunLike.congr_fun H f

theorem rightAct_monomial_degree (g : Matrix N N K) (m : (I × N) →₀ ℕ) (c : K) :
    (rightAct I g (monomial m c)).totalDegree ≤ m.sum (fun _ => id) := by
  rw [rightAct, aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow ..).trans ?_
  change _ ≤ m i
  refine mul_le_of_le_one_right (Nat.zero_le _) ?_
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul ..).trans (by simp)

variable [Fintype I]

/-- The top monomial is fixed by any diagonal right substitution with determinant one. -/
theorem rightAct_diag_top [DecidableEq N] (D : N → K) (h : (Matrix.diagonal D).det = 1)
    (d : ℕ) : rightAct I (Matrix.diagonal D) (monomial (ceilingExp (I × N) d) 1) =
      monomial (ceilingExp (I × N) d) 1 := by
  have hX (i : I × N) : rightAct I (Matrix.diagonal D) (X i) = X i * C (D i.2) := by
    rw [rightAct_X, Finset.sum_eq_single i.2]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hD : ∏ i : I × N, (C (D i.2) : MvPolynomial (I × N) K) ^ d = 1 := by
    rw [Matrix.det_diagonal] at h
    rw [Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro _ _
    rw [Finset.prod_pow, ← map_prod, h, map_one, one_pow]
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_prod, map_pow, hX, ceilingExp_apply, mul_pow, Finset.prod_mul_distrib,
    hD, mul_one]

section CharP

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The truncation ideal is stable under right substitution by Frobenius additivity. -/
theorem rightAct_high (r : ℕ) (g : Matrix N N K) (m : (I × N) →₀ ℕ)
    (hm : ¬ m ≤ ceilingExp (I × N) (p^r-1)) (c : K) :
    (rightAct I g (monomial m c)).coeff (ceilingExp (I × N) (p^r-1)) = 0 := by
  obtain ⟨ij, f, hf⟩ := split_high hm c
  rw [hf, map_mul, map_pow, rightAct_X, sum_pow_char_pow p r, Finset.mul_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_pow, mul_comm (X _ ^ _), ← mul_assoc]
  exact high_power _ _ (expChar_pow_pos K p r) _ _ le_rfl

/-- Top coefficient transforms by a scalar. All smaller monomials have insufficient
total degree, and all other monomials are zero in the truncated ring. -/
theorem rightAct_top_scalar (r : ℕ) (g : Matrix N N K) (f : MvPolynomial (I × N) K) :
    let m := ceilingExp (I × N) (p^r-1)
    (rightAct I g f).coeff m = (rightAct I g (monomial m 1)).coeff m * f.coeff m := by
  classical
  let m := ceilingExp (I × N) (p^r-1)
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh =>
    dsimp only at hf hh ⊢
    simp [hf, hh, mul_add]
  | monomial a c =>
    change (rightAct I g (monomial a c)).coeff m = _ * (monomial a c).coeff m
    by_cases ha : a = m
    · subst a
      rw [coeff_monomial, ite_eq_left rfl, show monomial m c = c • monomial m 1 by
        rw [smul_eq_C_mul, C_mul_monomial, mul_one], map_smul, coeff_smul, smul_eq_mul, mul_comm]
    rw [coeff_monomial, ite_eq_right ha, mul_zero]
    by_cases hb : a ≤ m
    · exact coeff_eq_zero_of_totalDegree_lt
        ((rightAct_monomial_degree g a c).trans_lt (Finsupp.sum_id_lt_of_lt a m (lt_of_le_of_ne hb ha)))
    exact rightAct_high r g a hb c

variable [DecidableEq N]

omit [Fact p.Prime] in
private theorem transvection_pow_char (t : Matrix.TransvectionStruct N K) :
    t.toMatrix ^ p = 1 := by
  have H (n : ℕ) : t.toMatrix ^ n = Matrix.transvection t.i t.j ((n : K) * t.c) := by
    induction n with
    | zero => simp [Matrix.transvection]
    | succ n ih =>
      rw [pow_succ, ih, Matrix.TransvectionStruct.toMatrix,
        Matrix.transvection_mul_transvection_same _ _ t.hij, Nat.cast_succ, add_mul, one_mul]
  rw [H, CharP.cast_eq_zero K p, zero_mul]
  simp [Matrix.transvection]

/-- Invariance of the rectangular top coefficient under right special-linear action. -/
theorem rightAct_top (r : ℕ) (g : Matrix N N K) (hg : g.det = 1)
    (f : MvPolynomial (I × N) K) :
    (rightAct I g f).coeff (ceilingExp (I × N) (p^r-1)) =
      f.coeff (ceilingExp (I × N) (p^r-1)) := by
  classical
  let m := ceilingExp (I × N) (p^r-1)
  let χ := fun h : Matrix N N K => (rightAct I h (monomial m 1)).coeff m
  have hmul (A B : Matrix N N K) : χ (A*B) = χ A * χ B := by
    unfold χ
    rw [rightAct_mul]
    exact rightAct_top_scalar r A _
  have hone : χ 1 = 1 := by simp [χ, rightAct_one]
  have he : χ g = 1 := by
    refine Matrix.diagonal_transvection_induction (fun A => χ A = 1) g ?_ ?_ ?_
    · intro D hD
      unfold χ
      rw [rightAct_diag_top D (hD.trans hg)]
      simp [m]
    · intro t
      have hp (n : ℕ) : χ (t.toMatrix ^ n) = χ t.toMatrix ^ n := by
        induction n with
        | zero => simp [hone]
        | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
      apply frobenius_inj K p
      change χ t.toMatrix ^ p = (1 : K)^p
      rw [← hp, transvection_pow_char (p := p), hone, one_pow]
    · intro A B hA hB
      exact (hmul A B).trans (by rw [hA, hB, one_mul])
  exact (rightAct_top_scalar r g f).trans (by rw [show (rightAct I g (monomial m 1)).coeff m = 1 from he, one_mul])

end CharP
end PIIntegral100.SA
end

end SAOpTop

section SAEig

/-!
The triangular monomial for the determinant averaging operator.  The state has
one fewer row than the matrix.  Shifting its rows down saturates every variable
below the diagonal.  In a determinant factor each nonidentity permutation uses
one of these variables, even in the presence of an arbitrary polynomial factor.
-/

noncomputable section
namespace PIIntegral100.SA
open MvPolynomial

variable {K : Type} [Field K]

/-- Exponents on the state rows before their shift into the matrix. -/
def tri (n d : ℕ) : (Fin n × Fin (n + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij => if ij.2.val ≤ ij.1.val then d else 0

/-- Exponents on all rows after multiplying by the determinant power. -/
def fullTri (n d : ℕ) : (Fin (n + 1) × Fin (n + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij => if ij.2 ≤ ij.1 then d else 0

@[simp] theorem tri_apply (n d : ℕ) (ij : Fin n × Fin (n + 1)) :
    tri n d ij = if ij.2.val ≤ ij.1.val then d else 0 := rfl

@[simp] theorem fullTri_apply (n d : ℕ) (ij : Fin (n + 1) × Fin (n + 1)) :
    fullTri n d ij = if ij.2 ≤ ij.1 then d else 0 := rfl

theorem tri_le (n d : ℕ) (ij : Fin n × Fin (n + 1)) : tri n d ij ≤ d := by
  rw [tri_apply]
  split <;> simp

theorem fullTri_le (n d : ℕ) (ij : Fin (n + 1) × Fin (n + 1)) : fullTri n d ij ≤ d := by
  rw [fullTri_apply]
  split <;> simp

private def eigShift {n : ℕ} (ij : Fin n × Fin (n + 1)) :=
  (ij.1.succ, ij.2)

private theorem eigShift_inj (n : ℕ) : Function.Injective (eigShift (n := n)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ hij
  simpa [eigShift] using hij

private def strictExp (n d : ℕ) := (tri n d).mapDomain eigShift

private theorem strictExp_apply (n d : ℕ) (i j : Fin (n + 1)) :
    strictExp n d (i,j) = if j < i then d else 0 := by
  unfold strictExp
  cases i using Fin.cases with
  | zero =>
    rw [Finsupp.mapDomain_of_notMem_range, ite_eq_right (Fin.not_lt_zero _)]
    rintro ⟨⟨k,l⟩,h⟩
    simp [eigShift] at h
  | succ i =>
    change (tri n d).mapDomain eigShift (eigShift (i,j)) = _
    rw [Finsupp.mapDomain_apply_of_injective (eigShift_inj n) _ (i,j), tri_apply]
    simp only [Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff]

private def permExp {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : ℕ) :=
  ∑ j, Finsupp.single (σ j,j) d

private theorem permExp_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : ℕ) (i j : Fin m) :
    permExp σ d (i,j) = if σ j = i then d else 0 := by
  rw [permExp, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp [Finsupp.single_apply]
  · intro k _ hk
    simp [hk]
  · simp

private theorem prod_X_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : ℕ) :
    (∏ j, (X (σ j,j) : MvPolynomial _ K)) ^ d = monomial (permExp σ d) 1 := by
  rw [← Finset.prod_pow, permExp, monomial_sum_one]
  simp only [X_pow_eq_monomial]

private theorem exists_rise {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) :
    ∃ j, j < σ j := by
  by_contra! h
  apply hσ
  apply Equiv.ext
  intro j
  apply Fin.ext
  have hsum : ∑ i, (σ i).val = ∑ i : Fin m, i.val := Equiv.sum_comp σ Fin.val
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => Fin.le_def.mp (h i))).mp hsum j
    (Finset.mem_univ j)

private theorem add_strictExp (n d : ℕ) :
    permExp (1 : Equiv.Perm (Fin (n + 1))) d + strictExp n d = fullTri n d := by
  ext ⟨i,j⟩
  rw [Finsupp.add_apply, permExp_apply, strictExp_apply, fullTri_apply]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.ne, h.le]
  · subst j
    simp
  · simp [h.ne', h.not_ge, h.not_gt]

private def eigMatrix (n : ℕ) (K : Type) [Field K] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  Matrix.of fun i j => X (i,j)

private theorem peel_det (n d : ℕ) (e : (Fin (n + 1) × Fin (n + 1)) →₀ ℕ)
    (he : ∀ ij, e ij ≤ d) (p : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :
    (p * (eigMatrix n K).det * monomial (strictExp n d) 1).coeff e =
    (p * (∏ j, X (j,j)) * monomial (strictExp n d) 1).coeff e := by
  rw [Matrix.det_apply', Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    obtain ⟨j,hj⟩ := exists_rise σ hσ
    have hlarge : ¬ permExp σ 1 + strictExp n d ≤ e := by
      intro h
      have h' := (h (σ j,j)).trans (he _)
      rw [Finsupp.add_apply, permExp_apply, ite_eq_left rfl, strictExp_apply, ite_eq_left hj] at h'
      omega
    have hprod : (∏ i, eigMatrix n K (σ i) i) = monomial (permExp σ 1) 1 := by
      simpa only [pow_one, eigMatrix, Matrix.of_apply] using prod_X_perm (K := K) σ 1
    rw [hprod, ← mul_assoc p, mul_assoc, monomial_mul_monomial, coeff_mul_monomial',
      ite_eq_right hlarge]
  · simp
  · simp [eigMatrix]

private theorem peel_det_pow (n d : ℕ) (e : (Fin (n + 1) × Fin (n + 1)) →₀ ℕ)
    (he : ∀ ij, e ij ≤ d) (k : ℕ) (p : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :
    (p * (eigMatrix n K).det ^ k * monomial (strictExp n d) 1).coeff e =
    (p * (∏ j, X (j,j)) ^ k * monomial (strictExp n d) 1).coeff e := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc p, peel_det n d e he, mul_right_comm p, ih,
      mul_right_comm p, mul_assoc p]

/-- Equality modulo all powers `X (i,j) ^ (d + 1)`, expressed coefficientwise. -/
theorem tri_coeff (n d : ℕ) (e : (Fin (n + 1) × Fin (n + 1)) →₀ ℕ)
    (he : ∀ ij, e ij ≤ d) :
    (((Matrix.of fun i j : Fin (n + 1) => X (i,j) :
      Matrix _ _ (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K)).det ^ d) *
      rename (fun ij : Fin n × Fin (n + 1) => (ij.1.succ,ij.2))
        (monomial (tri n d) 1)).coeff e = if e = fullTri n d then 1 else 0 := by
  rw [rename_monomial]
  change ((eigMatrix n K).det ^ d * monomial (strictExp n d) 1).coeff e = _
  have hp := peel_det_pow (K := K) n d e he d 1
  simp only [one_mul] at hp
  rw [hp, show (∏ j : Fin (n + 1), (X (j,j) : MvPolynomial _ K)) ^ d =
      monomial (permExp (1 : Equiv.Perm (Fin (n + 1))) d) 1 from prod_X_perm 1 d,
    monomial_mul_monomial, add_strictExp, one_mul, coeff_monomial]
  simp only [eq_comm (a := fullTri n d)]

/-- The shifted state has a unit coefficient inside the truncation box. -/
theorem strictTri_survives (n d : ℕ) :
    ∃ e : (Fin (n + 1) × Fin (n + 1)) →₀ ℕ, (∀ ij, e ij ≤ d) ∧
      (rename (fun ij : Fin n × Fin (n + 1) => (ij.1.succ,ij.2))
        (monomial (tri n d) (1 : K))).coeff e = 1 := by
  refine ⟨strictExp n d, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [strictExp_apply]
    split <;> simp
  · rw [rename_monomial]
    change (monomial (strictExp n d) (1 : K)).coeff (strictExp n d) = 1
    simp

end PIIntegral100.SA
end

end SAEig

section SAOp

noncomputable section

namespace PIIntegral100.SA
open MvPolynomial

variable {K I J N : Type} [Field K] [Fintype I] [Fintype J] [Fintype N]

/-- The standard monomial basis of the truncated polynomial ring. -/
abbrev Box (A : Type) [Fintype A] (d : ℕ) := ↥(Set.Iic (ceilingExp A d))

def partner (A : Type) [Fintype A] (d : ℕ) : Equiv.Perm (Box A d) where
  toFun a := ⟨ceilingExp A d - a.val, Set.mem_Iic.mpr tsub_le_self⟩
  invFun a := ⟨ceilingExp A d - a.val, Set.mem_Iic.mpr tsub_le_self⟩
  left_inv a := Subtype.ext (tsub_tsub_cancel_of_le (Set.mem_Iic.mp a.property))
  right_inv a := Subtype.ext (tsub_tsub_cancel_of_le (Set.mem_Iic.mp a.property))

def basisMon {d : ℕ} (a : Box I d) : MvPolynomial I K := monomial a.val 1

/-- The top coefficient of a product only uses the truncated part of either factor. -/
theorem sum_low [DecidableEq I] (d : ℕ) (e : Equiv.Perm (Box I d)) (h : I → J)
    (f : MvPolynomial J K) (g : MvPolynomial I K) :
    (f * rename h g).coeff (ceilingExp J d) =
      ∑ i : Box I d, g.coeff (e i).val * (f * rename h (basisMon (e i))).coeff (ceilingExp J d) := by
  induction g using MvPolynomial.induction_on' with
  | add g g' hg hg' =>
    simp [mul_add, add_mul, Finset.sum_add_distrib, hg, hg']
  | monomial a c =>
    by_cases ha : a ≤ ceilingExp I d
    · let b : Box I d := ⟨a,ha⟩
      rw [Finset.sum_eq_single (e.symm b)]
      · rw [e.apply_symm_apply]
        change _ = (monomial a c).coeff a * (f * rename h (monomial a 1)).coeff (ceilingExp J d)
        rw [coeff_monomial, ite_eq_left rfl, show monomial a c = C c * monomial a 1 by
          rw [C_mul_monomial, mul_one], map_mul, rename_C, mul_left_comm, coeff_C_mul]
      · intro i _ hi
        have hne : a ≠ (e i).val := by
          intro he
          apply hi
          apply e.injective
          rw [e.apply_symm_apply]
          exact Subtype.ext he.symm
        rw [coeff_monomial, ite_eq_right hne, zero_mul]
      · simp
    · have hzero : (f * rename h (monomial a c)).coeff (ceilingExp J d) = 0 := by
        obtain ⟨i,g,hg⟩ := split_high (a := a) (q := d+1) (by simpa using ha) c
        rw [hg, map_mul, map_pow, rename_X, ← mul_assoc]
        exact high_power _ (d+1) (Nat.succ_pos _) _ _ le_rfl
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne : a ≠ (e i).val := fun he => ha (he.le.trans (e i).property)
      rw [coeff_monomial, ite_eq_right hne, zero_mul]

/-- The pairing of two states inserted on rows `h` and `k`, weighted by `f`. -/
def weighted (d : ℕ) (h k : I → J) (f : MvPolynomial (J × N) K) :
    Matrix (Box (I × N) d) (Box (I × N) d) K :=
  Matrix.of fun i j =>
    (f * rename (fun ij : I × N => (h ij.1, ij.2)) (basisMon (partner _ d i)) *
      rename (fun ij : I × N => (k ij.1, ij.2)) (basisMon j)).coeff (ceilingExp (J × N) d)

theorem weighted_linear (d : ℕ) (h k : I → J) (a : K)
    (f f' : MvPolynomial (J × N) K) :
    weighted d h k (a • f + f') = a • weighted d h k f + weighted d h k f' := by
  ext i j
  simp [weighted, add_mul]

/-- Insertion of both states on the same rows gives the identity pairing. -/
theorem weighted_id [DecidableEq I] [DecidableEq N] (d : ℕ) :
    weighted (K := K) (N := N) d (id : I → I) id 1 = 1 := by
  ext i j
  let m := ceilingExp (I × N) d
  have hr : (fun ij : I × N => (id ij.1,ij.2)) = id := rfl
  rw [weighted, Matrix.of_apply, hr, rename_id_apply, rename_id_apply, one_mul,
    basisMon, basisMon, Matrix.one_apply]
  change (monomial (m - i.val) (1 : K) * monomial j.val 1).coeff m = _
  rw [coeff_monomial_mul', ite_eq_left tsub_le_self, tsub_tsub_cancel_of_le i.property,
    one_mul, coeff_monomial]
  simp only [Subtype.val_inj, eq_comm (a := j)]

/-- Matrix of right substitution in a reordered standard basis. -/
def actMat (d : ℕ) (e : Equiv.Perm (Box (I × N) d)) (g : Matrix N N K) :
    Matrix (Box (I × N) d) (Box (I × N) d) K :=
  Matrix.of fun i j => (rightAct I g (basisMon (e j))).coeff (e i).val

variable [DecidableEq I] [DecidableEq N]

set_option maxHeartbeats 1200000 in
theorem weighted_substitute (d : ℕ) (h k : I → J) (g : Matrix N N K)
    (f : MvPolynomial (J × N) K) (i j : Box (I × N) d) :
    ((actMat d (partner (I × N) d) g).transpose * weighted d h k f * actMat (I := I) d 1 g) i j =
    (f * rename (fun ij : I × N => (h ij.1, ij.2)) (rightAct I g (basisMon (partner _ d i))) *
      rename (fun ij : I × N => (k ij.1, ij.2)) (rightAct I g (basisMon j))).coeff (ceilingExp (J × N) d) := by
  let H := fun ij : I × N => (h ij.1, ij.2)
  let L := fun ij : I × N => (k ij.1, ij.2)
  rw [Matrix.mul_apply, sum_low d 1 L]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm, Matrix.mul_apply, mul_right_comm f, sum_low d (partner _ d) H]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_right_comm f]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Simultaneous right substitution on both states and the weight preserves the pairing. -/
theorem weighted_equiv (r : ℕ) (h k : I → J) (g : Matrix N N K) (hg : g.det = 1)
    (f : MvPolynomial (J × N) K) :
    let d := p^r-1
    (actMat d (partner (I × N) d) g).transpose * weighted d h k (rightAct J g f) *
        actMat (I := I) d 1 g = weighted d h k f := by
  dsimp only
  ext i j
  rw [weighted_substitute, ← rightAct_rename, ← rightAct_rename, ← map_mul, ← map_mul,
    rightAct_top r g hg]
  rfl

theorem actMat_inverse (I : Type) [Fintype I] [DecidableEq I] (r : ℕ)
    (g : Matrix N N K) (hg : g.det = 1) :
    let d := p^r-1
    (actMat d (partner (I × N) d) g).transpose * actMat (I := I) d 1 g = 1 := by
  have h1 := weighted_equiv (p := p) r (id : I → I) id g hg 1
  dsimp only at h1
  rw [map_one, weighted_id, Matrix.mul_one] at h1
  exact h1

/-- In the standard monomial coordinates the operator intertwines right substitution. -/
theorem weighted_intertwine (r : ℕ) (h k : I → J) (g : Matrix N N K) (hg : g.det = 1)
    (f : MvPolynomial (J × N) K) :
    let d := p^r-1
    weighted d h k (rightAct J g f) * actMat (I := I) d 1 g =
      actMat (I := I) d 1 g * weighted d h k f := by
  dsimp only
  have he := weighted_equiv (p := p) r h k g hg f
  have h1 := actMat_inverse (p := p) I r g hg
  dsimp only at he h1
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp h1, Matrix.one_mul]

theorem weighted_det (r : ℕ) (h k : I → J) (g : Matrix N N K) (hg : g.det = 1)
    (f : MvPolynomial (J × N) K) :
    (1 - weighted (p^r-1) h k (rightAct J g f)).det =
      (1 - weighted (p^r-1) h k f).det := by
  let d := p^r-1
  let A := (actMat d (partner (I × N) d) g).transpose
  let B := actMat (I := I) d 1 g
  have hab : A * B = 1 := actMat_inverse (p := p) I r g hg
  have hx : A * (1 - weighted d h k (rightAct J g f)) * B = 1 - weighted d h k f := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hab]
    exact congrArg (1 - ·) (weighted_equiv r h k g hg f)
  rw [← hx, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hab,
    Matrix.det_one, one_mul]

end PIIntegral100.SA

end

noncomputable section

namespace PIIntegral100.SA
open MvPolynomial

variable {K : Type} [Field K] {n d : ℕ}

abbrev State (n d : ℕ) := Box (Fin n × Fin (n+1)) d
abbrev Sq (n : ℕ) := Fin (n+1) × Fin (n+1)

def inTop (ij : Fin n × Fin (n+1)) : Sq n := (ij.1.castSucc, ij.2)
def inBottom (ij : Fin n × Fin (n+1)) : Sq n := (ij.1.succ, ij.2)

theorem inTop_injective (n : ℕ) : Function.Injective (inTop (n := n)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  simpa [inTop] using h

def topPartner (i : State n d) : Sq n →₀ ℕ :=
  (partner _ d i).val.mapDomain inTop

def triState (n d : ℕ) : State n d := ⟨tri n d,tri_le n d⟩

theorem triState_decomposition (n d : ℕ) :
    ceilingExp (Sq n) d = fullTri n d + topPartner (triState n d) := by
  ext ⟨i,j⟩
  rw [ceilingExp_apply, Finsupp.add_apply, fullTri_apply, topPartner]
  cases i using Fin.lastCases with
  | last =>
    rw [Finsupp.mapDomain_of_notMem_range, add_zero, ite_eq_left (Fin.le_last _)]
    rintro ⟨⟨k,l⟩,h⟩
    simp [inTop] at h
  | cast i =>
    change d = (if j ≤ i.castSucc then d else 0) +
      ((partner _ d (triState n d)).val.mapDomain inTop) (inTop (i,j))
    rw [Finsupp.mapDomain_apply_of_injective (inTop_injective n)]
    change d = _ + (ceilingExp (Fin n × Fin (n+1)) d - tri n d) (i,j)
    rw [Finsupp.tsub_apply, ceilingExp_apply, tri_apply]
    simp only [Fin.le_def, Fin.val_castSucc]
    split <;> simp

/-- Truncated averaging operator. States occupy all but the first row on input and
all but the last row on output. -/
def op (d : ℕ) (f : MvPolynomial (Sq n) K) : Matrix (State n d) (State n d) K :=
  weighted d Fin.castSucc Fin.succ f

theorem op_entry (f : MvPolynomial (Sq n) K) (i j : State n d) :
    op d f i j =
      (f * rename inBottom (basisMon j) * monomial (topPartner i) 1).coeff (ceilingExp (Sq n) d) := by
  have ht : rename inTop (basisMon (partner _ d i)) = monomial (topPartner i) (1 : K) :=
    rename_monomial _ _ _
  rw [op, weighted, Matrix.of_apply]
  change (f * rename inTop (basisMon (partner _ d i)) * rename inBottom (basisMon j)).coeff _ = _
  rw [ht, mul_right_comm f]

/-- A whole column of the normalized operator equals that of the identity. -/
theorem op_tri (n d : ℕ) (i : State n d) :
    op d (((Matrix.of fun i j : Fin (n+1) => X (i,j) : Matrix _ _ (MvPolynomial (Sq n) K)).det) ^ d)
      i (triState n d) = (1 : Matrix (State n d) (State n d) K) i (triState n d) := by
  rw [op_entry, Matrix.one_apply]
  by_cases hi : i = triState n d
  · subst i
    rw [triState_decomposition, coeff_mul_monomial, mul_one]
    exact (tri_coeff (K := K) n d _ (fullTri_le n d)).trans (by simp)
  rw [ite_eq_right hi, coeff_mul_monomial']
  split
  · next hle =>
    have hne : ceilingExp (Sq n) d - topPartner i ≠ fullTri n d := by
      intro he
      have ht : fullTri n d + topPartner i = fullTri n d + topPartner (triState n d) := by
        rw [← triState_decomposition, ← he, tsub_add_cancel_of_le hle]
      apply hi
      apply (partner _ d).injective
      exact Subtype.ext (Finsupp.mapDomain_injective (inTop_injective n) (add_left_cancel ht))
    rw [mul_one]
    exact (tri_coeff (K := K) n d (ceilingExp (Sq n) d - topPartner i)
      (fun ij => Nat.sub_le d (topPartner i ij))).trans (ite_eq_right hne)
  · rfl

/-- Matrix over the coefficient ring. Each entry is a single coordinate or zero. -/
def genericOp (K : Type) [Field K] (n d : ℕ) :
    Matrix (State n d) (State n d) (MvPolynomial (Sq n →₀ ℕ) K) :=
  Matrix.of fun i j =>
    let e := j.val.mapDomain inBottom + topPartner i
    if e ≤ ceilingExp (Sq n) d then X (ceilingExp (Sq n) d - e) else 0

theorem eval_genericOp (d : ℕ) (f : MvPolynomial (Sq n) K) :
    (eval (fun e => f.coeff e)).mapMatrix (genericOp K n d) = op d f := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, genericOp, Matrix.of_apply, op_entry,
    basisMon, rename_monomial, mul_assoc, monomial_mul_monomial, one_mul, coeff_mul_monomial']
  dsimp only
  split <;> simp

def invariantPoly (K : Type) [Field K] (n d : ℕ) : MvPolynomial (Sq n →₀ ℕ) K :=
  1 - (1 - genericOp K n d).det

theorem eval_invariantPoly (d : ℕ) (f : MvPolynomial (Sq n) K) :
    eval (fun e => f.coeff e) (invariantPoly K n d) = 1 - (1 - op d f).det := by
  rw [invariantPoly, map_sub, map_one, RingHom.map_det, map_sub, map_one, eval_genericOp]

/-- A polynomial invariant on all coefficient vectors, normalized on the specified
determinant power. No homogeneity hypothesis is needed on the input polynomial. -/
theorem exists_average {n p : ℕ} [Fact p.Prime] [CharP K p] (r : ℕ) :
    Average K n p r := by
  let d := p^r-1
  refine ⟨invariantPoly K n d, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h0 : op d (0 : MvPolynomial (Sq n) K) = 0 := by
      ext i j
      simp [op_entry]
    rw [eval_invariantPoly, h0, sub_zero, Matrix.det_one, sub_self]
  · rw [eval_invariantPoly, sub_eq_self]
    exact Matrix.det_eq_zero_of_column_eq_zero (triState n d) (fun i => by
      rw [Matrix.sub_apply, op_tri, sub_self])
  · intro f g hg
    rw [eval_invariantPoly, eval_invariantPoly]
    exact congrArg (1 - ·) (weighted_det (p := p) r Fin.castSucc Fin.succ g hg f)

end PIIntegral100.SA
end

end SAOp

section SAIn

noncomputable section
namespace PIIntegral100.SA

/-- Polynomial averaging on the determinant-one subgroup, with both matrix
and inverse-matrix coordinates. -/
theorem plift {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (n : ℕ) (S : Subgroup (MatG n K))
    (hS : ∀ x : MatG n K, x ∈ S ↔ x.val.det = 1) :
    PLift (fun x : S => coord x.val) :=
  plift_of_averages (p := p) (fun _ r => exists_average r) n S hS

end PIIntegral100.SA
end

end SAIn
