import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-
Based on Minrui Xu, Thirteen vertices suffice for a nonrational four-polytope,
Zenodo, version 1, https://doi.org/10.5281/zenodo.25666451 .
The fourteen-vertex model and its proof are Xu's, licensed CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/
This adaptation for Goldbach by NianSi-AI with Codex selects the fourteen-point
construction, integrates the geometric transfer and field obstruction,
ports the proof to v4.36.0, and supplies the exact frozen existential conclusion.
The adaptation does not claim a new polytope or an improvement on Xu's result.
Changes to the source include new namespaces, consolidated modules, revised
dependencies, proof compatibility edits, and a new final argument.
The definitions in Basic originate in Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the License).
You may not use the Apache-licensed material except in compliance with the License.
You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied. See the License for the specific
language governing permissions and limitations under the License.
-/

namespace XuModelFourteen

-- Basic
section
namespace NonrationalFourPolytopes

def IsVertexSet (V : Finset (Fin 4 → ℝ)) : Prop :=
  let P := convexHull ℝ (V : Set (Fin 4 → ℝ))
  affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ = (V : Set (Fin 4 → ℝ))

abbrev Faces (V : Finset (Fin 4 → ℝ)) :=
  {F : Set (Fin 4 → ℝ) // IsExposed ℝ (convexHull ℝ (V : Set (Fin 4 → ℝ))) F ∧ F.Nonempty}

def vertexCounts : Set ℕ :=
  {n | ∃ V : Finset (Fin 4 → ℝ), IsVertexSet V ∧ V.card = n ∧
    ¬ ∃ W : Finset (Fin 4 → ℝ), IsVertexSet W ∧
      (∀ w ∈ W, ∀ i, ∃ q : ℚ, (q : ℝ) = w i) ∧ Nonempty (Faces V ≃o Faces W)}

end NonrationalFourPolytopes

namespace Fourteen
open NonrationalFourPolytopes
noncomputable section

abbrev Point := Fin 4 → ℝ
abbrev Vec := Fin 5 → ℝ
abbrev Form := Vec →ₗ[ℝ] ℝ

def hom (w : Point) : Vec := Fin.cons 1 w

def masks : Fin 20 → ℕ :=
  ![2203, 1131, 163, 781, 8485, 8741, 281, 1641, 2481, 2138, 12962, 5666, 7362, 844, 340, 7764, 10516, 14980, 344, 10656]

def onFace (f : Fin 20) (i : Fin 14) : Bool := (masks f).testBit i.val

def Pattern (p : Fin 14 → Vec) (L : Fin 20 → Form) : Prop :=
  ∀ f i, if onFace f i then L f (p i) = 0 else 0 < L f (p i)

def RatVec (p : Fin 14 → Vec) : Prop :=
  ∀ i k, ∃ q : ℚ, (q : ℝ) = p i k

def RationalModel : Prop := ∃ (p : Fin 14 → Vec) (L : Fin 20 → Form), Pattern p L ∧ RatVec p

end
end Fourteen
end

-- Triangular
section
noncomputable section

namespace Fourteen

theorem Pattern.zero {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
    (f : Fin 20) (i : Fin 14) (hz : onFace f i = true) : L f (p i) = 0 := by
  simpa only [hz, ite_true] using h f i

theorem Pattern.pos {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
    (f : Fin 20) (i : Fin 14) (hz : onFace f i = false) : 0 < L f (p i) := by
  simpa [hz] using h f i

theorem triangular_face (a b c d e f : Vec) (A B C D E F : Form)
    (ha : 0 < A a)
    (hb : B a = 0) (hbb : 0 < B b)
    (hc : C a = 0) (hc' : C b = 0) (hcc : 0 < C c)
    (he : E a = 0) (he' : E b = 0) (he'' : E c = 0) (he''' : E d = 0) (hee : 0 < E e)
    (hf : F a = 0) (hf' : F b = 0) (hf'' : F c = 0) (hf''' : F d = 0)
    (hf'''' : F e = 0) (hff : 0 < F f)
    (hd : D a = 0) (hd' : D b = 0) (hd'' : D c = 0) : D d = 0 := by
  by_contra hdd
  have hi : LinearIndependent ℝ (![a, b, c, d, e, f] : Fin 6 → Vec) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    simp [Fin.sum_univ_succ] at h
    have hg5 : g 5 = 0 := by
      have ht := congrArg (fun z => F z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hf, hf', hf'', hf''', hf'''',
        mul_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hff.ne'
    have hg4 : g 4 = 0 := by
      have ht := congrArg (fun z => E z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, he, he', he'', he''', hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hee.ne'
    have hg3 : g 3 = 0 := by
      have ht := congrArg (fun z => D z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hd, hd', hd'', hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hdd
    have hg2 : g 2 = 0 := by
      have ht := congrArg (fun z => C z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hc, hc', hg3, hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hcc.ne'
    have hg1 : g 1 = 0 := by
      have ht := congrArg (fun z => B z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hb, hg2, hg3, hg4, hg5,
        mul_zero, zero_mul, add_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right hbb.ne'
    have hg0 : g 0 = 0 := by
      have ht := congrArg (fun z => A z) h
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hg1, hg2, hg3, hg4, hg5,
        zero_mul, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_right ha.ne'
    intro i
    fin_cases i <;> assumption
  have hn := hi.fintype_card_le_finrank
  simp [Vec] at hn

end Fourteen
end
end

-- Anchors
section
noncomputable section

namespace Fourteen

def needed (f : Fin 20) (i : Fin 14) : Bool :=
  (f == 17 && i != 10) || f == 15 || f == 12 || f == 16 ||
    (f == 10 && (i == 11 || i == 12))

def Anchors {V : Type} [AddCommGroup V] [Module ℝ V]
    (p : Fin 14 → V) (L : Fin 20 → (V →ₗ[ℝ] ℝ)) : Prop :=
  ∀ f i, needed f i = true →
    if onFace f i then L f (p i) = 0 else 0 < L f (p i)

theorem Pattern.anchors {p L} (h : Pattern p L) : Anchors p L := fun f i _ ↦ h f i

variable {p : Fin 14 → Vec} {L : Fin 20 → Form}

theorem Anchors.zero (h : Anchors p L) (f : Fin 20) (i : Fin 14)
    (hn : needed f i = true) (hz : onFace f i = true) : L f (p i) = 0 := by
  simpa only [hz, ite_true] using h f i hn

theorem Anchors.pos (h : Anchors p L) (f : Fin 20) (i : Fin 14)
    (hn : needed f i = true) (hz : onFace f i = false) : 0 < L f (p i) := by
  simpa [hz] using h f i hn

def Propagates (v : Fin 14 → Vec) (a b c d : Fin 14) : Prop :=
  ∀ D : Form, D (v a) = 0 → D (v b) = 0 → D (v c) = 0 → D (v d) = 0

structure Seven (v : Fin 14 → Vec) : Prop where
  viaBEUX : Propagates v 4 7 11 0
  viaXDdA : Propagates v 0 6 10 3
  viaYzVC : Propagates v 1 9 12 5
  viaYBUA : Propagates v 1 4 11 3
  viaZzAF : Propagates v 2 9 3 8
  viaEFUC : Propagates v 7 8 11 5
  viaXZWC : Propagates v 0 2 13 5

end Fourteen
end
end

-- Ridges
section
noncomputable section

namespace Fourteen

variable {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
include h

theorem Pattern.viaBEUX (D : Form)
    (hi : D (p 4) = 0) (hj : D (p 7) = 0) (hk : D (p 11) = 0) : D (p 0) = 0 :=
  triangular_face (p 4) (p 11) (p 7) (p 0) (p 5) (p 1)
    (L 1) (L 6) (L 9) D (L 0) (L 8)
    (h.pos 1 4 (by decide))
    (h.zero 6 4 (by decide)) (h.pos 6 11 (by decide))
    (h.zero 9 4 (by decide)) (h.zero 9 11 (by decide)) (h.pos 9 7 (by decide))
    (h.zero 0 4 (by decide)) (h.zero 0 11 (by decide)) (h.zero 0 7 (by decide))
    (h.zero 0 0 (by decide)) (h.pos 0 5 (by decide))
    (h.zero 8 4 (by decide)) (h.zero 8 11 (by decide)) (h.zero 8 7 (by decide))
    (h.zero 8 0 (by decide)) (h.zero 8 5 (by decide)) (h.pos 8 1 (by decide))
    hi hk hj

theorem Pattern.viaXDdA (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 6) = 0) (hk : D (p 10) = 0) : D (p 3) = 0 :=
  triangular_face (p 6) (p 10) (p 0) (p 3) (p 9) (p 1)
    (L 0) (L 9) (L 12) D (L 1) (L 7)
    (h.pos 0 6 (by decide))
    (h.zero 9 6 (by decide)) (h.pos 9 10 (by decide))
    (h.zero 12 6 (by decide)) (h.zero 12 10 (by decide)) (h.pos 12 0 (by decide))
    (h.zero 1 6 (by decide)) (h.zero 1 10 (by decide)) (h.zero 1 0 (by decide))
    (h.zero 1 3 (by decide)) (h.pos 1 9 (by decide))
    (h.zero 7 6 (by decide)) (h.zero 7 10 (by decide)) (h.zero 7 0 (by decide))
    (h.zero 7 3 (by decide)) (h.zero 7 9 (by decide)) (h.pos 7 1 (by decide))
    hj hk hi

theorem Pattern.viaYzVC (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 9) = 0) (hk : D (p 12) = 0) : D (p 5) = 0 :=
  triangular_face (p 1) (p 12) (p 9) (p 5) (p 10) (p 0)
    (L 3) (L 0) (L 12) D (L 10) (L 11)
    (h.pos 3 1 (by decide))
    (h.zero 0 1 (by decide)) (h.pos 0 12 (by decide))
    (h.zero 12 1 (by decide)) (h.zero 12 12 (by decide)) (h.pos 12 9 (by decide))
    (h.zero 10 1 (by decide)) (h.zero 10 12 (by decide)) (h.zero 10 9 (by decide))
    (h.zero 10 5 (by decide)) (h.pos 10 10 (by decide))
    (h.zero 11 1 (by decide)) (h.zero 11 12 (by decide)) (h.zero 11 9 (by decide))
    (h.zero 11 5 (by decide)) (h.zero 11 10 (by decide)) (h.pos 11 0 (by decide))
    hi hk hj

theorem Pattern.viaYBUA (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 4) = 0) (hk : D (p 11) = 0) : D (p 3) = 0 :=
  triangular_face (p 1) (p 11) (p 4) (p 3) (p 6) (p 0)
    (L 3) (L 1) (L 12) D (L 0) (L 9)
    (h.pos 3 1 (by decide))
    (h.zero 1 1 (by decide)) (h.pos 1 11 (by decide))
    (h.zero 12 1 (by decide)) (h.zero 12 11 (by decide)) (h.pos 12 4 (by decide))
    (h.zero 0 1 (by decide)) (h.zero 0 11 (by decide)) (h.zero 0 4 (by decide))
    (h.zero 0 3 (by decide)) (h.pos 0 6 (by decide))
    (h.zero 9 1 (by decide)) (h.zero 9 11 (by decide)) (h.zero 9 4 (by decide))
    (h.zero 9 3 (by decide)) (h.zero 9 6 (by decide)) (h.pos 9 0 (by decide))
    hi hk hj

theorem Pattern.viaZzAF (D : Form)
    (hi : D (p 2) = 0) (hj : D (p 9) = 0) (hk : D (p 3) = 0) : D (p 8) = 0 :=
  triangular_face (p 2) (p 9) (p 3) (p 8) (p 6) (p 0)
    (L 0) (L 4) (L 5) D (L 3) (L 13)
    (h.pos 0 2 (by decide))
    (h.zero 4 2 (by decide)) (h.pos 4 9 (by decide))
    (h.zero 5 2 (by decide)) (h.zero 5 9 (by decide)) (h.pos 5 3 (by decide))
    (h.zero 3 2 (by decide)) (h.zero 3 9 (by decide)) (h.zero 3 3 (by decide))
    (h.zero 3 8 (by decide)) (h.pos 3 6 (by decide))
    (h.zero 13 2 (by decide)) (h.zero 13 9 (by decide)) (h.zero 13 3 (by decide))
    (h.zero 13 8 (by decide)) (h.zero 13 6 (by decide)) (h.pos 13 0 (by decide))
    hi hj hk

theorem Pattern.viaEFUC (D : Form)
    (hi : D (p 7) = 0) (hj : D (p 8) = 0) (hk : D (p 11) = 0) : D (p 5) = 0 :=
  triangular_face (p 7) (p 11) (p 8) (p 5) (p 13) (p 0)
    (L 1) (L 2) (L 0) D (L 8) (L 19)
    (h.pos 1 7 (by decide))
    (h.zero 2 7 (by decide)) (h.pos 2 11 (by decide))
    (h.zero 0 7 (by decide)) (h.zero 0 11 (by decide)) (h.pos 0 8 (by decide))
    (h.zero 8 7 (by decide)) (h.zero 8 11 (by decide)) (h.zero 8 8 (by decide))
    (h.zero 8 5 (by decide)) (h.pos 8 13 (by decide))
    (h.zero 19 7 (by decide)) (h.zero 19 11 (by decide)) (h.zero 19 8 (by decide))
    (h.zero 19 5 (by decide)) (h.zero 19 13 (by decide)) (h.pos 19 0 (by decide))
    hi hk hj

theorem Pattern.viaXZWC (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 2) = 0) (hk : D (p 13) = 0) : D (p 5) = 0 :=
  triangular_face (p 0) (p 2) (p 13) (p 5) (p 9) (p 1)
    (L 9) (L 0) (L 3) D (L 4) (L 5)
    (h.pos 9 0 (by decide))
    (h.zero 0 0 (by decide)) (h.pos 0 2 (by decide))
    (h.zero 3 0 (by decide)) (h.zero 3 2 (by decide)) (h.pos 3 13 (by decide))
    (h.zero 4 0 (by decide)) (h.zero 4 2 (by decide)) (h.zero 4 13 (by decide))
    (h.zero 4 5 (by decide)) (h.pos 4 9 (by decide))
    (h.zero 5 0 (by decide)) (h.zero 5 2 (by decide)) (h.zero 5 13 (by decide))
    (h.zero 5 5 (by decide)) (h.zero 5 9 (by decide)) (h.pos 5 1 (by decide))
    hi hj hk

theorem Pattern.seven : Seven p :=
  ⟨h.viaBEUX, h.viaXDdA, h.viaYzVC, h.viaYBUA, h.viaZzAF, h.viaEFUC, h.viaXZWC⟩

end Fourteen
end
end

-- Chart
section
noncomputable section

namespace Fourteen

def ratio (p : Fin 14 → Vec) (L : Fin 20 → Form) : ℝ :=
  (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0)

structure Chart (p : Fin 14 → Vec) (x : ℝ) where
  a : Form
  b : Form
  c : Form
  v : Form
  pos : 0 < x
  xeq : b (p 0) = x * a (p 0)
  ce : 0 < a (p 5)
  y : b (p 1) = a (p 1)
  z : c (p 4) = a (p 4)
  e : v (p 7) = b (p 7)
  a7 : a (p 7) = 0
  a11 : a (p 11) = 0
  a2 : a (p 2) = 0
  a9 : a (p 9) = 0
  a12 : a (p 12) = 0
  a13 : a (p 13) = 0
  b4 : b (p 4) = 0
  b11 : b (p 11) = 0
  b6 : b (p 6) = 0
  b10 : b (p 10) = 0
  b9 : b (p 9) = 0
  b12 : b (p 12) = 0
  b2 : b (p 2) = 0
  c7 : c (p 7) = 0
  c11 : c (p 11) = 0
  c6 : c (p 6) = 0
  c10 : c (p 10) = 0
  c1 : c (p 1) = 0
  v4 : v (p 4) = 0
  v11 : v (p 11) = 0
  v2 : v (p 2) = 0
  v8 : v (p 8) = 0
  v13 : v (p 13) = 0

theorem Anchors.chart {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) :
    Nonempty (Chart p (ratio p L)) := by
  let sy := L 17 (p 1) / L 15 (p 1)
  let sb := L 17 (p 4) / L 12 (p 4)
  let se := (sy * L 15 (p 7)) / L 16 (p 7)
  have dy := h.pos 15 1 (by decide) (by decide)
  have db := h.pos 12 4 (by decide) (by decide)
  have de := h.pos 16 7 (by decide) (by decide)
  have dx := h.pos 17 0 (by decide) (by decide)
  have py : 0 < sy := div_pos (h.pos 17 1 (by decide) (by decide)) dy
  refine ⟨⟨L 17, sy • L 15, sb • L 12, se • L 16,
    div_pos (mul_pos py (h.pos 15 0 (by decide) (by decide))) dx, ?_, h.pos 17 5 (by decide) (by decide),
    ?_, ?_, ?_,
    h.zero 17 7 (by decide) (by decide),
    h.zero 17 11 (by decide) (by decide),
    h.zero 17 2 (by decide) (by decide),
    h.zero 17 9 (by decide) (by decide),
    h.zero 17 12 (by decide) (by decide),
    h.zero 17 13 (by decide) (by decide),
    by simp [h.zero 15 4 (by decide) (by decide)],
    by simp [h.zero 15 11 (by decide) (by decide)],
    by simp [h.zero 15 6 (by decide) (by decide)],
    by simp [h.zero 15 10 (by decide) (by decide)],
    by simp [h.zero 15 9 (by decide) (by decide)],
    by simp [h.zero 15 12 (by decide) (by decide)],
    by simp [h.zero 15 2 (by decide) (by decide)],
    by simp [h.zero 12 7 (by decide) (by decide)],
    by simp [h.zero 12 11 (by decide) (by decide)],
    by simp [h.zero 12 6 (by decide) (by decide)],
    by simp [h.zero 12 10 (by decide) (by decide)],
    by simp [h.zero 12 1 (by decide) (by decide)],
    by simp [h.zero 16 4 (by decide) (by decide)],
    by simp [h.zero 16 11 (by decide) (by decide)],
    by simp [h.zero 16 2 (by decide) (by decide)],
    by simp [h.zero 16 8 (by decide) (by decide)],
    by simp [h.zero 16 13 (by decide) (by decide)]⟩⟩
  · exact (div_mul_cancel₀ _ dx.ne').symm
  · exact div_mul_cancel₀ _ dy.ne'
  · exact div_mul_cancel₀ _ db.ne'
  · exact div_mul_cancel₀ _ de.ne'

end Fourteen
end
end

-- Rigidity
section
noncomputable section

namespace Fourteen

theorem Chart.quadratic {p : Fin 14 → Vec}
    (h : Seven p) {x : ℝ} (q : Chart p x) : x ^ 2 + x = 1 := by
  have xc : q.a (p 0) = q.c (p 0) :=
    sub_eq_zero.mp (h.viaBEUX (q.a - q.c)
      (by simp [q.z]) (by simp [q.a7, q.c7]) (by simp [q.a11, q.c11]))
  have xv : q.v (p 0) = q.b (p 0) :=
    sub_eq_zero.mp (h.viaBEUX (q.v - q.b)
      (by simp [q.v4, q.b4]) (by simp [q.e]) (by simp [q.v11, q.b11]))
  have ab : q.b (p 3) = x * q.c (p 3) :=
    sub_eq_zero.mp (h.viaXDdA (q.b - x • q.c)
      (by simp [q.xeq, xc]) (by simp [q.b6, q.c6]) (by simp [q.b10, q.c10]))
  have aa : q.a (p 3) - q.b (p 3) = q.c (p 3) :=
    sub_eq_zero.mp (h.viaYBUA (q.a - q.b - q.c)
      (by simp [q.y, q.c1]) (by simp [q.b4, q.z]) (by simp [q.a11, q.b11, q.c11]))
  have cb : q.a (p 5) = q.b (p 5) :=
    sub_eq_zero.mp (h.viaYzVC (q.a - q.b)
      (by simp [q.y]) (by simp [q.a9, q.b9]) (by simp [q.a12, q.b12]))
  have fb : (1 + x) * q.b (p 8) = x * q.a (p 8) :=
    sub_eq_zero.mp (h.viaZzAF ((1 + x) • q.b - x • q.a)
      (by simp [q.a2, q.b2]) (by simp [q.a9, q.b9]) (by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [← aa] at ab
        linarith only [ab]))
  have cv : (1 + x) * (q.b (p 5) - q.v (p 5)) = x * q.a (p 5) :=
    sub_eq_zero.mp (h.viaEFUC ((1 + x) • (q.b - q.v) - x • q.a)
      (by simp [q.a7, q.e]) (by simp [q.v8, fb]) (by simp [q.a11, q.b11, q.v11]))
  have cv' : q.v (p 5) = x * q.a (p 5) :=
    sub_eq_zero.mp (h.viaXZWC (q.v - x • q.a)
      (by simp [xv, q.xeq]) (by simp [q.v2, q.a2]) (by simp [q.v13, q.a13]))
  rw [← cb, cv'] at cv
  apply mul_right_cancel₀ q.ce.ne'
  linarith only [cv]

theorem Anchors.rigidity {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) (hs : Seven p) :
    0 < ratio p L ∧ ratio p L ^ 2 + ratio p L = 1 := by
  obtain ⟨q⟩ := h.chart
  exact ⟨q.pos, q.quadratic hs⟩

theorem rigidity {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    0 < ratio p L ∧ ratio p L ^ 2 + ratio p L = 1 :=
  h.anchors.rigidity h.seven

end Fourteen
end
end

-- RationalBase
section
noncomputable section

namespace Fourteen

lemma subfield_expansion (K : Subfield ℝ) {b : Fin 5 → Vec} (hb : LinearIndependent ℝ b)
    (hq : ∀ i k, b i k ∈ K) {x : Vec} (hx : ∀ k, x k ∈ K) :
    ∃ c : Fin 5 → ℝ, (∀ i, c i ∈ K) ∧ ∑ i, c i • b i = x := by
  obtain ⟨T, _, hT⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K ℝ) →ₗ[K] K) (v := 1) (by simp) 1
  have hmul (a r : ℝ) (hr : r ∈ K) : K.subtype (T (a * r)) = K.subtype (T a) * r := by
    have h : a * r = (⟨r, hr⟩ : K) • a := by
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    rw [h, map_smul, smul_eq_mul, map_mul, mul_comm]
    rfl
  have hfix (r : ℝ) (hr : r ∈ K) : K.subtype (T r) = r := by
    simpa [hT] using hmul 1 r hr
  have hcard : Fintype.card (Fin 5) = Module.finrank ℝ Vec := by simp [Vec]
  let B := basisOfLinearIndependentOfCardEqFinrank hb hcard
  let c : Fin 5 → ℝ := B.repr x
  have he : ∑ i, c i • b i = x := by
    simpa only [B, c, coe_basisOfLinearIndependentOfCardEqFinrank] using B.sum_repr x
  refine ⟨fun i ↦ K.subtype (T (c i)), fun i ↦ (T (c i)).property, ?_⟩
  funext k
  have he' : ∑ i, c i * b i k = x k := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, K.subtype (T (c i * b i k)) := by
      exact Finset.sum_congr rfl fun i _ ↦ (hmul (c i) _ (hq i k)).symm
    _ = K.subtype (T (x k)) := by rw [← he', map_sum, map_sum]
    _ = x k := hfix _ (hx k)

lemma rational_expansion {b : Fin 5 → Vec} (hb : LinearIndependent ℝ b)
    (hq : ∀ i k, ∃ q : ℚ, (q : ℝ) = b i k)
    {x : Vec} (hx : ∀ k, ∃ q : ℚ, (q : ℝ) = x k) :
    ∃ c : Fin 5 → ℚ, ∑ i, (c i : ℝ) • b i = x := by
  obtain ⟨c, hc, he⟩ := subfield_expansion (algebraMap ℚ ℝ).fieldRange hb hq hx
  change ∀ i, ∃ q : ℚ, (q : ℝ) = c i at hc
  choose q hq' using hc
  exact ⟨q, by simpa only [hq'] using he⟩

end Fourteen
end
end

-- Rational
section
noncomputable section

namespace Fourteen

def columns : Fin 5 → Fin 14 := ![6, 7, 2, 11, 12]
def tests : Fin 5 → Fin 20 := ![17, 15, 12, 10, 16]

private lemma triangular :
    ∀ i j, i ≤ j → onFace (tests i) (columns j) = decide (i < j) := by
  decide

private lemma tested :
    ∀ i j, i ≤ j → needed (tests i) (columns j) = true := by decide

theorem selected_independent {V : Type} [AddCommGroup V] [Module ℝ V]
    {p : Fin 14 → V} {L : Fin 20 → (V →ₗ[ℝ] ℝ)}
    (h : Anchors p L) : LinearIndependent ℝ (p ∘ columns) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs : ∑ j, c j * L (tests i) (p (columns j)) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, Function.comp_apply] using
        congrArg (L (tests i)) hc
    have hz (j : Fin 5) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
        c j * L (tests i) (p (columns j)) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt, zero_mul]
      · have hzero : L (tests i) (p (columns j)) = 0 := by
          simpa only [triangular i j hgt.le, decide_eq_true hgt, ite_true] using
            h (tests i) (columns j) (tested i j hgt.le)
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single i hz (by simp)] at hs
    have hp : 0 < L (tests i) (p (columns i)) := by
      simpa [triangular i i le_rfl] using h (tests i) (columns i) (tested i i le_rfl)
    exact (mul_eq_zero.mp hs).resolve_right hp.ne'

theorem Anchors.ratio_mem (K : Subfield ℝ) (p : Fin 14 → Vec) (L : Fin 20 → Form)
    (h : Anchors p L) (hr : ∀ i k, p i k ∈ K) :
    (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) ∈ K := by
  have ex (i : Fin 14) : ∃ c : Fin 5 → ℝ, (∀ j, c j ∈ K) ∧ ∑ j, c j • p (columns j) = p i :=
    subfield_expansion K (selected_independent (p := p) (L := L) h) (fun j ↦ hr (columns j)) (hr i)
  choose c hmem hc using ex
  have isolate (f : Fin 20) (hn : ∀ k, needed f (columns k) = true)
      (j : Fin 5) (hz : ∀ k, k ≠ j → onFace f (columns k) = true)
      (i : Fin 14) : L f (p i) = c i j * L f (p (columns j)) := by
    have hs : ∑ k, c i k * L f (p (columns k)) = L f (p i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (L f) (hc i)
    rw [← hs]
    refine Finset.sum_eq_single j (fun k _ hne ↦ ?_) (by simp)
    have he : L f (p (columns k)) = 0 := by
      simpa only [hz k hne, ite_true] using h f (columns k) (hn k)
    rw [he, mul_zero]
  have hd := isolate 17 (by decide) 0 (by decide)
  have he := isolate 15 (by decide) 1 (by decide)
  have hd0 : L 17 (p 0) ≠ 0 := by
    have hp : 0 < L 17 (p 0) := by
      simpa only [show onFace 17 0 = false by decide, Bool.false_eq_true, ite_false] using h 17 0 (by decide)
    exact hp.ne'
  have he1 : L 15 (p 1) ≠ 0 := by
    have hp : 0 < L 15 (p 1) := by
      simpa only [show onFace 15 1 = false by decide, Bool.false_eq_true, ite_false] using h 15 1 (by decide)
    exact hp.ne'
  rw [hd 0] at hd0
  rw [he 1] at he1
  obtain ⟨h00, hD⟩ := mul_ne_zero_iff.mp hd0
  obtain ⟨h11, hE⟩ := mul_ne_zero_iff.mp he1
  have heq : (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) =
      c 1 0 / c 1 1 * c 0 1 / c 0 0 := by
    rw [hd 1, he 1, he 0, hd 0]
    field_simp
  rw [heq]
  exact K.div_mem (K.mul_mem (K.div_mem (hmem 1 0) (hmem 1 1)) (hmem 0 1)) (hmem 0 0)

theorem ratio_mem (K : Subfield ℝ) (p : Fin 14 → Vec) (L : Fin 20 → Form)
    (h : Pattern p L) (hr : ∀ i k, p i k ∈ K) :
    (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) ∈ K :=
  Anchors.ratio_mem K p L h.anchors hr

theorem rat_ratio (p : Fin 14 → Vec) (L : Fin 20 → Form) (h : Pattern p L) (hr : RatVec p) :
    ∃ t : ℚ, (t : ℝ) = (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0) :=
  ratio_mem (algebraMap ℚ ℝ).fieldRange p L h hr

end Fourteen
end
end

-- Obstruction
section
noncomputable section

namespace Fourteen

theorem Anchors.forced_value {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) (hs : Seven p) :
    2 * ratio p L + 1 = Real.sqrt 5 := by
  obtain ⟨hx, he⟩ := h.rigidity hs
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  nlinarith

theorem forced_value {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    2 * ratio p L + 1 = Real.sqrt 5 :=
  h.anchors.forced_value h.seven

theorem irrational_ratio {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    Irrational (ratio p L) := by
  rintro ⟨q, hq⟩
  have hi : Irrational (Real.sqrt 5) := by norm_num
  apply hi
  refine ⟨2 * q + 1, ?_⟩
  rw [← forced_value h, ← hq]
  norm_num

theorem no_rational : ¬ RationalModel := by
  rintro ⟨p, L, h, hr⟩
  exact irrational_ratio h (rat_ratio p L h hr)

end Fourteen
end
end

-- Golden
section
noncomputable section

namespace Fourteen
namespace Construction

abbrev Coeff := ℤ × ℤ

def plus (x y : Coeff) : Coeff := (x.1 + y.1, x.2 + y.2)

def times (x y : Coeff) : Coeff :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def pairing (x y : Fin 5 → Coeff) : Coeff :=
  plus (plus (plus (plus (times (x 0) (y 0)) (times (x 1) (y 1)))
    (times (x 2) (y 2))) (times (x 3) (y 3))) (times (x 4) (y 4))

def pos (x : Coeff) : Bool :=
  decide (0 < 5 * x.1 + 3 * x.2) && decide (0 < 8 * x.1 + 5 * x.2)

def t : ℝ := (Real.sqrt 5 - 1) / 2

private lemma quadratic : t * t = 1 - t := by
  unfold t
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma bounds : 3 ≤ 5 * t ∧ 8 * t ≤ 5 := by
  unfold t
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

def value (x : Coeff) : ℝ := x.1 + x.2 * t

private lemma positive {x : Coeff} (h : pos x = true) : 0 < value x := by
  simp only [pos, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : 0 < 5 * (x.1 : ℝ) + 3 * (x.2 : ℝ) := by exact_mod_cast h.1
  have h₂ : 0 < 8 * (x.1 : ℝ) + 5 * (x.2 : ℝ) := by exact_mod_cast h.2
  unfold value
  rcases le_total 0 (x.2 : ℝ) with hs | hs
  · linarith only [h₁, mul_le_mul_of_nonneg_right bounds.1 hs]
  · linarith only [h₂, mul_le_mul_of_nonpos_right bounds.2 hs]

private lemma value_plus (x y : Coeff) : value (plus x y) = value x + value y := by
  simp only [value, plus, Int.cast_add]
  ring

private lemma value_times (x y : Coeff) : value (times x y) = value x * value y := by
  simp only [value, times, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linarith only [congrArg (fun a : ℝ => (x.2 : ℝ) * (y.2 : ℝ) * a) quadratic]

lemma two_mem (K : Subfield ℝ) : (2 : ℝ) ∈ K := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact K.add_mem K.one_mem K.one_mem

theorem value_mem {K : Subfield ℝ} (h : Real.sqrt 5 ∈ K) (x : Coeff) : value x ∈ K :=
  K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _)
    (K.div_mem (K.sub_mem h K.one_mem) (two_mem K)))

variable {n m : ℕ} (rays : Fin n → Fin 5 → Coeff) (normals : Fin m → Fin 5 → Coeff)

def point (i : Fin n) : Point :=
  fun k => value (rays i k.succ) / value (rays i 0)

def form (f : Fin m) : Form where
  toFun p := value (normals f 0) * p 0 + value (normals f 1) * p 1 +
    value (normals f 2) * p 2 + value (normals f 3) * p 3 + value (normals f 4) * p 4
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' a p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem eval (denominators : ∀ i, pos (rays i 0) = true) (f : Fin m) (i : Fin n) :
    form normals f (hom (point rays i)) = value (pairing (normals f) (rays i)) / value (rays i 0) := by
  have h : hom (point rays i) = fun k => value (rays i k) / value (rays i 0) := by
    funext k
    refine Fin.cases ?_ (fun _ => rfl) k
    exact (div_self (positive (denominators i)).ne').symm
  rw [h]
  simp only [form, LinearMap.coe_mk, AddHom.coe_mk, pairing, value_plus, value_times,
    ← mul_div_assoc, ← add_div]

def good (onFace : Fin m → Fin n → Bool) (f : Fin m) (i : Fin n) : Bool :=
  let z := pairing (normals f) (rays i)
  if onFace f i then decide (z = (0,0)) else pos z

theorem checked (onFace : Fin m → Fin n → Bool)
    (denominators : ∀ i, pos (rays i 0) = true)
    (certified : ∀ f i, good rays normals onFace f i = true) (f : Fin m) (i : Fin n) :
    if onFace f i then form normals f (hom (point rays i)) = 0
    else 0 < form normals f (hom (point rays i)) := by
  have h := certified f i
  unfold good at h
  dsimp only at h
  rw [eval rays normals denominators]
  split <;> rename_i hfi
  · rw [ite_eq_left hfi, decide_eq_true_eq] at h
    rw [h]
    simp [value]
  · rw [ite_eq_right hfi] at h
    exact div_pos (positive h) (positive (denominators i))

theorem coord_mem {K : Subfield ℝ} (hk : Real.sqrt 5 ∈ K) (i : Fin n) (k : Fin 4) :
    point rays i k ∈ K :=
  K.div_mem (value_mem hk _) (value_mem hk _)

theorem eval_mem (denominators : ∀ i, pos (rays i 0) = true)
    (K : Subfield ℝ) (hk : Real.sqrt 5 ∈ K) (f i) :
    form normals f (hom (point rays i)) ∈ K := by
  rw [eval rays normals denominators]
  exact K.div_mem (value_mem hk _) (value_mem hk _)

end Construction
end Fourteen
end
end

-- Real
section
noncomputable section

namespace Fourteen
open Fourteen.Construction

private def rays : Fin 14 → Fin 5 → Coeff :=
  ![![(1,0), (1,0), (0,1), (1,0), (-2,1)],
    ![(0,1), (1,0), (1,0), (0,0), (-2,0)],
    ![(1,0), (0,0), (0,0), (0,1), (0,0)],
    ![(3,1), (2,2), (0,2), (2,0), (-3,1)],
    ![(4,5), (2,0), (0,0), (2,0), (0,7)],
    ![(0,1), (0,1), (0,1), (1,0), (-1,-1)],
    ![(1,0), (0,1), (0,0), (0,0), (0,0)],
    ![(1,0), (0,0), (0,1), (0,0), (0,0)],
    ![(3,4), (2,0), (2,-2), (2,2), (-1,2)],
    ![(1,1), (0,0), (0,0), (1,0), (-1,1)],
    ![(1,1), (0,1), (0,0), (0,0), (0,-1)],
    ![(1,0), (0,0), (0,0), (0,0), (1,0)],
    ![(1,0), (0,0), (0,0), (0,0), (0,0)],
    ![(2,1), (0,0), (-1,2), (2,0), (-2,2)]]

private def normals : Fin 20 → Fin 5 → Coeff :=
  ![![(1,0), (-1,0), (-1,-1), (-1,1), (-1,0)],
    ![(1,0), (-1,-1), (3,0), (2,-3), (1,0)],
    ![(1,1), (1,-3), (-2,-1), (1,-3), (0,-2)],
    ![(0,2), (-1,-1), (2,3), (-2,0), (0,0)],
    ![(3,-1), (-4,3), (5,0), (-2,-3), (-1,1)],
    ![(0,1), (0,-1), (1,1), (-1,0), (0,0)],
    ![(2,2), (-3,-1), (0,3), (-6,4), (-2,0)],
    ![(0,1), (-1,0), (2,2), (-2,2), (0,1)],
    ![(1,0), (-1,1), (-1,-1), (-1,0), (-1,0)],
    ![(1,0), (-1,-1), (-1,0), (-1,2), (-1,0)],
    ![(0,0), (2,0), (0,0), (1,-1), (1,0)],
    ![(0,0), (1,0), (1,0), (1,-1), (1,0)],
    ![(0,0), (0,0), (0,0), (1,0), (0,0)],
    ![(2,-2), (0,-2), (3,0), (0,-2), (0,0)],
    ![(7,-7), (0,-7), (10,1), (0,-7), (-1,1)],
    ![(0,0), (0,0), (1,0), (0,0), (0,0)],
    ![(1,0), (-1,2), (0,-1), (-1,-1), (-1,0)],
    ![(0,0), (1,0), (0,0), (0,0), (0,0)],
    ![(1,1), (-2,-1), (2,5), (-6,6), (-1,1)],
    ![(2,0), (-1,3), (-2,-2), (-3,0), (-2,0)]]

private lemma denominators : ∀ i, pos (rays i 0) = true := by decide

set_option maxHeartbeats 2000000 in
private lemma certified : ∀ f i, good rays normals onFace f i = true := by decide

private lemma realization : Pattern (hom ∘ point rays) (form normals) :=
  checked rays normals onFace denominators certified

theorem field_pairing (K : Subfield ℝ) (hk : Real.sqrt 5 ∈ K) :
    ∃ p L, Pattern p L ∧ ∀ f i, L f (p i) ∈ K :=
  ⟨hom ∘ point rays, form normals, realization, eval_mem rays normals denominators K hk⟩

theorem field_model :
    ∃ (p : Fin 14 → Point) (L : Fin 20 → Form), Pattern (hom ∘ p) L ∧
      ∀ (K : Subfield ℝ), Real.sqrt 5 ∈ K → ∀ i k, p i k ∈ K :=
  ⟨point rays, form normals, realization, fun _ hk => coord_mem rays hk⟩

theorem real_model : ∃ (p : Fin 14 → Point) (L : Fin 20 → Form), Pattern (hom ∘ p) L :=
  ⟨point rays, form normals, realization⟩

end Fourteen
end
end

-- TransferPattern
section
noncomputable section

namespace Fourteen.Transfer

structure Certificate (n : ℕ) (F : Type) where
  incident : F → Fin n → Bool
  separates : ∀ i j, i ≠ j → ∃ f, incident f i = true ∧ incident f j = false
  touches : ∀ f, ∃ i, incident f i = true
  corners : Fin 5 → Fin n
  walls : Fin 5 → F
  triangular : ∀ i j, i ≤ j → incident (walls i) (corners j) = decide (i < j)

namespace Certificate

variable {n : ℕ} {F : Type} (C : Certificate n F)

def Realizes (p : Fin n → Point) (L : F → Form) : Prop :=
  ∀ f i, if C.incident f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))

variable {p : Fin n → Point} {L : F → Form} (h : C.Realizes p L)

include h

lemma slack_zero {f i} (hi : C.incident f i = true) : L f (hom (p i)) = 0 := by
  simpa only [hi, ite_true] using h f i

lemma slack_pos {f i} (hi : C.incident f i = false) : 0 < L f (hom (p i)) := by
  simpa [hi] using h f i

lemma slack_nonneg (f i) : 0 ≤ L f (hom (p i)) := by
  cases he : C.incident f i with
  | false => exact (C.slack_pos h he).le
  | true => exact (C.slack_zero h he).ge

lemma slack_iff (f i) : L f (hom (p i)) = 0 ↔ C.incident f i = true := by
  refine ⟨fun he ↦ ?_, C.slack_zero h⟩
  cases hi : C.incident f i with
  | false => exact ((C.slack_pos h hi).ne' he).elim
  | true => rfl

lemma points_injective : Function.Injective p := by
  intro i j he
  by_contra hij
  obtain ⟨f, hfi, hfj⟩ := C.separates i j hij
  exact (C.slack_pos h hfj).ne' (he ▸ C.slack_zero h hfi)

lemma isolating_form [Fintype F] (i : Fin n) :
    ∃ A : Form, A (hom (p i)) = 0 ∧ ∀ j, i ≠ j → 0 < A (hom (p j)) := by
  let star := Finset.univ.filter (fun f ↦ C.incident f i)
  refine ⟨∑ f ∈ star, L f, ?_, fun j hij ↦ ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun _ hf ↦ C.slack_zero h (Finset.mem_filter.mp hf).2)
  · obtain ⟨f, hfi, hfj⟩ := C.separates i j hij
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun k _ ↦ C.slack_nonneg h k j)
      ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩, C.slack_pos h hfj⟩

end Certificate

lemma separates : ∀ i j : Fin 14, i ≠ j →
    ∃ f : Fin 20, onFace f i = true ∧ onFace f j = false := by
  decide

lemma touches : ∀ f : Fin 20, ∃ i : Fin 14, onFace f i = true := by
  decide

def corners : Fin 5 → Fin 14 := ![0, 4, 6, 3, 1]

def walls : Fin 5 → Fin 20 := ![9, 1, 0, 2, 3]

lemma triangular :
    ∀ i j, i ≤ j → onFace (walls i) (corners j) = decide (i < j) := by
  decide

def table : Certificate 14 (Fin 20) :=
  ⟨onFace, separates, touches, corners, walls, triangular⟩

variable {p : Fin 14 → Point} {L : Fin 20 → Form} (h : Pattern (hom ∘ p) L)

include h

lemma slack_zero {f i} (hi : onFace f i = true) : L f (hom (p i)) = 0 :=
  table.slack_zero (p := p) (L := L) h hi

lemma slack_pos {f i} (hi : onFace f i = false) : 0 < L f (hom (p i)) :=
  table.slack_pos (p := p) (L := L) h hi

lemma slack_nonneg (f i) : 0 ≤ L f (hom (p i)) := table.slack_nonneg h f i

lemma slack_iff (f i) : L f (hom (p i)) = 0 ↔ onFace f i = true := table.slack_iff h f i

lemma points_injective : Function.Injective p := table.points_injective h

lemma isolating_form (i : Fin 14) :
    ∃ A : Form, A (hom (p i)) = 0 ∧ ∀ j, i ≠ j → 0 < A (hom (p j)) :=
  table.isolating_form h i

end Fourteen.Transfer
end
end

-- TransferDimension
section
noncomputable section

namespace Fourteen.Transfer

private lemma hom_relation (v : Fin 5 → Point) {s : Finset (Fin 5)} {w : Fin 5 → ℝ}
    (hw : ∑ j ∈ s, w j = 0) (hv : ∑ j ∈ s, w j • v j = 0) :
    ∑ j ∈ s, w j • hom (v j) = 0 := by
  funext k
  cases k using Fin.cases with
  | zero => simpa [Finset.sum_apply, hom] using hw
  | succ k =>
    simpa [Finset.sum_apply, hom] using congrFun hv k

namespace Certificate

variable {n : ℕ} {F : Type} (C : Certificate n F) {p : Fin n → Point} {L : F → Form}

lemma independent (h : C.Realizes p L) : AffineIndependent ℝ (p ∘ C.corners) := by
  rw [affineIndependent_iff]
  intro s w hw hv i
  have hh := hom_relation (p ∘ C.corners) hw hv
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have hsum : ∑ j ∈ s, w j * L (C.walls i) (hom (p (C.corners j))) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, Function.comp_apply] using
        congrArg (L (C.walls i)) hh
    have hterm (j : Fin 5) (hj : j ∈ s) (hne : j ≠ i) :
        w j * L (C.walls i) (hom (p (C.corners j))) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt hj, zero_mul]
      · have hz := C.slack_zero h ((C.triangular i j hgt.le).trans (decide_eq_true hgt))
        rw [hz, mul_zero]
    rw [Finset.sum_eq_single i hterm (fun hn ↦ (hn hi).elim)] at hsum
    have hdiag : C.incident (C.walls i) (C.corners i) = false := by
      simpa only [lt_self_iff_false, decide_false] using C.triangular i i le_rfl
    exact (mul_eq_zero.mp hsum).resolve_right (C.slack_pos h hdiag).ne'

lemma full_dimensional (h : C.Realizes p L) :
    affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ := by
  have htop : affineSpan ℝ (Set.range (p ∘ C.corners)) = ⊤ :=
    (C.independent h).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← htop]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact subset_convexHull ℝ _ (Set.mem_range_self (C.corners i))

end Certificate

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

lemma independent (h : Pattern (hom ∘ p) L) : AffineIndependent ℝ (p ∘ corners) :=
  table.independent h

lemma full_dimensional (h : Pattern (hom ∘ p) L) :
    affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ :=
  table.full_dimensional h

end Fourteen.Transfer
end
end

-- TransferExposure
section
noncomputable section

namespace Fourteen.Transfer

private def direction : Point →ₗ[ℝ] Vec where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext k
    cases k using Fin.cases <;> simp
  map_smul' a x := by
    funext k
    cases k using Fin.cases <;> simp

private lemma linear_part (F : Form) :
    ∃ (a : StrongDual ℝ Point) (c : ℝ), ∀ x, F (hom x) = c - a x := by
  refine ⟨LinearMap.toContinuousLinearMap (-(F.comp direction)), F (hom 0), fun x ↦ ?_⟩
  have he : hom x = hom 0 + direction x := by
    funext k
    cases k using Fin.cases <;> simp [hom, direction]
  rw [he, map_add]
  change F (hom 0) + F (direction x) = F (hom 0) - -F (direction x)
  exact (sub_neg_eq_add _ _).symm

lemma exposed_cut {V : Set Point} (F : Form) (hn : ∀ v ∈ V, 0 ≤ F (hom v)) :
    IsExposed ℝ (convexHull ℝ V) {x ∈ convexHull ℝ V | F (hom x) = 0} := by
  obtain ⟨a, c, he⟩ := linear_part F
  have hzero (x : Point) : F (hom x) = 0 ↔ a x = c := by
    rw [he, sub_eq_zero, eq_comm]
  have hb : convexHull ℝ V ⊆ {x | a x ≤ c} := by
    refine convexHull_min (fun x hx ↦ ?_) (convex_halfSpace_le a.toLinearMap.isLinear c)
    exact sub_nonneg.mp ((he x) ▸ hn x hx)
  rintro ⟨z, hz, hz'⟩
  refine ⟨a, Set.ext (fun x ↦ ?_)⟩
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, fun y hy ↦ (hb hy).trans_eq ((hzero x).mp hx').symm⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, (hzero x).mpr ((hb hx).antisymm (((hzero z).mp hz').symm.trans_le (hx' z hz)))⟩

private lemma strict_side_convex (a : StrongDual ℝ Point) (u : Point) :
    Convex ℝ {x | x = u ∨ a x < a u} := by
  refine convex_iff_forall_pos.mpr ?_
  intro x hx y hy b c hb hc hbc
  have h : b * a u + c * a u = a u := by rw [← add_mul, hbc, one_mul]
  have he : a (b • x + c • y) = b * a x + c * a y := by simp
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact .inl (by rw [← add_smul, hbc, one_smul])
    · exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hy hc])
  · have hy' : a y ≤ a u := hy.elim (fun e ↦ e.symm ▸ le_rfl) le_of_lt
    exact .inr (by rw [he]; linarith only [h, mul_lt_mul_of_pos_left hx hb,
      mul_le_mul_of_nonneg_left hy' hc.le])

namespace Certificate

variable {n : ℕ} {F : Type} [Fintype F] (C : Certificate n F)
  {p : Fin n → Point} {L : F → Form}

lemma singleton_face (h : C.Realizes p L) (i : Fin n) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) {p i} := by
  obtain ⟨A, hz, hpos⟩ := C.isolating_form h i
  obtain ⟨a, c, he⟩ := linear_part A
  have hsub : convexHull ℝ (Set.range p) ⊆ {x | x = p i ∨ a x < a (p i)} := by
    refine convexHull_min ?_ (strict_side_convex a (p i))
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne i j with hji | hji
    · exact .inl (congrArg p hji.symm)
    · exact .inr (by linarith only [he (p j), he (p i), hz, hpos j hji])
  apply mem_exposedPoints_iff_exposed_singleton.mp
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), a, fun x hx ↦ ?_⟩
  rcases hsub hx with rfl | hlt
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · exact ⟨hlt.le, fun hle ↦ (hlt.not_ge hle).elim⟩

lemma extreme_points (h : C.Realizes p L) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  exact (C.singleton_face h i).isExtreme.mem_extremePoints

end Certificate

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

lemma singleton_face (h : Pattern (hom ∘ p) L) (i : Fin 14) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) {p i} :=
  table.singleton_face h i

lemma extreme_points (h : Pattern (hom ∘ p) L) :
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p :=
  table.extreme_points h

end Fourteen.Transfer
end
end

-- TransferOrder
section
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen.Transfer

variable {V W : Finset Point}

lemma contains_generator (A : Faces V) : ∃ x ∈ V, x ∈ A.val := by
  obtain ⟨a, ha⟩ := A.property.1 A.property.2
  obtain ⟨z, hz⟩ := A.property.2
  rw [ha] at hz ⊢
  by_contra h
  have hsub : convexHull ℝ (V : Set Point) ⊆ {x | a x < a z} := by
    refine convexHull_min (fun x hx ↦ ?_) (convex_halfSpace_lt a.toLinearMap.isLinear (a z))
    change a x < a z
    refine lt_of_not_ge (fun hle ↦ h ⟨x, hx, subset_convexHull ℝ _ hx, fun y hy ↦ ?_⟩)
    exact (hz.2 y hy).trans hle
  exact (lt_irrefl (a z)) (hsub hz.1)

lemma incidence_iff (e : Faces V ≃o Faces W) (A B : Faces V) {x y : Point}
    (hA : A.val = {x}) (hy : y ∈ (e A).val) :
    y ∈ (e B).val ↔ x ∈ B.val := by
  constructor
  · intro hy'
    let C : Faces W := ⟨(e A).val ∩ (e B).val,
      (e A).property.1.inter (e B).property.1, ⟨y, hy, hy'⟩⟩
    have ha : e.symm C ≤ A :=
      (e.symm.monotone (show C ≤ e A from Set.inter_subset_left)).trans_eq (e.symm_apply_apply A)
    have hb : e.symm C ≤ B :=
      (e.symm.monotone (show C ≤ e B from Set.inter_subset_right)).trans_eq (e.symm_apply_apply B)
    obtain ⟨z, hz⟩ := (e.symm C).property.2
    have hza : z ∈ A.val := ha hz
    have hzb : z ∈ B.val := hb hz
    rw [hA, Set.mem_singleton_iff] at hza
    exact hza ▸ hzb
  · intro hx
    have hab : A ≤ B := by
      change A.val ⊆ B.val
      rw [hA]
      exact Set.singleton_subset_iff.mpr hx
    exact (show (e A).val ⊆ (e B).val from e.monotone hab) hy

private def tail : Vec →ₗ[ℝ] Point := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)

lemma face_form (A : Faces W) :
    ∃ F : Form, ∀ w ∈ W, (w ∈ A.val → F (hom w) = 0) ∧ (w ∉ A.val → 0 < F (hom w)) := by
  obtain ⟨a, ha⟩ := A.property.1 A.property.2
  obtain ⟨z, hz⟩ := A.property.2
  let F : Form := a z • (LinearMap.proj (0 : Fin 5)) - a.toLinearMap.comp tail
  have he (x : Point) : F (hom x) = a z - a x := by
    change a z * 1 - a x = _
    rw [mul_one]
  refine ⟨F, fun w hw ↦ ?_⟩
  rw [ha] at hz ⊢
  rw [he]
  have hm := subset_convexHull ℝ (W : Set Point) hw
  constructor
  · exact fun h ↦ sub_eq_zero.mpr ((h.2 z hz.1).antisymm (hz.2 w hm))
  · intro hn
    exact sub_pos.mpr (lt_of_not_ge (fun hle ↦ hn ⟨hm, fun y hy ↦ (hz.2 y hy).trans hle⟩))

end Fourteen.Transfer
end
end

-- TransferShared
section
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen.Transfer

variable {n : ℕ}

def vertices (p : Fin n → Point) : Finset Point := Finset.univ.image p

@[simp] lemma coe_vertices (p : Fin n → Point) :
    (vertices p : Set Point) = Set.range p := by simp [vertices]

namespace Certificate

variable {F : Type} [Fintype F] (C : Certificate n F)
  {p : Fin n → Point} {L : F → Form}

theorem vertex_set (h : C.Realizes p L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = n := by
  constructor
  · unfold IsVertexSet
    rw [coe_vertices]
    exact ⟨C.full_dimensional h, C.extreme_points h⟩
  · exact (Finset.card_image_of_injective _ (C.points_injective h)).trans (by simp)

private lemma singletons (h : C.Realizes p L) (i : Fin n) :
    ∃ A : Faces (vertices p), A.val = {p i} := by
  refine ⟨⟨{p i}, ?_, Set.singleton_nonempty _⟩, rfl⟩
  rw [coe_vertices]
  exact C.singleton_face h i

omit [Fintype F] in
private lemma supports (h : C.Realizes p L) (f : F) :
    ∃ B : Faces (vertices p), ∀ i, p i ∈ B.val ↔ C.incident f i = true := by
  let S := {x ∈ convexHull ℝ (Set.range p) | L f (hom x) = 0}
  have he (i : Fin n) : p i ∈ S ↔ C.incident f i = true := by
    exact ⟨fun hi ↦ (C.slack_iff h f i).mp hi.2,
      fun hi ↦ ⟨subset_convexHull ℝ _ (Set.mem_range_self i), C.slack_zero h hi⟩⟩
  obtain ⟨i, hi⟩ := C.touches f
  refine ⟨⟨S, ?_, ⟨p i, (he i).mpr hi⟩⟩, he⟩
  rw [coe_vertices]
  apply exposed_cut
  rintro _ ⟨j, rfl⟩
  exact C.slack_nonneg h f j

theorem pattern_transfer (h : C.Realizes p L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin n → Point) (M : F → Form), (∀ i, w i ∈ W) ∧ C.Realizes w M := by
  choose A hA using C.singletons h
  choose B hB using C.supports h
  choose w hW hwA using fun i ↦ contains_generator (e (A i))
  choose M hM using fun f ↦ face_form (e (B f))
  refine ⟨w, M, hW, fun f i ↦ ?_⟩
  have hinc : w i ∈ (e (B f)).val ↔ C.incident f i = true :=
    (incidence_iff e (A i) (B f) (hA i) (hwA i)).trans (hB f i)
  split
  · next hi => exact (hM f (w i) (hW i)).1 (hinc.mpr hi)
  · next hi => exact (hM f (w i) (hW i)).2 (mt hinc.mp hi)

end Certificate
end Fourteen.Transfer
end
end

-- Transfer
section
noncomputable section

open NonrationalFourPolytopes

namespace Fourteen

namespace Transfer

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

theorem vertex_set (h : Pattern (hom ∘ p) L) :
    IsVertexSet (vertices p) ∧ (vertices p).card = 14 :=
  table.vertex_set h

theorem pattern_transfer (h : Pattern (hom ∘ p) L) {W : Finset Point}
    (e : Faces (vertices p) ≃o Faces W) :
    ∃ (w : Fin 14 → Point) (M : Fin 20 → Form), (∀ i, w i ∈ W) ∧ Pattern (hom ∘ w) M :=
  table.pattern_transfer h e

theorem rational_transfer (h : Pattern (hom ∘ p) L) {W : Finset Point}
    (hw : ∀ w ∈ W, ∀ k, ∃ q : ℚ, (q : ℝ) = w k)
    (e : Faces (vertices p) ≃o Faces W) : RationalModel := by
  obtain ⟨w, M, hW, hwM⟩ := pattern_transfer h e
  refine ⟨hom ∘ w, M, hwM, ?_⟩
  · intro i k
    refine Fin.cases ⟨1, ?_⟩ (fun a ↦ hw (w i) (hW i) a) k
    simp [hom]

end Transfer

theorem transfer_pattern {p : Fin 14 → Point} {L : Fin 20 → Form}
    (h : Pattern (fun i ↦ hom (p i)) L) (hn : ¬ RationalModel) : 14 ∈ vertexCounts := by
  obtain ⟨hv, hc⟩ := Transfer.vertex_set h
  refine ⟨Transfer.vertices p, hv, hc, ?_⟩
  rintro ⟨W, _, hw, ⟨e⟩⟩
  exact hn (Transfer.rational_transfer h hw e)

theorem transfer (hr : ∃ (p : Fin 14 → Point) (L : Fin 20 → Form),
    Pattern (fun i ↦ hom (p i)) L) (hn : ¬ RationalModel) : 14 ∈ vertexCounts := by
  obtain ⟨p, L, h⟩ := hr
  exact transfer_pattern h hn

end Fourteen
end
end

-- Solution
section
namespace NonrationalFourPolytopes

theorem fourteen : 14 ∈ vertexCounts :=
  Fourteen.transfer Fourteen.real_model Fourteen.no_rational

end NonrationalFourPolytopes
end

end XuModelFourteen

theorem Conjectures.ArxivProblems.NonrationalFourteen : (by
  classical
  exact
    let E := Fin 4 → ℝ
    let valid := fun V : Finset E => let P := convexHull ℝ (V : Set E)
    affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ = (V : Set E)
    let faces := fun V : Finset E => {S : Set E // IsExposed ℝ (convexHull ℝ (V : Set E)) S ∧ S.Nonempty}
    let bad := fun V : Finset E => valid V ∧ ¬ ∃ W : Finset E, valid W ∧ (∀ x ∈ W, ∀ i, ∃ q : ℚ, (q : ℝ) = x i) ∧ Nonempty (faces V ≃o faces W)
    ∃ V : Finset E, V.card ≤ 14 ∧ bad V) := by
  obtain ⟨V, valid, count, obstruction⟩ := XuModelFourteen.NonrationalFourPolytopes.fourteen
  exact ⟨V, le_of_eq count, valid, obstruction⟩
