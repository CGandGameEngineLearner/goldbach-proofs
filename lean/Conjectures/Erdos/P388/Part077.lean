import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part072
import Conjectures.Erdos.P388.Part074
import Conjectures.Erdos.P388.Part076

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ProjBases
section FileProjBases
section
noncomputable section

namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D : ℕ}

theorem toBases_deg {i : Bool} {B : MvPolynomial Bool K} (hd : B.degreeOf i ≤ D) :
    Deg (row p i) ((D : ℝ) * (p : ℝ)^m) (toBases p m B) := by
  let v : Bool → ℝ := fun j => if j = i then 1 else 0
  have h : Deg v D B := by
    intro t ht
    have he := Nat.cast_le (α := ℝ) |>.mpr (degreeOf_le_iff.mp hd t ht)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    cases i <;> simpa [v] using he
  rw [mul_comm]
  refine (h.scaled (pow_nonneg (Nat.cast_nonneg p) m)).subst
    (fun c => by rw [toBases_C]; exact Deg.C le_rfl) (fun j => ?_)
  rw [toBases_X, Pi.smul_apply, smul_eq_mul, ← Nat.cast_pow]
  apply Deg.pow
  exact Deg.X (by simp [row, v, scaledWt, wt])

theorem toBases_en (B : MvPolynomial Bool K) :
    Deg (energy p) 0 (toBases p m B) := by
  have h : Deg 0 0 B := fun n _ => (weight_zero n).le
  refine h.subst (fun c => by rw [toBases_C]; exact Deg.C le_rfl) (fun i => ?_)
  rw [toBases_X, Pi.zero_apply]
  simpa [energy] using (Deg.X (w := energy p) (i := (i,(0 : Fin (m+1))))
    (R := K) le_rfl).pow (p ^ m)

open Consecutive.Elim

theorem atX_degree {R : K[X]} (hR : R.natDegree ≤ D) :
    (atX R).degreeOf false ≤ D := by
  refine (tower_X_le _).mp fun j => ?_
  rw [tower_atX, Polynomial.coeff_C]
  split
  · exact hR
  · simp

theorem atX_other (R : K[X]) : (atX R).degreeOf true ≤ 0 := by
  rw [← tower_Y_degree, tower_atX, Polynomial.natDegree_C]

theorem atY_degree {R : K[X]} (hR : R.natDegree ≤ D) :
    (atY R).degreeOf true ≤ D := by
  rw [← tower_Y_degree, tower_atY]
  exact Polynomial.natDegree_map_le.trans hR

theorem atY_other (R : K[X]) : (atY R).degreeOf false ≤ 0 := by
  refine (tower_X_le _).mp fun j => ?_
  rw [tower_atY, Polynomial.coeff_map, Polynomial.natDegree_C]

theorem atXY_degrees {R : K[X]} {d : ℕ} (hR : R.natDegree ≤ D) :
    (atX R * X true ^ d).degreeOf false ≤ D ∧
      (atX R * X true ^ d).degreeOf true ≤ d := by
  constructor
  · refine (degreeOf_mul_le ..).trans ?_
    simpa [degreeOf_X_of_ne] using
      Nat.add_le_add (atX_degree hR) (degreeOf_pow_le false (X true : MvPolynomial Bool K) d)
  · refine (degreeOf_mul_le ..).trans ?_
    simpa using Nat.add_le_add (atX_other R)
      (degreeOf_pow_le true (X true : MvPolynomial Bool K) d)

end Consecutive.WittGrid
end
end
end FileProjBases

-- Runs.ProjRect
section FileProjRect
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m n k l z : ℕ}

theorem scaled_of_rows {dx dy : ℝ} {f : WP Bool (m+1) K}
    (hx : Deg (row p false) (dx * (p:ℝ)^m) f)
    (hy : Deg (row p true) (dy * (p:ℝ)^m) f)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg (scaledWt p v) ((dx * v false + dy * v true) * (p:ℝ)^m) f := by
  have he : scaledWt (s := m+1) p v =
      v false • row p false + v true • row p true := by
    funext i
    rcases i with ⟨(_|_), j⟩ <;> simp [row, scaledWt]
  rw [he, add_mul, mul_comm dx, mul_comm dy, mul_assoc, mul_assoc (v true)]
  exact (hx.scaled (hv _)).add_weight (hy.scaled (hv _))

theorem deg_of_sides {B : MvPolynomial Bool K}
    (hx : B.degreeOf false ≤ k) (hy : B.degreeOf true ≤ l)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (k * v false + l * v true) B := by
  intro t ht
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool, add_comm]
  simpa only [nsmul_eq_mul] using add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeOf_le_iff.mp hx _ ht)) (hv false))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeOf_le_iff.mp hy _ ht)) (hv true))

theorem atXY_mul_side {A B : K[X]} (hx : A.natDegree ≤ k) (hy : B.natDegree ≤ l)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (k * v false + l * v true) (atX A * atY B) := by
  refine deg_of_sides ?_ ?_ hv
  · exact (degreeOf_mul_le ..).trans (by simpa using Nat.add_le_add (atX_degree hx) (atY_other B))
  · exact (degreeOf_mul_le ..).trans (by simpa using Nat.add_le_add (atX_other A) (atY_degree hy))

def fixedError (t VX VY : K[X]) (z : ℕ) : MvPolynomial Bool K :=
  atX (t + VX) * atY (Polynomial.X^z + VY) - atX t * X true ^ z

theorem fixedError_deg {t VX VY : K[X]} (ht : t.natDegree ≤ n)
    (hx : VX.natDegree ≤ n-k) (hy : VY.natDegree ≤ z-1)
    {v : Bool → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Deg v (max (↑(n-k : ℕ) * v false + z * v true)
        (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z) := by
  have he : fixedError t VX VY z = atX VX * atY (Polynomial.X ^ z + VY) + atX t * atY VY := by
    unfold fixedError
    rw [map_add, map_add, map_pow, show atY (Polynomial.X : K[X]) = X true by simp [atY]]
    ring
  rw [he]
  refine Deg.add ((atXY_mul_side hx ?_ hv).mono (le_max_left ..))
    ((atXY_mul_side ht hy hv).mono (le_max_right ..))
  exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le _)
    (hy.trans (Nat.sub_le ..))

end Consecutive.WittGrid
end
end
end FileProjRect

-- Runs.ProjLift
section FileProjLift
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k l b C₀ : ℕ}
  {g f : WP Bool (m+1) K} {B : MvPolynomial Bool K} {dx dy : ℝ}

structure TwoBounds (p : ℕ) (dx dy e : ℝ) (g : WP Bool (m+1) K) : Prop where
  deg : ∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
    Deg (scaledWt p v) ((dx * v false + dy * v true) * (p:ℝ)^m) g
  en : Deg (energy p) (e * (p:ℝ)^m) g

namespace TwoBounds
variable {u x y c : ℝ}

theorem of_rows (hx : Deg (row p false) (dx * (p:ℝ)^m) g)
    (hy : Deg (row p true) (dy * (p:ℝ)^m) g)
    (he : Deg (energy p) (u * (p:ℝ)^m) g) : TwoBounds p dx dy u g :=
  ⟨fun _ => scaled_of_rows hx hy, he⟩

theorem rows (h : TwoBounds p dx dy u g) :
    Deg (row p false) (dx * (p:ℝ)^m) g ∧ Deg (row p true) (dy * (p:ℝ)^m) g := by
  constructor
  · simpa [row] using h.deg (fun j => if j = false then 1 else 0) (fun j => by split <;> simp)
  · simpa [row] using h.deg (fun j => if j = true then 1 else 0) (fun j => by split <;> simp)

theorem mono (h : TwoBounds p dx dy u g) (hx : dx ≤ x) (hy : dy ≤ y) (hu : u ≤ c) :
    TwoBounds p x y c g :=
  ⟨fun v hv => (h.deg v hv).mono (by have := hv false; have := hv true; gcongr),
   h.en.mono (by gcongr)⟩

theorem mul (h : TwoBounds p dx dy u g) (h' : TwoBounds p x y c f) :
    TwoBounds p (dx+x) (dy+y) (u+c) (g*f) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [add_mul dx, add_mul dy, add_add_add_comm, add_mul]
    exact (h.deg v hv).mul (h'.deg v hv)
  · rw [add_mul]
    exact h.en.mul h'.en

theorem bases (hx : B.degreeOf false ≤ k) (hy : B.degreeOf true ≤ l) :
    TwoBounds p k l 0 (toBases p m B) :=
  of_rows (toBases_deg hx) (toBases_deg hy) (by rw [zero_mul]; exact toBases_en _)

theorem bases_mul (h : TwoBounds p D z e g) (hx : B.degreeOf false ≤ k)
    (hy : B.degreeOf true ≤ l) :
    TwoBounds p (↑(k+D : ℕ)) (↑(l+z : ℕ)) e (toBases p m B * g) := by
  simpa only [Nat.cast_add, zero_add] using (bases hx hy).mul h
end TwoBounds

variable [Fact p.Prime] [CharP K p]

structure Projected (p : ℕ) [Fact p.Prime] (D z e : ℕ) (f : WP Bool (m+1) K)
    (B : MvPolynomial Bool K) : Prop where
  ne : B ≠ 0
  degX : B.degreeOf false ≤ D
  degY : B.degreeOf true ≤ z
  coefficients : ∃ (S : Finset (Bool × Fin (m+1) →₀ ℕ))
      (u : (Bool → ℤ) → (Bool × Fin (m+1) →₀ ℕ) → WP Bool (m+1) K),
    (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
    (∀ r t, TwoBounds p D z e (u r t)) ∧
    ∀ r : Bool → ℤ,
      toBases p m (Elim.move (r false : K) (r true : K) B) =
      ∑ t ∈ S, u r t * atShift p r (invDeriv p t f)

theorem Witness.projected [PerfectRing K p] {ι : Type} {a : ℕ}
    {Z : ι → Bool → W p (m+1) K} (hf : Witness b C₀ dx dy Z f)
    (hC : C₀ ≤ a) (hx : dx ≤ k * (a : ℝ)) (hy : dy ≤ l * (a : ℝ))
    (hp : Projection.cap m a < p) :
    ∃ B, Projected p (k * Projection.cap m a) (l * Projection.cap m a)
      (Projection.cap m a) f B := by
  obtain ⟨B,S,u,hn,hx',hy',ht,hux,huy,hue,he⟩ := hf.project_shift hC hx hy hp
  refine ⟨B, hn, hx', hy', S, u, ht, fun r t => ?_, he⟩
  rw [Nat.cast_mul, Nat.cast_mul]
  exact TwoBounds.of_rows (hux r t) (huy r t) (hue r t)

omit [CharP K p] in

theorem Projected.lift {ι : Type*} [Fintype ι] (hB : Projected p D z e f B)
    (r : ι → Bool → ℤ) {T : MvPolynomial Bool K} {Q : ι → MvPolynomial Bool K}
    (hT : T = ∑ j, Q j * Elim.move (r j false : K) (r j true : K) B)
    (hx : ∀ j, (Q j).degreeOf false ≤ k) (hy : ∀ j, (Q j).degreeOf true ≤ l) :
    ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ u : (ι × ↥S) → WP Bool (m+1) K,
      (∀ t ∈ S, weight (wt p) t ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(k+D : ℕ)) (↑(l+z : ℕ)) e (u i)) ∧
      toBases p m T = ∑ i, u i * atShift p (r i.1) (invDeriv p i.2.val f) := by
  obtain ⟨S,v,ht,hv,he⟩ := hB.coefficients
  refine ⟨S, fun i => toBases p m (Q i.1) * v (r i.1) i.2.val, ht,
    fun i => (hv _ _).bases_mul (hx _) (hy _), ?_⟩
  rw [hT, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, he, Finset.mul_sum]
  simpa only [mul_assoc, Finset.attach_eq_univ] using
    (Finset.sum_attach S (fun t =>
      toBases p m (Q j) * (v (r j) t * atShift p (r j) (invDeriv p t f)))).symm

end Consecutive.WittGrid
end
end
end FileProjLift

-- Runs.ProjFixed
section FileProjFixed
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k n b C₀ : ℕ}
  {f : WP Bool (m+1) K} {B : MvPolynomial Bool K} {dx dy : ℝ}

def fixedShift (j : ℕ) (i : Bool) : ℤ := if i then 0 else j

@[simp] theorem fixedShift_x (j : ℕ) : fixedShift j false = j := rfl
@[simp] theorem fixedShift_y (j : ℕ) : fixedShift j true = 0 := rfl

variable [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
theorem cast_fin_injective (h : k ≤ p) :
    Function.Injective (fun i : Fin k => (i.val : K)) := by
  intro i j he
  exact Fin.ext (CharP.natCast_injOn_Iio K p (i.isLt.trans_le h) (j.isLt.trans_le h) he)

theorem Projected.fixed_sum (hB : Projected p D z e f B)
    (hp : D < p) (hk : 0 < k) (hkp : k ≤ p)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : K[X], ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (Fin (k+z) × ↥S) → WP Bool (m+1) K,
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ z-1 ∧ (z = 0 → VY = 0) ∧
      (∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
        Deg v (max (↑(n-k : ℕ) * v false + z * v true)
          (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z)) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(n+k+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)) ∧
      toBases p m (atX t * X true ^ z + fixedError t VX VY z) =
        ∑ i, R i * atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := by
  obtain ⟨VX,VY,d,u,hx,hy,h0,hd,hu,he⟩ := fixed_sum_mv B hB.ne hB.degX hB.degY
    (cast_fin_injective hp) hk (cast_fin_injective hkp) hn t ht
  let Q := fun j => atX (u j) * X true ^ d
  have hQ (j) : (Q j).degreeOf false ≤ n+k+z*D ∧ (Q j).degreeOf true ≤ z := by
    obtain ⟨h1,h2⟩ := atXY_degrees (d:=d) (hu j)
    exact ⟨h1, h2.trans hd⟩
  have hT : atX t * X true ^ z + fixedError t VX VY z =
      ∑ j : Fin (k+z), Q j *
        Elim.move (fixedShift j.val false : K) (fixedShift j.val true : K) B := by
    simpa [Q, fixedError] using he
  obtain ⟨S,R,ht',hR,he'⟩ := hB.lift (fun j : Fin (k+z) => fixedShift j.val) hT
    (fun j => (hQ j).1) (fun j => (hQ j).2)
  exact ⟨VX,VY,S,R,hx,hy,h0,fun _ => fixedError_deg ht hx hy,ht',hR,he'⟩

end Consecutive.WittGrid
end
end
end FileProjFixed

-- Runs.ProjEuclidean
section FileProjEuclidean
section
noncomputable section
namespace Consecutive.WittGrid

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.Elim
open Finsupp (weight)
open scoped Polynomial

variable {K : Type} [Field K] {p m D z e k l n : ℕ} [Fact p.Prime] [CharP K p]
  {f : WP Bool (m+1) K} {B : MvPolynomial Bool K}

theorem Projected.fixed_div (hB : Projected p D z e f B)
    (hp : D < p)
    (hn : (z+1)*D + k ≤ n) (t : K[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : K[X], ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (Fin (z+1) × ↥S) → WP Bool (m+1) K,
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ z-1 ∧ (z = 0 → VY = 0) ∧
      (∀ v : Bool → ℝ, (∀ i, 0 ≤ v i) →
        Deg v (max (↑(n-k : ℕ) * v false + z * v true)
          (n * v false + ↑(z-1 : ℕ) * v true)) (fixedError t VX VY z)) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑(n+z*D+D : ℕ)) (↑(z+z : ℕ)) e (R i)) ∧
      toBases p m (atX t * X true ^ z + fixedError t VX VY z) =
        ∑ i, R i * atShift p (fixedShift i.1.val) (invDeriv p i.2.val f) := by
  obtain ⟨VX,VY,d,u,hx,hy,h0,hd,hu,he⟩ := fixed_euclidean B hB.ne hB.degX hB.degY
    (cast_fin_injective hp) hn t ht
  let Q := fun j => atX (u j) * X true ^ d
  have hQ (j) : (Q j).degreeOf false ≤ n+z*D ∧ (Q j).degreeOf true ≤ z := by
    obtain ⟨h1,h2⟩ := atXY_degrees (d:=d) (hu j)
    exact ⟨h1, h2.trans hd⟩
  have hT : atX t * X true ^ z + fixedError t VX VY z =
      ∑ j : Fin (z+1), Q j *
        Elim.move (fixedShift j.val false : K) (fixedShift j.val true : K) B := by
    simpa [Q, fixedError] using he
  obtain ⟨S,R,ht',hR,he'⟩ := hB.lift (fun j : Fin (z+1) => fixedShift j.val) hT
    (fun j => (hQ j).1) (fun j => (hQ j).2)
  exact ⟨VX,VY,S,R,hx,hy,h0,fun _ => fixedError_deg ht hx hy,ht',hR,he'⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [CharP K p] in
theorem Projected.directions_div (hB : Projected p D z e f B) {r n : ι → ℕ}
    (L : ι → MvPolynomial Bool K) (P t : ι → K[X])
    (Q : κ → MvPolynomial Bool K)
    (o : κ → Bool → ℤ)
    (hp : (∏ i, Polynomial.aeval (L i) (P i)) =
      ∑ j, Q j * Elim.move (o j false : K) (o j true : K) B)
    (hx : ∀ j, (Q j).degreeOf false ≤ k)
    (hy : ∀ j, (Q j).degreeOf true ≤ l)
    (hmonic : ∀ i, (P i).Monic) (ht : ∀ i, (t i).natDegree ≤ n i)
    (hn : ∀ i, (P i).natDegree + r i ≤ n i) :
    ∃ E : MvPolynomial Bool K, ∃ S : Finset (Bool × Fin (m+1) →₀ ℕ),
      ∃ R : (κ × ↥S) → WP Bool (m+1) K,
      (∀ (w : Bool → ℝ) (a : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ a i) → (∀ i, Deg w (a i) (L i)) →
        0 ≤ δ → (∀ i, δ ≤ r i * a i) →
        Deg w (∑ i, n i * a i) (∏ i, Polynomial.aeval (L i) (t i)) ∧
          Deg w ((∑ i, n i * a i) - δ) E) ∧
      (∀ a ∈ S, weight (wt p) a ≤ 4 * (↑(m+1 : ℕ) : ℝ) * (p : ℝ)^m) ∧
      (∀ i, TwoBounds p (↑((∑ j, n j * degreeOf false (L j))+k+D : ℕ))
        (↑((∑ j, n j * degreeOf true (L j))+l+z : ℕ)) e (R i)) ∧
      toBases p m ((∏ i, Polynomial.aeval (L i) (t i)) + E) =
        ∑ i, R i * atShift p (o i.1) (invDeriv p i.2.val f) := by
  obtain ⟨E,R,he,hR,hE⟩ := Consecutive.Detect.single_directions L P t Q
    (fun j => Elim.move (o j false : K) (o j true : K) B) hp hmonic ht hn
  obtain ⟨S,U,hα,hU,hid⟩ := hB.lift o he (fun j => hR j false k (hx j))
    (fun j => hR j true l (hy j))
  exact ⟨E,S,U,hE,hα,hU,hid⟩

end Consecutive.WittGrid
end
end
end FileProjEuclidean

-- Runs.ProjTables
section FileProjTables
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K] {p m L J B B' : ℕ}
  {x y : σ}
  {A : Fin (L+1) → K[X]} {A' : Fin (J+1) → K[X]}

def blockTable (x y : σ) (A : Fin (L+1) → K[X]) (A' : Fin (J+1) → K[X])
    (i : Fin (L+1) × Fin (J+1)) : MvPolynomial σ K :=
  Polynomial.aeval (X x) (A i.1) * Polynomial.aeval (X y) (A' i.2)

theorem project_aeval (x : σ) (P : K[X]) :
    project (K:=K) p m (Polynomial.aeval (X x) P) =
      Polynomial.aeval (X (x,(0 : Fin (m+1))) ^ (p ^ m)) P := by
  induction P using Polynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [algebraMap_eq]

theorem project_blockTable (i : Fin (L+1) × Fin (J+1)) :
    project p m (blockTable x y A A' i) = tables p m x y A A' i := by
  rw [blockTable, map_mul, project_aeval, project_aeval]
  rfl

def powerBlocks (K : Type*) [Field K] (B : ℕ) (i : Fin (L+1)) : K[X] :=
  Polynomial.X ^ (i.val * B)

theorem powerBlocks_degree (i : Fin (L+1)) :
    (powerBlocks K B i).degree = ↑(i.val * B) := Polynomial.degree_X_pow _

theorem powerBlocks_table (i : Fin (L+1) × Fin (J+1)) :
    blockTable (K:=K) x y (powerBlocks K B) (powerBlocks K B') i =
      X x ^ (i.1.val * B) * X y ^ (i.2.val * B') := by
  simp [powerBlocks, blockTable]

variable {k l : ℕ} {e : ℝ} {w : Bool → ℝ} {f : WP Bool (m+1) K}

theorem decomp_rect (hp : 0 < p) (hw : ∀ i, 0 ≤ w i)
    (hL : k < (L+1)*B) (hJ : l < (J+1)*B')
    (hf : Consecutive.WittGrid.TwoBounds p k l e f) :
    Decomp p w ((B*w false + B'*w true + e*max (w false) (w true)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (X false ^ (i.1.val * B) * X true ^ (i.2.val * B'))) f := by
  have h0 : outside false true w = 0 := by
    funext i
    cases i <;> simp [outside]
  have hd : Deg (scaledWt p (outside false true w)) (0 * (p:ℝ)^m) f := by
    rw [h0, zero_mul, show scaledWt (s:=m+1) p (0 : Bool → ℝ) = 0 from
      funext fun _ => by simp [scaledWt]]
    exact fun t _ => (weight_zero t).le
  have h := decomp_bases hp (by decide : false ≠ true) hw
    (powerBlocks_degree (K:=K)) (powerBlocks_degree (K:=K)) hL hJ hf.rows.1 hf.rows.2 hd hf.en
  simp only [add_zero] at h
  simp_rw [← powerBlocks_table, project_blockTable]
  exact h

end Consecutive.Detect
end
end
end FileProjTables

-- Runs.ProjPull
section FileProjPull
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid
open scoped Polynomial

variable {σ : Type*} {K : Type} [Field K] {p m L J B B' k l n : ℕ}
  {w : σ → ℝ} {x y : σ} {e d dx dy : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

theorem digits_weight {θ : σ} {z : Fin n → σ} {a b : ℝ}
    (hx : ∀ i, w (z i) ≤ a) (hθ : w θ ≤ b) (hb : 0 ≤ b) :
    Deg w (a + ↑(n-1 : ℕ) * b) (digits θ z) := by
  refine Deg.sum fun i _ => (Deg.mul (Deg.X (hx i)) ((Deg.X hθ).pow _)).mono ?_
  gcongr
  exact Nat.le_sub_one_of_lt i.isLt

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
theorem pull_two (hf : TwoBounds p dx dy e f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : Deg w a (Q false)) (hy : Deg w b (Q true)) :
    Deg (scaledWt p w) ((dx * a + dy * b) * (p:ℝ)^m) (pull p Q f) := by
  let v : Bool → ℝ := fun i => if i then b else a
  apply pull_degree (hf.deg v (fun i => by cases i; exact ha; exact hb))
  intro i
  cases i
  · exact hx
  · exact hy

variable [DecidableEq σ]

theorem decomp_digits {A : Fin (L+1) → K[X]} {θ : σ} {z : Fin n → σ} {ω : ℝ}
    (hf : TwoBounds p k l e f)
    (hQx : Q false = X x) (hQy : Q true = digits θ z)
    (hθ : x ≠ θ) (hz : ∀ i, z i ≠ x ∧ z i ≠ θ)
    (hw : ∀ i, 0 ≤ w i) (hω : 0 ≤ ω) (hd : ∀ i, w (z i) ≤ ω)
    (hA : ∀ i, (A i).degree = ↑(i.val*B))
    (hL : k < (L+1)*B) (hJ : l*(n-1) < (J+1)*B') :
    Decomp p w ((B*w x + B'*w θ + l*ω + e*max (w x) (w θ)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (tables p m x θ A (powerBlocks K B' : Fin (J+1) → K[X]))
      (pull p Q f) := by
  have hp := (Fact.out : p.Prime).pos
  refine decomp_bases hp hθ hw hA powerBlocks_degree hL hJ ?_ ?_ ?_
    (pull_energy Q hf.en)
  · have h1 : Deg (onlyRow x) 1 (Q false) := by rw [hQx]; exact Deg.X (by simp [onlyRow])
    have h2 : Deg (onlyRow x) 0 (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=onlyRow x) (θ:=θ) (z:=z)
        (a:=0) (b:=0) (fun i => by simp [onlyRow, (hz i).1])
        (by simp [onlyRow, Ne.symm hθ]) le_rfl
    simpa using pull_two hf zero_le_one le_rfl h1 h2
  · have h1 : Deg (onlyRow θ) 0 (Q false) := by
      rw [hQx]
      exact Deg.X (by simp [onlyRow, hθ])
    have h2 : Deg (onlyRow θ) ↑(n-1 : ℕ) (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=onlyRow θ) (θ:=θ) (z:=z)
        (a:=0) (b:=1) (fun i => by simp [onlyRow, (hz i).2]) (by simp [onlyRow]) zero_le_one
    simpa only [mul_zero, zero_add, Nat.cast_mul] using
      pull_two hf le_rfl (Nat.cast_nonneg _) h1 h2
  · have h1 : Deg (outside x θ w) 0 (Q false) := by
      rw [hQx]
      exact Deg.X (by simp [outside])
    have h2 : Deg (outside x θ w) ω (Q true) := by
      rw [hQy]
      simpa using digits_weight (w:=outside x θ w) (θ:=θ) (z:=z)
        (a:=ω) (b:=0) (fun i => by simpa [outside, (hz i).1, (hz i).2] using hd i)
        (by simp [outside]) le_rfl
    simpa using pull_two hf le_rfl hω h1 h2

end Consecutive.Detect
end
end
end FileProjPull

-- Runs.ProjAxes
section FileProjAxes
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial OAI.NumberTheory.ABC.Witt Consecutive.WittGrid

variable {σ : Type*} [DecidableEq σ] {K : Type} [Field K]
  {p m L J B B' k l : ℕ} {w : σ → ℝ} {x y : σ} {e dx dy : ℝ}
  {f : WP Bool (m+1) K} {Q : Bool → MvPolynomial σ ℤ}

structure AxisCosts (Q : Bool → MvPolynomial σ ℤ) (x y : σ) (dx dy : ℝ)
    (k l : ℕ) : Prop where
  sideX : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    Deg (onlyRow x) a (Q false) ∧ Deg (onlyRow x) b (Q true) ∧ dx*a + dy*b ≤ k
  sideY : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    Deg (onlyRow y) a (Q false) ∧ Deg (onlyRow y) b (Q true) ∧ dx*a + dy*b ≤ l
  rest : ∀ v : σ → ℝ, ∀ i, Deg (outside x y v) 0 (Q i)

theorem AxisCosts.standard (hxy : x ≠ y)
    (hX : Q false = X x) (hY : Q true = X y)
    (hx : dx ≤ k) (hy : dy ≤ l) : AxisCosts Q x y dx dy k l := by
  refine ⟨⟨1,0,zero_le_one,le_rfl,?_,?_,by simpa⟩,
    ⟨0,1,le_rfl,zero_le_one,?_,?_,by simpa⟩, fun v i => ?_⟩
  · rw [hX]; exact Deg.X (by simp [onlyRow])
  · rw [hY]; exact Deg.X (by simp [onlyRow, Ne.symm hxy])
  · rw [hX]; exact Deg.X (by simp [onlyRow,hxy])
  · rw [hY]; exact Deg.X (by simp [onlyRow])
  · cases i
    · rw [hX]; exact Deg.X (by simp [outside])
    · rw [hY]; exact Deg.X (by simp [outside])

def linear (x y : σ) (a b : ℤ) : MvPolynomial σ ℤ :=
  C a * X x + C b * X y

omit [DecidableEq σ] in
theorem linear_deg {d : ℝ} (hx : w x ≤ d) (hy : w y ≤ d) (a b : ℤ) :
    Deg w d (linear x y a b) :=
  ((Deg.X hx).C_mul _).add ((Deg.X hy).C_mul _)

theorem AxisCosts.mix {a b : Bool → ℤ} (hQ : ∀ i, Q i = linear x y (a i) (b i))
    (hx : dx + dy ≤ k) (hy : dx + dy ≤ l) : AxisCosts Q x y dx dy k l := by
  have he (z : σ) (i : Bool) : Deg (onlyRow z) 1 (Q i) := by
    rw [hQ]
    exact linear_deg (by unfold onlyRow; split <;> simp)
      (by unfold onlyRow; split <;> simp) _ _
  refine ⟨⟨1,1,zero_le_one,zero_le_one,he _ _,he _ _,by simpa⟩,
    ⟨1,1,zero_le_one,zero_le_one,he _ _,he _ _,by simpa⟩, fun v i => ?_⟩
  rw [hQ]
  exact linear_deg (by simp [outside]) (by simp [outside]) _ _

variable [Fact p.Prime] [CharP K p]

theorem decomp_axes (hf : TwoBounds p dx dy e f)
    (hxy : x ≠ y) (hw : ∀ i, 0 ≤ w i) (hQ : AxisCosts Q x y dx dy k l)
    (hL : k < (L+1)*B) (hJ : l < (J+1)*B') :
    Decomp p w ((B*w x + B'*w y + e*max (w x) (w y)) * (p:ℝ)^m)
      (e * (p:ℝ)^m) (fun i : Fin (L+1) × Fin (J+1) =>
        project p m (X x ^ (i.1.val * B) * X y ^ (i.2.val * B'))) (pull p Q f) := by
  have hx : Deg (scaledWt p (onlyRow x)) (k * (p:ℝ)^m) (pull p Q f) := by
    obtain ⟨a,b,ha,hb,hx,hy,h⟩ := hQ.sideX
    exact (pull_two hf ha hb hx hy).mono (by gcongr)
  have hy : Deg (scaledWt p (onlyRow y)) (l * (p:ℝ)^m) (pull p Q f) := by
    obtain ⟨a,b,ha,hb,hx,hy,h⟩ := hQ.sideY
    exact (pull_two hf ha hb hx hy).mono (by gcongr)
  have hd : Deg (scaledWt p (outside x y w)) (0 * (p:ℝ)^m) (pull p Q f) := by
    simpa using pull_two hf le_rfl le_rfl (hQ.rest w false) (hQ.rest w true)
  have h := decomp_bases (Fact.out : p.Prime).pos hxy hw
    (powerBlocks_degree (K:=K)) (powerBlocks_degree (K:=K)) hL hJ hx hy hd
    (pull_energy _ hf.en)
  simp only [add_zero] at h
  simp_rw [← powerBlocks_table, project_blockTable]
  exact h

end Consecutive.Detect
end
end
end FileProjAxes

-- Runs.ProjForm
section FileProjForm
section
noncomputable section
namespace Consecutive.Detect

open MvPolynomial Consecutive.Elim Finset
open scoped Polynomial

variable {A k l : ℕ} {K : Type} [Field K]

def directionValue (x : Bool → ℤ) (ν : Direction A k l) : ℤ :=
  ν.val.1 * x false + ν.val.2 * x true

def directionForm (ν : Direction A k l) : MvPolynomial Bool ℤ :=
  linear false true ν.val.1 ν.val.2

def formProduct (n : Direction A k l → ℕ) : MvPolynomial Bool ℤ :=
  ∏ ν, ∏ i ∈ range (n ν), (directionForm ν + C (1 + (i:ℤ)))

def tPolynomial (K : Type) [Field K] (n : ℕ) : K[X] :=
  ∏ i ∈ range n, (Polynomial.X + Polynomial.C (1 + (i : K)))

theorem tPolynomial_degree (K : Type) [Field K] (n : ℕ) :
    (tPolynomial K n).natDegree ≤ n := by
  unfold tPolynomial
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    exact Polynomial.natDegree_mul_le_of_le ih (Polynomial.natDegree_X_add_C _).le

@[simp] theorem eval_directionForm (x : Bool → ℤ) (ν : Direction A k l) :
    eval x (directionForm ν) = directionValue x ν := by
  simp [directionForm, linear, directionValue]

theorem eval_formProduct (x : Bool → ℤ) (n : Direction A k l → ℕ) :
    eval x (formProduct n) = ∏ ν, raw (directionValue x ν) (n ν) := by
  simp only [formProduct, map_prod, map_add, eval_directionForm, eval_C, raw, add_assoc]

theorem eval_formProduct_shift (x u : Bool → ℤ) (n : Direction A k l → ℕ) :
    eval (x + u) (formProduct n) = ∏ ν, raw (directionValue x ν + directionValue u ν) (n ν) := by
  rw [eval_formProduct]
  refine prod_congr rfl fun ν _ => ?_
  congr 1
  simp only [directionValue, Pi.add_apply]
  ring

theorem lift_formProduct (K : Type) [Field K] (n : Direction A k l → ℕ) :
    liftPoly K (formProduct n) =
      ∏ ν, Polynomial.aeval (Direction.form K ν) (tPolynomial K (n ν)) := by
  simp [formProduct, tPolynomial, liftPoly, directionForm, linear, Direction.form, line]

end Consecutive.Detect
end
end
end FileProjForm
