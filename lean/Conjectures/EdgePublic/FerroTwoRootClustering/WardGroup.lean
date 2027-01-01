import Conjectures.EdgePublic.FerroTwoRootClustering.WardVar

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] {β t : ℝ}

def center (m : ℝ) (u : Col l) (i : X l) := spinValue (u i) - m

def line (c : X l → ℝ) (m : ℝ) (u : Col l) := ∑ i, c i * center m u i

def vert (e : Pairs l (J × Bool)) : Pairs l (J × Bool) where
  toFun x := e ((x.1.1,x.2),x.1.2)
  invFun x := (((e.symm x).1.1,(e.symm x).2),(e.symm x).1.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def twist (e : Pairs l (J × Bool)) : Pairs l (J × Bool) where
  toFun x := e ((x.1.1,x.2),if x.2 then !x.1.2 else x.1.2)
  invFun x := (((e.symm x).1.1,if (e.symm x).1.2 then !(e.symm x).2 else (e.symm x).2),
    (e.symm x).1.2)
  left_inv := by
    rintro ⟨⟨j,b⟩,d⟩
    cases d <;> simp
  right_inv := by
    intro x
    obtain ⟨⟨⟨j,b⟩,d⟩,rfl⟩ := e.surjective x
    cases b <;> simp

def coeff (e : Pairs l J) (c : X l → ℝ) (i : J) :=
  (c (e (i,false)) + c (e (i,true))) / 2

omit [Fintype J] in
lemma coeff_abs (e : Pairs l J) {c : X l → ℝ} (hc : ∀ i, |c i| ≤ 1) (i : J) :
    |coeff e c i| ≤ 1 := by
  rw [coeff,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (abs_add_le _ _).trans (add_le_add (hc (e (i,false))) (hc (e (i,true))))
  linarith

def rev (e : Pairs l (J × Bool)) (c : X l → ℝ) (i : J × Bool) :=
  -coeff e c (i.1,!i.2)

lemma pieces (e : Pairs l (J × Bool)) (c : X l → ℝ) (m : ℝ) (u : Col l) :
    line c m u = Disc.projection e m (rev e c) u +
      Disc.projection (vert e) m (coeff (vert e) c) u +
      Disc.projection (twist e) m (coeff (twist e) c) u := by
  rw [line, ← e.sum_comp]
  unfold Disc.projection
  simp only [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,center,rev,coeff,edgeSum,face,vert,twist,Equiv.coe_fn_mk,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  ring

lemma line_var (l : ℕ) (hl : Even (l+3)) (hb : 0 < β) (ht : 0 < t)
    (c : X l → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (∑ u, diagLaw l β t u * (line c (polar l β t) u)^2) ≤
      (1152/t) * Fintype.card (X l) := by
  obtain ⟨a,ha⟩ := hl
  let J := Fin (2*a^3)
  have hcard : Fintype.card ((J × Bool) × Bool) = Fintype.card (X l) := by
    rw [volume_card, V, ha]
    simp only [Fintype.card_prod, J, Fintype.card_fin, Fintype.card_bool]
    ring
  let e := Fintype.equivOfCardEq hcard
  let u1 := Disc.projection e (polar l β t) (rev e c)
  let u2 := Disc.projection (vert e) (polar l β t) (coeff (vert e) c)
  let u3 := Disc.projection (twist e) (polar l β t) (coeff (twist e) c)
  let rate := 16 * (16 * (Fintype.card (J × Bool):ℝ) / t)
  let w := diagLaw l β t
  have h1 : (∑ u, w u * (u1 u)^2) ≤ rate :=
    pair_var e hb ht _ (by intro i; rw [rev,abs_neg]; exact coeff_abs e hc _)
  have h2 : (∑ u, w u * (u2 u)^2) ≤ rate :=
    pair_var (vert e) hb ht _ (coeff_abs _ hc)
  have h3 : (∑ u, w u * (u3 u)^2) ≤ rate :=
    pair_var (twist e) hb ht _ (coeff_abs _ hc)
  calc
    _ ≤ ∑ u, 3 * (w u * (u1 u)^2 + w u * (u2 u)^2 + w u * (u3 u)^2) := by
      refine sum_le_sum fun u _ => ?_
      rw [pieces e]
      have hz : (u1 u + u2 u + u3 u)^2 ≤ 3 * ((u1 u)^2 + (u2 u)^2 + (u3 u)^2) := by
        nlinarith [sq_nonneg (u1 u-u2 u), sq_nonneg (u1 u-u3 u),sq_nonneg (u2 u-u3 u)]
      simp only [← mul_add, mul_left_comm (3:ℝ) (w u)]
      exact mul_le_mul_of_nonneg_left hz (Disc.mass_nonneg hb _ _)
    _ ≤ 3 * (rate + rate + rate) := by
      rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) (by norm_num)
    _ = _ := by
      rw [← hcard, Fintype.card_prod (J × Bool), Fintype.card_bool, Nat.cast_mul]
      unfold rate
      push_cast
      ring

end FTOD.Root.Ward
