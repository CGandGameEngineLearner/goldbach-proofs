
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.LocalICConsistency
import Mathlib.Tactic.Ring


/-! Small-rank IC computations from the multisets of ranks in each interval. -/
noncomputable section
namespace LFInfra.SatakeIC.Regression

open Finset Polynomial IncidenceAlgebra

/-- The two possible rank-three intervals in the tests are distinguished by
their middle layer sizes. -/
inductive Shape where
  | boolean
  | bruhat

def profile (s : Shape) : ℕ → Multiset ℕ
  | 0 => ↑[0]
  | 1 => ↑[0,1]
  | 2 => ↑[0,1,1,2]
  | _ => match s with
    | .boolean => ↑[0,1,1,1,2,2,2,3]
    | .bruhat => ↑[0,1,1,2,2,3]

/-- Boolean characteristic polynomials and the type A₂ R-polynomials. -/
def Rpoly (s : Shape) (n : ℕ) : ℤ[X] :=
  match s, n with
  | .bruhat, 3 => (X - 1) * (X ^ 2 - X + 1)
  | _, r => (X - 1) ^ r

def Zpoly (s : Shape) (n : ℕ) : ℤ[X] :=
  match s, n with
  | .bruhat, 3 => 1 + 2 * X + 2 * X ^ 2 + X ^ 3
  | _, r => (1 + X) ^ r

theorem profile_R (s : Shape) {n : ℕ} (hn : n ≤ 3) :
    ((profile s n).map (Rpoly s)).sum = X ^ n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> cases s <;> simp [profile, Rpoly] <;> ring

theorem profile_Z (s : Shape) {n : ℕ} (hn : n ≤ 3) :
    ((profile s n).map (fun i => (X : ℤ[X]) ^ i)).sum = Zpoly s n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> cases s <;> simp [profile, Zpoly] <;> ring

variable {P : Type*} [PartialOrder P] [DecidableLE P] (w : Grading P) (s : Shape)

def rTable : Table P where
  toFun x y := if x ≤ y then Rpoly s (w.rank x y) else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

theorem rTable_apply {x y : P} (h : x ≤ y) : rTable w s x y = Rpoly s (w.rank x y) :=
  ite_eq_left h

theorem zeta_half : Half w (zeta ℤ[X]) := by
  refine ⟨fun _ => zeta_of_le le_rfl, fun x y h => ?_⟩
  simpa only [zeta_of_le h.le, natDegree_one, mul_zero] using w.rank_pos h

theorem bar_zeta {x y : P} (h : x ≤ y) : bar w (zeta ℤ[X]) x y = X ^ w.rank x y := by
  rw [bar_apply, zeta_of_le h, reflect_one]

variable [LocallyFiniteOrder P]

def Profiles : Prop :=
  ∀ x y, x ≤ y → w.rank x y ≤ 3 ∧
    (Icc x y).val.map (fun z => w.rank x z) = profile s (w.rank x y) ∧
    (Icc x y).val.map (fun z => w.rank z y) = profile s (w.rank x y)

variable {w s}

omit [DecidableLE P] in
theorem profile_sum {x y : P} {r : P → ℕ}
    (he : (Icc x y).val.map r = profile s (w.rank x y)) (p : ℕ → ℤ[X]) :
    (∑ z ∈ Icc x y, p (r z)) = ((profile s (w.rank x y)).map p).sum := by
  rw [← he, Multiset.map_map, sum_eq_multiset_sum]
  rfl

theorem zeta_right (h : Profiles w s) : bar w (zeta ℤ[X]) = rTable w s * zeta ℤ[X] := by
  refine IncidenceAlgebra.ext fun x y l => ?_
  obtain ⟨hn, hr, _⟩ := h x y l
  rw [bar_zeta w l, convolution, ← profile_R s hn, ← profile_sum hr]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hz
  rw [rTable_apply w s a, zeta_of_le b, mul_one]

theorem zeta_left (h : Profiles w s) : bar w (zeta ℤ[X]) = zeta ℤ[X] * rTable w s := by
  refine IncidenceAlgebra.ext fun x y l => ?_
  obtain ⟨hn, _, hr⟩ := h x y l
  rw [bar_zeta w l, convolution, ← profile_R s hn, ← profile_sum hr]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hz
  rw [rTable_apply w s b, zeta_of_le a, one_mul]

variable [Fintype P] [DecidableEq P]

/-- The actual output of the recursion, on every interval. -/
def Computation (w : Grading P) (s : Shape) : Prop :=
  let k := rTable w s
  let f := kls w .right k
  let g := kls w .left k
  Kernel w k ∧ f = zeta ℤ[X] ∧ g = zeta ℤ[X] ∧ bar w (Z k f g) = Z k f g ∧
    ∀ x y, x ≤ y → Z k f g x y = Zpoly s (w.rank x y)

theorem compute (h : Profiles w s) : Computation w s := by
  have hf := zeta_half w
  have hr := zeta_right h
  have hl := zeta_left h
  have hk : Kernel w (rTable w s) := (recover_right hf hr).symm ▸ (rightKernel_spec hf).1
  have rf := (kls_unique .right hk ⟨hf, hr⟩).symm
  have lg := (kls_unique .left hk ⟨hf, hl⟩).symm
  refine ⟨hk, rf, lg, kls_Z_symmetric hk, fun x y l => ?_⟩
  obtain ⟨hn,hrank,_⟩ := h x y l
  rw [rf, lg, (Z_forms hr hl).1, convolution, ← profile_Z s hn, ← profile_sum hrank]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hz
  rw [bar_zeta w a, zeta_of_le b, mul_one]

end LFInfra.SatakeIC.Regression
