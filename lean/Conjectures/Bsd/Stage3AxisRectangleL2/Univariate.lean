import Mathlib
import Conjectures.Bsd.ClosureStage3AxisFoundation
import Conjectures.Bsd.ClosureC05CouplingInputTheory.Coupling

noncomputable section
namespace Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof

open CategoryTheory Filter
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open Conjectures.Bsd.SeedEcTower.AG.Space
open Conjectures.Bsd.MegaC14C15.Mix Conjectures.Bsd.MegaC14C15.LitMult
open Conjectures.Bsd.C05Coupling.Kernel

variable {E : Curve} {a : ℕ}

variable (gs : GaugeSpec E) (x : Coord → Option KB) (P : E.Point KB)

theorem un_mem (c : Coord) :
    c.un E gs (x c) ∈ (c.deg • E.theta KB).sects := by
  unfold Coord.un
  apply ((c.deg • E.theta KB).sects.restrictScalars KB).smul_mem
  have den : c.den E KB ∈ (c.deg • E.theta KB).sects :=
    Line.pow_mem (E.sz_mem KB) _
  cases x c with
  | none => exact den
  | some b =>
    have num : c.num E KB ∈ (c.deg • E.theta KB).sects := by
      cases c
      · exact E.sx_mem KB
      · exact E.sy_mem KB
    exact Submodule.sub_mem _ num
      (((c.deg • E.theta KB).sects.restrictScalars KB).smul_mem b den)

theorem scale_ne (c : Coord) (b : Option KB) : c.factor E gs b ≠ 0 := by
  have h₁ : (gs.normScale .E : KB) ≠ 0 := Nat.cast_ne_zero.mpr (gs.normScale_pos .E).ne'
  have h₂ : (gs.denom b : KB) ≠ 0 := Nat.cast_ne_zero.mpr (gs.denom_pos _).ne'
  exact mul_ne_zero (pow_ne_zero _ h₁) h₂

theorem un_zero_iff (c : Coord) (b : Option KB) (Q : E.Point KB) :
    c.un E gs b (R := LR.self KB) Q.toProj = 0 ↔ c.label Q = b := by
  let ev := Fn.eval (X := E.X KB) (R := LR.self KB) Q.toProj
  change ev (c.factor E gs b • c.lin E b) = 0 ↔ _
  rw [map_smul]
  change c.factor E gs b * (ev (c.lin E b) : KB) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (scale_ne gs c b)]
  have nd : ev (c.num E KB) =
      (match c with | .X => Q.toProj.x | .Y => Q.toProj.y) := by cases c <;> rfl
  have dd : ev (c.den E KB) = Q.toProj.z ^ c.deg := map_pow ev (E.sz KB) _
  cases b with
  | none =>
    rw [Coord.lin, dd]
    cases c <;> cases Q <;>
      simp [Coord.deg, Coord.label, Curve.Point.toProj]
  | some b =>
    rw [Coord.lin, map_sub, map_smul, nd, dd]
    cases c with
    | X =>
      change Q.toProj.x - b * Q.toProj.z ^ 2 = 0 ↔ Coord.X.label Q = some b
      cases Q <;> simp [Coord.label, Curve.Point.toProj, sub_eq_zero]
    | Y =>
      change Q.toProj.y - b * Q.toProj.z ^ 3 = 0 ↔ Coord.Y.label Q = some b
      cases Q <;> simp [Coord.label, Curve.Point.toProj, sub_eq_zero]

theorem horiz_ne : Coord.X.un E gs (x .X) ≠ 0 := by
  cases h : x .X with
  | none =>
    intro hz
    unfold Coord.un at hz
    have e : Coord.X.lin E (none : Option KB) = 0 :=
      (smul_eq_zero.mp hz).resolve_left (scale_ne gs .X none)
    change E.sz KB ^ 2 = 0 at e
    have eq := congrArg (E.taylor (0 : E.Proj KB)) e
    rw [map_pow, Curve.taylor_zero_sz, map_zero] at eq
    exact (pow_ne_zero 2 PowerSeries.X_ne_zero) eq
  | some b =>
    intro hz
    have hy := (un_zero_iff gs .X (some b) 0).mp (by rw [hz] <;> rfl)
    have absurdLabel : (none : Option KB) = some b := hy
    cases absurdLabel

variable [CubeLaw] [Unary] [JetDivision]

def common (i : ℕ) : Prop := ∀ d : Coord, E.Van P.toProj i (d.un E gs (x d))

theorem bound {i : ℕ} (hi : common gs x P i) : i ≤ 2 := by
  by_contra! hn
  have h := Line.HasDiv.nsmul_theta (E := E) (F := KB) 2
  apply horiz_ne gs x
  exact h.eq_zero_of_van (show (2 : ℤ) < i by omega) (un_mem gs x .X) (hi .X)

theorem first_order : ∃ k : ℕ, k ≤ 2 ∧ common gs x P k ∧ ¬ common gs x P (k + 1) := by
  classical
  let S := (Finset.range 3).filter (common gs x P)
  have ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    intro d
    exact Curve.van_zero_order
  let k := S.max' ne
  have h := Finset.mem_filter.mp (show k ∈ S from S.max'_mem ne)
  refine ⟨k, bound gs x P h.2, h.2, ?_⟩
  intro hk
  have hlim : k + 1 ≤ 2 := bound gs x P hk
  exact (Nat.not_succ_le_self k) (S.le_max' (k+1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩))

def residualLine (r : ℕ) (c : Coord) :=
  c.deg • E.theta KB - r • E.thetaAt P.toProj

structure Factor where
  n : ℕ
  le : n ≤ 2
  q : Coord → (E.X KB).Fn
  mem : ∀ c, q c ∈ (residualLine P n c).sects
  eq : ∀ c, c.un E gs (x c) = E.zAt P.toProj ^ n * q c
  bpf : Bpf (q .X) (q .Y)

theorem factor (site : Site x P) : Nonempty (Factor gs x P) := by
  obtain ⟨n, hn, hv, hnext⟩ := first_order gs x P
  choose q hq eq using fun c => (hv c).divide (un_mem gs x c)
  refine ⟨⟨n, hn, q, hq, eq, (bpf_iff_point (hq .X) (hq .Y)).mpr ?_⟩⟩
  intro Q hx hy
  obtain ⟨y, rfl⟩ := (E.project KB).surjective Q
  have van (c : Coord) : q c (R := LR.self KB) y.toProj = 0 := by
    cases c
    · exact hx
    · exact hy
  have yp : y = P := by
    refine site y (fun c => (un_zero_iff gs c (x c) y).mp ?_)
    rw [eq c, Fn.mul_apply, van c, mul_zero]
  apply hnext
  intro c
  have h : E.Van P.toProj 1 (q c) := (Curve.van_one_iff_eval _ (hq c)).mpr (yp ▸ van c)
  rw [eq c]
  exact Curve.van_zAt_pow.mul h

end Conjectures.Bsd.MegaC14C15.Endpoint.W32.RectProof
end
