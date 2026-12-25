import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M19Edge

/-!
ShaAV EdgeCollisionV port part 20/20 (1 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Collision ===
/- Modified from ShaFiniteness.Edge.Collision; see also credits in ShaFiniteness. -/


namespace OAI.NumberTheory.ShaFiniteness
namespace EdgeV
open OAI.NumberTheory.HeckeWeil.AR Ops

private structure Copy {u : ParamV} (p p' : PacketV u) (g : Gate) : Prop where
  m (x) : p'.m (g x) = p.m x
  b (x) : p'.b (g x) = p.b x

private lemma copy {u : ParamV} (p p' : PacketV u) : ∃ g, Copy p p' g := by
  obtain ⟨g, h⟩ := p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g, fun x => congrArg Prod.fst (h x), fun x => congrArg Prod.snd (h x)⟩

section
variable {u : ParamV} {p p' : PacketV u} {g : Gate} (h : Copy p p' g)
  {X : Type*} [Flags X] (m : Meter X) (q : Key u)
include h

private lemma copy_point (e) : m.act g (point m p q e) = point m p' q e :=
  m.act_f u.base g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [PacketV.tag, h.m, h.b])

private lemma copy_cell : ∀ c, m.act g (cell m p q c) = cell m p' q c
  | none => m.act_f u.base g (balanced p q 0) (balanced p' q 0)
      (by simp [joint, PacketV.tag, h.m, h.b])
  | some _ => copy_point h m q _

end

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketV u) (q : V → Key u)

private lemma invariant (p' : PacketV u) (e : Dir u) : T.digitV q p e = T.digitV q p' e := by
  obtain ⟨g,h⟩ := copy p p'
  have act : s.meter.act g (E T p q e) = E T p' q e := by
    simp only [E, ← T.law.act, copy_point h]
  rw [digit, digit, ← act, ← s.meter.act_f u.base g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u.base g p.full.balanced p'.full.balanced
      (by simp [PacketV.full_apply, h.m, h.b]),
    pair_gateAct, pair_gateAct]

private lemma collide :
    ∃ e : Dir u, IsEdgeV e ∧ |T.digitV q p e| ≤ 1 / u.P ^ 4 := by
  obtain ⟨fam, disj, -⟩ := PacketV.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j => copy p (fam j)
  let c (v : V) (i : Vertex u) := code (q v) (dir i)
  let x (v : V) := cell s.meter p (q v)
  have ray (i) : Edge.starV T c x (some i) = E T p q (dir i) :=
    congrArg T.phi (funext fun _ => cell_code ..)
  let D : Edge.StarsV T u.big u.Γ (Vertex u) := {
    code := c
    x := x
    center _ _ := cell_center ..
    gaussian v := cell_law s.meter p (q v) s.normalized
    diff v := cell_diff s.meter p (q v) s.normalized
    radius i := by rw [ray]; exact radius T p q i
    bits j := (fam j).bits
    disj := fun _ _ hij => Finset.disjoint_coe.mpr (disj hij)
    copy := g
    ch j v k := (copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  haveI := Thermal.packing.{1}
  have hg : u.g ≤ u.P := by
    rw [u.g_eq]; unfold ParamV.steps ParamV.stride Param.B
    have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
    have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
    have hYt : (u.Y : ℝ) ≤ u.t := by
      have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
      have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      rw [Real.rpow_one] at h2; exact h1.trans h2
    have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
    have hX1 : (1 : ℝ) ≤ u.X := ht1.trans htX
    have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
    have hdimX : (u.dim : ℝ) ≤ u.X := hdim.trans (hYt.trans htX)
    have hXt : (1e20 : ℝ) ≤ u.X := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big, htX]
    have hXP : u.X ^ 4 ≤ u.P := by rw [u.P_eq]; exact pow_le_pow_right₀ hX1 (by omega)
    push_cast
    have h1 : 100 * (1 + (u.dim : ℝ)) * 200000000 * (2 * (u.dim : ℝ)) * u.h ≤ 80000000000 * u.X ^ 3 := by
      have hs1 : (1 + (u.dim : ℝ)) ≤ 2 * u.X := by linarith only [hdimX, hX1]
      have h2 : (1 + (u.dim : ℝ)) * (u.dim : ℝ) * u.h ≤ (2 * u.X) * u.X * u.X := by
        have hdnn : (0 : ℝ) ≤ u.dim := Nat.cast_nonneg _
        have hhnn : 0 ≤ u.h := u.h_pos.le
        exact mul_le_mul (mul_le_mul hs1 hdimX hdnn (by linarith only [hX1])) hh hhnn (by nlinarith only [u.X_pos])
      nlinarith only [h2, pow_nonneg u.X_pos.le 3]
    have h2 : (80000000000 : ℝ) * u.X ^ 3 ≤ u.X ^ 4 := by nlinarith only [pow_pos u.X_pos 3, hXt]
    exact h1.trans (h2.trans hXP)
  obtain ⟨i,j,hij,h⟩ := D.collision hg log_card
  exact ⟨_, edge hij, digit_small T p q i j (by rw [← ray, ← ray]; exact h)⟩

end EdgeV

/-- Edge collision in tensor models. -/
instance edgeCollisionV : EdgeCollisionV where
  digit_eq T _ q p := EdgeV.invariant T p q
  collision T _ q p := EdgeV.collide T p q

end OAI.NumberTheory.ShaFiniteness

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Collision ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
