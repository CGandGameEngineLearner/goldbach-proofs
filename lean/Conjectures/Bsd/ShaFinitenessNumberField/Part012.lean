import Conjectures.Bsd.ShaFinitenessNumberField.Part011
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P104
-- SPDX-License-Identifier: Apache-2.0

-- MatrixKit
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Jets.MatrixKit.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits NSA Pas EC

def LayoutV.safe {u : ParamV} {M : Type} (l : LayoutV u M) : Subgroup Gate where
  carrier := {g | ∀ x, l.mark (g x) = l.mark x}
  one_mem' := fun _ ↦ rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by
    rw [← hg (g⁻¹ x), ← Gate.mul_apply, mul_inv_cancel]
    rfl

namespace Jets

variable {u : ParamV} {M : Type}

open Classical in

def permV (D : ActDataV u) (l : LayoutV u M) (σ : D.script.Br) : Gate :=
  if σ ∈ D.arena.active then l.perm (D.arena.action σ).toEquiv else l.dummyGate

def tinyV (u : ParamV) : ℝ :=
  1 / u.P ^ (20 * Conjectures.Bsd.ShaAvCoarseV1.SAV.Param.A)

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def TriV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y)

def TotalV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    hval (W.fl y) + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

def OverflowV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    u.j D.n s none + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

structure SideV (X : D.script.R) : Prop extends Plain D.n W.port X where
  tri : TriV W X
  diag : ∀ x y g, X.coeff x y g ≠ 0 → W.fl x = W.fl y

variable (J : ArchKitV D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)

def StepV (X Y : D.script.R) : Prop :=
  (∃ (i : Fin u.cap) (e : Fin u.dim), ∃ P Q, SideV W P ∧ SideV W Q ∧
    Low D.n (tinyV u) (Y - (P * W.testO J l i (S.β (some i)) e * Q) * X)) ∨
  (∃ Q : D.script.R, OnPort W.port Q ∧ Q.Pure ∧ Q.Rat D.n ∧
    TriV W Q ∧ TotalV W Q ∧ OverflowV W (Y - Q * X))

structure CloseV (A B : D.script.R) : Prop where
  finalEligible : Eligible D.n l.safe B
  via : ∃ X : ℕ → D.script.R, X 0 = A ∧ X (2*u.dim*(u.cap+1)) = B ∧
    (∀ i, Eligible D.n l.safe (X i) ∧ TriV W (X i)) ∧
    (∀ i, i < 2*u.dim*(u.cap+1) → StepV W J l S (X i) (X (i+1)))

def GaugeBridgeV (B : D.script.Bop) {q : Nat.Primes} (w : FinEmb D.K q) : Prop :=
  ∃ X : D.script.Bop,
    (∀ σ, CloseV W J l S (B σ) (X σ)) ∧
    (∀ σ, At (D.script.emb w σ) (X σ)) ∧
    (¬ S.Involved w → X = B) ∧
    ∃ C : ℕ → D.script.Bop, (∀ r, (C r).Local w ∧ (C r).BlockConst w) ∧
      (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * W.gauge.G r) * X = W.gauge.G 0

structure EndpointV (σ : D.script.Br) (t : u.Index → u.Γ) (X : D.script.R) : Prop where
  eligible : Eligible D.n l.safe X
  onPool : OnPort W.pool X
  approx : ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
    Low D.n (tinyV u)
      (X * Op.gate (permV D l σ) * Op.gate (l.shift (fun m ↦ -(∑ i, S.β i m • t i))) -
        P * (Op.gate (l.shift (fun m ↦ -(S.β none m • t none))) *
          W.testF J l (S.β none) (t none)) * Q)

structure TranslateV (v : FinEmb D.K D.arena.p) (V : D.script.R) :
    Prop extends Plain D.n W.probe V where
  inv_pure : (Ring.inverse V).Pure
  here : At v V
  narrow : ∃ Q : D.script.R, Q.Local v ∧ Q.Pure ∧ (V - Q).DivAt D.n v (10*s*u.P) ∧
    ∀ x y g, Q.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y) + band D.n s

def PBridgeV (B : D.script.R) (v : FinEmb D.K D.arena.p) (σ : D.script.Br)
    (t : u.Index → u.Γ) : Prop :=
  ∃ X Y Z V : D.script.R,
    EndpointV W J l S σ t X ∧ At v X ∧
    CloseV W J l S B Y ∧ At v Y ∧
    CloseV W J l S X Z ∧ At v Z ∧
    TranslateV W v V ∧
    (Op.mask (Y8 W.probe (band D.n s)) * (V * Y - Z * V)).DivAt D.n v (10*s*u.P)

structure SpecsV (B : D.script.Bop) : Prop where
  eligible (σ) : Eligible D.n l.safe (B σ)
  onPool (σ) : OnPort W.pool (B σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (B σ)
  idle : S.z = 0 → ∀ σ, B σ = Op.gate ((permV D l σ)⁻¹)
  inactive : ∀ σ, σ ∉ D.arena.active → B σ = Op.gate ((permV D l σ)⁻¹)
  ram : ∀ q, D.arena.Hot q → ∀ w : FinEmb D.K q, GaugeBridgeV W J l S B w
  atP (σ) (v : FinEmb D.K D.arena.p) : At v (B σ)
  bridge : ∀ w σ t, S.Hit w σ t →
    PBridgeV W J l S (B σ) (D.script.emb w σ) σ t

structure MatrixKitV (D : ActDataV u) where
  arch : ArchKitV D.arena
  idle (M : Type) : ∃ S : SwitchV D.arena M, S.z = 0
  switch {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M) (S : SwitchV D.arena M) :
    ∃ B, SpecsV W arch l S B

end Jets
end OAI.NumberTheory.RFS
end
end

-- Arena
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.ArenaImpossible.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section

namespace OAI.NumberTheory.RFS

open OAI.NumberTheory.RankCircuits

def HasScalarKit {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K] (B : ArenaV u K) :=
  ∀ sp : Spectator, Nonempty (Jets.MatrixKitV ({ sp with K, arena := B } : ActDataV u))

class ArenaTheory : Prop where
  limit : ∃ C : ℝ, ∀ u : ParamV, C ≤ u.L →
    ∀ (K : Amb) [NumberField K] [IsGalois ℚ K] (B : ArenaV u K),
      HasScalarKit B → ∀ q : B.Offsets, ¬ B.Prepared q

end OAI.NumberTheory.RFS
end
end

-- Bounds
section
/- SPDX-License-Identifier: Apache-2.0
Uniform estimates for the higher-dimensional edge packets. -/

noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
variable (u : ParamV)

lemma h1 : 1 ≤ u.h := (by norm_num : (1 : ℝ) ≤ 1e95).trans u.ubh

lemma hL : u.h ≤ u.L := by
  change u.h ≤ u.h * 100
  exact le_mul_of_one_le_right u.h_pos.le (by norm_num)

lemma hP : u.h ≤ u.P := u.hL.trans u.LP

lemma yL : (u.Y : ℝ) + 1 ≤ u.L := by
  have ht : (1 : ℝ) ≤ (u.t : ℝ) := by exact_mod_cast (show 1 ≤ u.t from u.t_pos)
  have hy : (u.Y : ℝ) ≤ (u.t : ℝ) := by
    refine u.y_small.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1e-8 : ℝ) ≤ 1)
  change (u.Y : ℝ) + 1 ≤ Real.log (u.r : ℝ) * 100
  rw [u.r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith only [ht, hy, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : (0 : ℝ) ≤ u.t)]

lemma stepsL : (u.steps : ℝ) + 1 ≤ u.L :=
  (add_le_add_left (Nat.cast_le.mpr u.steps_bounds.2) _).trans u.yL

lemma dimL : (u.dim : ℝ) + 1 ≤ u.L :=
  (add_le_add_left (Nat.cast_le.mpr u.dim_bounds.2) _).trans u.yL

lemma gp : u.g ≤ u.P := by
  rw [g_eq]
  refine (mul_le_mul (b := u.L) ?_ u.hL u.h_pos.le u.L_pos.le).trans ?_
  · linarith only [u.stepsL]
  · simpa only [sq] using u.LpowP (n := 2) (by decide)

lemma div_g : u.g / u.h ≤ u.P := by
  rw [g_eq, mul_div_cancel_right₀ _ u.h_pos.ne']
  linarith only [u.stepsL,u.LP]

lemma div_gh : (u.g + u.h) / u.h ≤ u.P := by
  rw [g_eq, add_div, mul_div_cancel_right₀ _ u.h_pos.ne', div_self u.h_pos.ne']
  exact u.stepsL.trans u.LP

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma logarithm_two : u.P ^ 95 ≤ (u.d : ℝ) * Real.log 2 ∧
    (u.d : ℝ) * Real.log 2 ≤ u.P ^ 105 := by
  rw [u.d_real]
  have h := pow_nonneg u.P_pos.le 100
  constructor
  · have h₁ := u.coefP (i := 95) (j := 100) (c := 2) (by decide) (by norm_num)
    linarith only [h₁,h,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h]
  · have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    exact (mul_le_of_le_one_right h (by linarith only [he])).trans
      (pow_le_pow_right₀ u.P0 (by decide))

set_option maxRecDepth 20000 in
lemma edge_r_lt_W : u.r < u.W := by
  rw [W_dyadic,r_eq]
  apply pow_lt_pow_right₀ (by decide)
  have h : u.t ≤ u.big.t := Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)
  have ht := u.t_pos
  omega

set_option maxRecDepth 20000 in
lemma boundary_bound : (u.d : ℝ) * ((u.r : ℝ)/u.W) ≤ 1 / u.P ^ 59000 := by
  rw [u.W_real,u.d_real, ← mul_div_assoc]
  have hp := u.P_pos
  calc
    _ ≤ (u.P^100 * u.P) / u.P^60001 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u.XP (by positivity)) (by positivity)
    _ = 1/u.P^59900 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_succ, ← pow_add]
    _ ≤ 1/u.P^59000 := u.divP (by decide) (by norm_num)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end
