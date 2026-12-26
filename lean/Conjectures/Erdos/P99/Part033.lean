import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part003
import Conjectures.Erdos.P99.Part015
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part032

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Cert.Statement
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
def stepU (ws : List WaveCoef) (t : ℝ) (y : R2d) : ℝ := (ws.map fun w : WaveCoef => (w.W (e t) * w.E y).re).sum
theorem twoPath_wave (w : WaveCoef) (m : R2d) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    w.phi (m - Real.cos B • e t) (m + Real.cos B • e t) =
      ((w.W (e (t + B)) * w.E (m - (1 / 2 : ℝ) • e (t - B))).re + (w.W (e (t + B)) * w.E (m + (1 / 2 : ℝ) • e (t - B))).re +
        (w.W (e (t - B)) * w.E (m - (1 / 2 : ℝ) • e (t + B))).re + (w.W (e (t - B)) * w.E (m + (1 / 2 : ℝ) • e (t + B))).re) / 2 := by
  rw [w.phi_two_cos m t h0 h1, sub_eq_add_neg m, sub_eq_add_neg m, w.E_add, w.E_add, w.E_add, w.E_add, w.E_half, w.E_half, w.E_neg_half,
    w.E_neg_half]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring
theorem twoPath (ws : List WaveCoef) (m : R2d) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    tablePhi ws (m - Real.cos B • e t) (m + Real.cos B • e t) =
      (stepU ws (t + B) (m - (1 / 2 : ℝ) • e (t - B)) + stepU ws (t + B) (m + (1 / 2 : ℝ) • e (t - B)) +
        stepU ws (t - B) (m - (1 / 2 : ℝ) • e (t + B)) + stepU ws (t - B) (m + (1 / 2 : ℝ) • e (t + B))) / 2 := by
  induction ws with
  | nil => simp [tablePhi, stepU]
  | cons w ws ih =>
    simp only [tablePhi, stepU, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, twoPath_wave w m t h0 h1]
    ring
def kerS : List ℤ := [70, 139, 208, 276, 342, 407, 469, 530, 588, 643, 695, 743, 788, 829, 866, 899, 927, 951, 970, 985, 995, 999, 999, 995, 985,
  970, 951, 927, 899, 866, 829, 788, 743, 695, 643, 588, 530, 469, 407, 342, 276, 208, 139, 70]
def kerB (n : ℕ) : ℝ :=
  ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) /
    ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ)
def changed (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := w.c / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
  deg := w.deg
  α := fun j : ℕ => w.α j / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
  β := fun j : ℕ => w.β j / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
def derivSum (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : ℝ :=
  (ws.map fun w : WaveCoef => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (fun s : ℝ => w.W (e s)) t‖).sum
structure StepConst where
  a20 : ℝ
  a10 : ℝ
  a11 : ℝ
  a02 : ℝ
  a01 : ℝ
  c40 : ℝ
  c31 : ℝ
  c22 : ℝ
  c21 : ℝ
  c13 : ℝ
  c12 : ℝ
  c11 : ℝ
  c04 : ℝ
  c03 : ℝ
  c02 : ℝ
  c01 : ℝ
structure StepBounds (ws : List WaveCoef) (C : StepConst) : Prop where
  h20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ C.a20
  h10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ C.a10
  h11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.a11
  h02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.a02
  h01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.a01
  k40 : ∀ t : ℝ, derivSum (ws.map changed) 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum (ws.map changed) 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum (ws.map changed) 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum (ws.map changed) 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum (ws.map changed) 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum (ws.map changed) 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum (ws.map changed) 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum (ws.map changed) 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum (ws.map changed) 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum (ws.map changed) 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum (ws.map changed) 0 1 t ≤ C.c01
namespace StepConst
variable (C : StepConst)
def d4 (r : ℝ) : ℝ :=
  C.c40 + 4 * (2 * r) * C.c31 + 6 * ((2 * r) ^ 2 * C.c22 + (2 * r) * C.c21) +
    4 * ((2 * r) ^ 3 * C.c13 + 3 * (2 * r) ^ 2 * C.c12 + (2 * r) * C.c11) +
    ((2 * r) ^ 4 * C.c04 + 6 * (2 * r) ^ 3 * C.c03 + 7 * (2 * r) ^ 2 * C.c02 + (2 * r) * C.c01)
def d4tot (R : ℝ) : ℝ := 3 * (C.d4 (1 / 2) + C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))))
def s0 : ℝ := C.a20 + C.a02 + C.a01
def l0 : ℝ := 2 * (C.a10 + C.a01)
def g2 : ℝ := 2 * C.s0 + 4 * C.a11
def g4 : ℝ := 2 * C.d4 (1 / 2)
end StepConst
def excess (α A₁ A₂ : ℝ) : ℝ := 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) - √3 / 4
def Claim (Φ : R2d → R2d → ℝ) (α A₁ A₂ m : ℝ) : Prop :=
  ∀ (O : R2d) (ω : ℝ), circSum Φ O ω α A₁ (π - A₁ - A₂) ≤ excess α A₁ A₂ - m
def ang (n : ℕ) : ℝ := π / 6 * ((n : ℝ) / 2 ^ 20)
def NClaim (Φ : R2d → R2d → ℝ) (a b₁ b₂ : ℕ) (m : ℝ) : Prop :=
  Claim Φ (π / 6 + ang a) (π / 6 + ang a + ang b₁) (π / 6 + ang a + ang b₂) m
def CubicLE (f : ℤ → ℝ) (c : ℝ) : Prop :=
  ∀ j : ℤ, f j ≤ c ∧
    -2 * f (j - 1) + 33 * f j + 6 * f (j + 1) - f (j + 2) ≤ 36 * c ∧
    -5 * f (j - 1) + 54 * f j + 27 * f (j + 1) - 4 * f (j + 2) ≤ 72 * c ∧
    -f (j - 1) + 9 * f j + 9 * f (j + 1) - f (j + 2) ≤ 16 * c ∧
    -4 * f (j - 1) + 27 * f j + 54 * f (j + 1) - 5 * f (j + 2) ≤ 72 * c ∧
    -f (j - 1) + 6 * f j + 33 * f (j + 1) - 2 * f (j + 2) ≤ 36 * c
def gridPt (x y : ℕ) : R2d := ((x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)
def gridVal (ws : List WaveCoef) (α A₁ A₂ ω₀ : ℝ) (n x y : ℕ) (j : ℤ) : ℝ :=
  circSum (tablePhi (ws.map changed)) (gridPt x y) (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂) - excess α A₁ A₂
def GridClaim (ws : List WaveCoef) (α A₁ A₂ : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ ω₀ : ℝ, ∀ x y : ℕ, x < 48 → y < 48 → CubicLE (gridVal ws α A₁ A₂ ω₀ n x y) c
def turnErr (C : StepConst) (R : ℝ) (n : ℕ) : ℝ := 3 / 128 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot R
def GridMargin (ws : List WaveCoef) (C : StepConst) (a b₁ b₂ : ℕ) (m : ℝ) : Prop :=
  ∃ (n : ℕ) (c : ℝ), 0 < n ∧ GridClaim ws (π / 6 + ang a) (π / 6 + ang a + ang b₁) (π / 6 + ang a + ang b₂) n c ∧
    c + turnErr C (circR (π / 6 + ang a)) n ≤ -m
def boundB (C : StepConst) (R : ℝ) : ℝ :=
  8 * C.s0 + (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) + 8 * C.a02 * R ^ 2 + 8 * C.a01 * R
def sideCost (C : StepConst) (c H K c' H' K' : ℝ) : ℝ :=
  let ε : ℝ := H ^ 2 / (1 - c ^ 2)
  let P : ℝ := 2 * (1 + ε)
  let V : ℝ := c' ^ 2 + H' ^ 2
  C.s0 * P + 8 * C.a02 * V + 4 * C.a11 * √(P * (2 * V + P / 4)) + C.l0 * ((K + c * ε) / √(1 - c ^ 2)) +
    4 * C.a01 * √(max c' K' ^ 2 + 4 * H' ^ 2)
def longCost (C : StepConst) (c P Q : ℝ) : ℝ :=
  let near : ℝ := 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q
  if c < 1 then min near (C.g2 * P ^ 2 / (1 - c ^ 2) + C.l0 * ((Q + c * P ^ 2 / (1 - c ^ 2)) / √(1 - c ^ 2))) else near
def boundA (C : StepConst) (α₀ α₁ u v s₀ s₁ : ℝ) : ℝ :=
  let R : ℝ := circR α₀
  let c₁ : ℝ := R * Real.sin (α₀ + u)
  let c₂ : ℝ := R * Real.sin (α₀ + v)
  let H₁ : ℝ := 2 * R ^ 2 * Real.sin u
  let H₂ : ℝ := 2 * R ^ 2 * Real.sin v
  let K₁ : ℝ := 8 * R ^ 3 * Real.cos α₀ * Real.sin u
  let K₂ : ℝ := 8 * R ^ 3 * Real.cos α₀ * Real.sin v
  let c₃ : ℝ := R * (if 2 * α₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * α₀ + s₁ then 1 else max (Real.sin (2 * α₀ + s₀)) (Real.sin (2 * α₀ + s₁)))
  let P : ℝ := (if α₁ + s₁ ≤ π / 2 then Real.sin (α₁ + s₁) else 1) + 2 * R ^ 2 * Real.cos α₀ * Real.sin (min s₁ (π / 2))
  let Q : ℝ := max (Real.cos (α₀ + s₀)) (4 * R ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (α₁ + s₁))
  longCost C c₃ P Q + sideCost C c₁ H₁ K₁ c₂ H₂ K₂ + sideCost C c₂ H₂ K₂ c₁ H₁ K₁ +
    (2 * (K₁ * c₂ + 2 * H₁ * H₂ + c₁ * K₂) + 8 * (H₁ * c₂ + c₁ * H₂) * max 0 (-Real.cos (2 * α₁ + s₁)))
def boundTip (C : StepConst) : ℝ := 0.57 * C.s0 + 0.82 * C.a02 + 1.8 * C.a11 + 0.5 * C.l0 + 1.7 * C.a01 + 0.115 * C.g2 + 0.5
structure Box where
  a₀ : ℕ
  a₁ : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
namespace Box
variable (C : StepConst) (B : Box)
def Inside : Prop :=
  B.a₀ < B.a₁ ∧ B.u₀ < B.u₁ ∧ B.v₀ < B.v₁ ∧ 3 * B.a₁ + B.u₁ + B.v₁ ≤ 3 * 2 ^ 20 ∧ B.a₀ + B.u₁ < 2 * 2 ^ 20 ∧ B.a₀ + B.v₁ < 2 * 2 ^ 20
def Outside : Prop := (0 < B.u₀ ∧ B.v₁ ≤ B.u₀) ∨ (0 < B.v₀ ∧ 3 * 2 ^ 20 ≤ 3 * B.a₀ + B.u₀ + 2 * B.v₀)
def lossA : ℝ := ang (B.a₁ - B.a₀) ^ 2 / 8 *
  boundA C (π / 6 + ang B.a₀) (π / 6 + ang B.a₁) (ang B.u₁) (ang B.v₁) (ang B.u₀ + ang B.v₀) (ang B.u₁ + ang B.v₁)
def faceB : ℝ := max (boundB C (circR (π / 6 + ang B.a₀))) (boundB C (circR (π / 6 + ang B.a₁)))
def lossU : ℝ := ang (B.u₁ - B.u₀) ^ 2 / 8 * B.faceB C
def lossV : ℝ := ang (B.v₁ - B.v₀) ^ 2 / 8 * B.faceB C
end Box
inductive Tree where
  | out : Tree
  | tip : Tree
  | leaf : Tree
  | zero : Tree
  | cutA (x : ℕ) (l r : Tree) : Tree
  | cutU (x : ℕ) (l r : Tree) : Tree
  | cutV (x : ℕ) (l r : Tree) : Tree
def Tree.OK (cl : ℕ → ℕ → ℕ → ℝ → Prop) (C : StepConst) (w : ℕ) : Tree → Box → Prop
  | .out, B => B.Outside
  | .tip, B => 2 ^ 20 ≤ B.a₀ + w
  | .leaf, B => B.Inside ∧ ∀ a ∈ ([B.a₀, B.a₁] : List ℕ), ∀ u ∈ ([B.u₀, B.u₁] : List ℕ), ∀ v ∈ ([B.v₀, B.v₁] : List ℕ),
      cl a u v (B.lossA C + B.lossU C + B.lossV C)
  | .zero, B => B.Inside ∧ B.a₀ = 0 ∧ B.u₀ = 0 ∧ B.v₀ = 0 ∧
      cl B.a₁ 0 0 (4 * B.lossA C) ∧ cl 0 B.u₁ 0 (4 * B.lossU C) ∧ cl 0 0 B.v₁ (4 * B.lossV C) ∧
      cl B.a₁ B.u₁ 0 (4 * (B.lossA C + B.lossU C)) ∧ cl B.a₁ 0 B.v₁ (4 * (B.lossA C + B.lossV C)) ∧
      cl 0 B.u₁ B.v₁ (4 * (B.lossU C + B.lossV C)) ∧ cl B.a₁ B.u₁ B.v₁ (4 * (B.lossA C + B.lossU C + B.lossV C))
  | .cutA x l r, B => l.OK cl C w { B with a₁ := x } ∧ r.OK cl C w { B with a₀ := x }
  | .cutU x l r, B => l.OK cl C w { B with u₁ := x } ∧ r.OK cl C w { B with u₀ := x }
  | .cutV x l r, B => l.OK cl C w { B with v₁ := x } ∧ r.OK cl C w { B with v₀ := x }
def root : Box := ⟨0, 2 ^ 20, 0, 3 * 2 ^ 19, 0, 3 * 2 ^ 19⟩
def tipNeed (C : StepConst) (w : ℕ) : ℝ :=
  (3 * ang w) ^ 2 * (boundTip C / 2 + boundB C (circR (π / 6 + ang (2 ^ 20 - w))) / 36)
def TipOK (cl : ℕ → ℕ → ℕ → ℝ → Prop) (C : StepConst) (w : ℕ) : Prop :=
  0 < w ∧ w ≤ 2 ^ 8 ∧ cl (2 ^ 20 - w) 0 0 (tipNeed C w) ∧ cl (2 ^ 20 - w) 0 w (tipNeed C w) ∧ cl (2 ^ 20 - w) w w (tipNeed C w)
def Certificate (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∃ (w : ℕ) (T : Tree), TipOK (GridMargin ws C) C w ∧ T.OK (GridMargin ws C) C w root
def ClaimSymm (Φ : R2d → R2d → ℝ) : Prop := ∀ α A₁ A₂ m : ℝ, Claim Φ α A₁ A₂ m → Claim Φ α A₂ A₁ m
def Soundness : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), (∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) → StepBounds ws C → ClaimSymm (tablePhi ws) →
    Certificate ws C → SortedCert (tablePhi ws)
def TurnLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ (α A₁ A₂ ω₀ c : ℝ) (O : R2d) (n : ℕ), 0 < n → AngleShape α A₁ A₂ (π - A₁ - A₂) →
    CubicLE (fun j : ℤ => circSum (tablePhi (ws.map changed)) O (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂)) c →
    ∀ ω : ℝ, circSum (tablePhi (ws.map changed)) O ω α A₁ (π - A₁ - A₂) ≤ c + turnErr C (circR α) n
def PositionLemma (ws : List WaveCoef) : Prop :=
  (∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) → ∀ α A₁ A₂ ω c : ℝ,
    (∀ x y : ℕ, x < 48 → y < 48 → circSum (tablePhi (ws.map changed)) (gridPt x y) ω α A₁ (π - A₁ - A₂) ≤ c) →
    ∀ O : R2d, circSum (tablePhi ws) O ω α A₁ (π - A₁ - A₂) ≤ c
def LineBLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ α A₂ p q m₀ m₁ : ℝ, π / 6 ≤ α → α ≤ p → p < q → α ≤ A₂ → q + A₂ + α ≤ π →
    Claim (tablePhi ws) α p A₂ m₀ → Claim (tablePhi ws) α q A₂ m₁ → ∀ x : ℝ, p ≤ x → x ≤ q →
    Claim (tablePhi ws) α x A₂ (((q - x) * m₀ + (x - p) * m₁) / (q - p) - boundB C (circR α) * ((x - p) * (q - x)) / 2)
def LineALemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ α₀ α₁ b₁ b₂ u v s₀ s₁ m₀ m₁ : ℝ, π / 6 ≤ α₀ → α₀ < α₁ → 0 ≤ b₁ → b₁ ≤ u → 0 ≤ b₂ → b₂ ≤ v → 0 ≤ s₀ → s₀ ≤ b₁ + b₂ → b₁ + b₂ ≤ s₁ →
    α₀ + u < π / 2 → α₀ + v < π / 2 → 3 * α₁ + s₁ ≤ π →
    Claim (tablePhi ws) α₀ (α₀ + b₁) (α₀ + b₂) m₀ → Claim (tablePhi ws) α₁ (α₁ + b₁) (α₁ + b₂) m₁ → ∀ α : ℝ, α₀ ≤ α → α ≤ α₁ →
    Claim (tablePhi ws) α (α + b₁) (α + b₂)
      (((α₁ - α) * m₀ + (α - α₀) * m₁) / (α₁ - α₀) - boundA C α₀ α₁ u v s₀ s₁ * ((α - α₀) * (α₁ - α)) / 2)
def TipLineLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ σ₁ t₁ t₂ m : ℝ, 0 < σ₁ → σ₁ ≤ 1 / 1000 → 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 - t₁ - t₂ →
    Claim (tablePhi ws) (π / 3 - σ₁ / 3) (π / 3 - σ₁ / 3 + σ₁ * t₁) (π / 3 - σ₁ / 3 + σ₁ * t₂) m → ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₁ →
    Claim (tablePhi ws) (π / 3 - σ / 3) (π / 3 - σ / 3 + σ * t₁) (π / 3 - σ / 3 + σ * t₂) (σ / σ₁ * m - boundTip C * (σ * (σ₁ - σ)) / 2)
def constR : StepConst where
  a20 := 12.5
  a10 := 0.859
  a11 := 5.88
  a02 := 8.89
  a01 := 1.407
  c40 := 3468
  c31 := 1403
  c22 := 794
  c21 := 92.8
  c13 := 454
  c12 := 49.1
  c11 := 5.98
  c04 := 609
  c03 := 69
  c02 := 9.02
  c01 := 1.421
def constA : StepConst where
  a20 := 10.75
  a10 := 0.772
  a11 := 5.445
  a02 := 10.66
  a01 := 1.54
  c40 := 3353
  c31 := 1255
  c22 := 664
  c21 := 78.2
  c13 := 442
  c12 := 46.9
  c11 := 5.57
  c04 := 841
  c03 := 90.4
  c02 := 10.9
  c01 := 1.563
theorem small_R : ∀ w ∈ tableR.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 := by
  have h : ∀ r ∈ tableR, r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
theorem small_A : ∀ w ∈ tableA.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 := by
  have h : ∀ r ∈ tableA, r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr
theorem existsWave_of_certificates (hs : Soundness) (bR : StepBounds (tableR.map IntWave.toCoef) constR)
    (bA : StepBounds (tableA.map IntWave.toCoef) constA) (sR : ClaimSymm phiR) (sA : ClaimSymm phiA)
    (cR : Certificate (tableR.map IntWave.toCoef) constR) (cA : Certificate (tableA.map IntWave.toCoef) constA) : ExistsWave 0.2044 :=
  existsWave_of_sortedCert (hs _ _ small_R bR sR cR) (hs _ _ small_A bA sA cA)
end
end E99Hoop.PairCert
end

section -- E99Hoop.Slim.S05.W15b198
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S05.W15b198
noncomputable section
def tableR : List IntWave := [
  ⟨-1, 0, (19184, 8197), [(-4814, -1702), (-743, -465), (137, -282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨1, 1, (19184, 8197), [(4814, 1702), (743, 465), (-137, 282)], [(-11023, -7293), (-4826, -821), (-589, -153)]⟩,
  ⟨0, 1, (25488, -16762), [(0, 0), (0, 0), (0, 0)], [(-36615, 5921), (-15103, 3120), (-5299, -1496)]⟩,
  ⟨-2, -1, (0, 787), [(4969, 0), (991, 0), (-960, 0)], [(0, -5432), (0, -2369), (0, -1085)]⟩,
  ⟨-1, 1, (2457, 1343), [(-6, -2834), (1375, 349), (381, -72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨1, 2, (2457, 1343), [(6, 2834), (-1375, -349), (-381, 72)], [(-808, -8282), (-1365, -1819), (635, -584)]⟩,
  ⟨-2, 0, (1326, 250), [(-584, 536), (-639, 205), (-194, -198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨2, 2, (1326, 250), [(584, -536), (639, -205), (194, 198)], [(1782, -3912), (769, 170), (203, -9)]⟩,
  ⟨0, 2, (720, -1226), [(0, 0), (0, 0), (0, 0)], [(-9835, -6968), (596, -3653), (319, -554)]⟩,
  ⟨-3, -1, (-186, 72), [(-1587, 269), (1281, 29), (527, 279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨3, 2, (-186, 72), [(1587, -269), (-1281, -29), (-527, -279)], [(-382, 1674), (1118, -72), (-587, -14)]⟩,
  ⟨-2, 1, (79, 596), [(185, -285), (136, 215), (-40, 649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨2, 3, (79, 596), [(-185, 285), (-136, -215), (40, -649)], [(2516, -1601), (-136, -925), (-18, 242)]⟩,
  ⟨-1, 2, (644, 508), [(694, 664), (-640, 355), (97, -181)], [(2021, -2626), (701, -405), (-4, 383)]⟩,
  ⟨1, 3, (644, 508), [(-694, -664), (640, -355), (-97, 181)], [(2021, -2626), (701, -405), (-4, 383)]⟩]
def tableA : List IntWave := [
  ⟨0, 1, (0, 19696), [(6400, 0), (3697, 0), (2817, 0)], [(0, -10742), (0, -3964), (0, -2564)]⟩,
  ⟨1, 1, (21744, -11179), [(-3020, 1342), (-1086, 1744), (-500, -100)], [(-9951, -699), (-131, 1836), (817, 1100)]⟩,
  ⟨1, 0, (21744, -11179), [(3020, -1342), (1086, -1744), (500, 100)], [(-9951, -699), (-131, 1836), (817, 1100)]⟩,
  ⟨1, 2, (240, 364), [(510, -1620), (1345, 1159), (366, 843)], [(-1765, -1694), (-1311, -961), (-553, -434)]⟩,
  ⟨1, -1, (240, 364), [(-510, 1620), (-1345, -1159), (-366, -843)], [(-1765, -1694), (-1311, -961), (-553, -434)]⟩,
  ⟨2, 1, (5969, 297), [(0, 0), (0, 0), (0, 0)], [(-6628, -6170), (-3255, -499), (-860, -612)]⟩,
  ⟨0, 2, (0, 1165), [(-976, 0), (-2149, 0), (-1058, 0)], [(0, -3139), (0, -1896), (0, -234)]⟩,
  ⟨2, 2, (1874, -1141), [(37, -1698), (-729, -803), (122, -169)], [(-5462, -1478), (654, 1660), (-834, 142)]⟩,
  ⟨2, 0, (1874, -1141), [(-37, 1698), (729, 803), (-122, 169)], [(-5462, -1478), (654, 1660), (-834, 142)]⟩,
  ⟨1, 3, (116, -31), [(1511, 1891), (-415, -1297), (-117, -272)], [(2557, -656), (2115, 1650), (-595, -185)]⟩,
  ⟨1, -2, (116, -31), [(-1511, -1891), (415, 1297), (117, 272)], [(2557, -656), (2115, 1650), (-595, -185)]⟩,
  ⟨2, 3, (196, 510), [(-20, 945), (-387, -451), (255, 539)], [(370, -1633), (-111, -731), (452, -307)]⟩,
  ⟨2, -1, (196, 510), [(20, -945), (387, 451), (-255, -539)], [(370, -1633), (-111, -731), (452, -307)]⟩,
  ⟨3, 2, (632, 1419), [(1426, -208), (856, 952), (391, 129)], [(1082, -5195), (251, -189), (725, -96)]⟩,
  ⟨3, 1, (632, 1419), [(-1426, 208), (-856, -952), (-391, -129)], [(1082, -5195), (251, -189), (725, -96)]⟩]
def phiR : R2d → R2d → ℝ := tablePhi (tableR.map IntWave.toCoef)
def phiA : R2d → R2d → ℝ := tablePhi (tableA.map IntWave.toCoef)
def pR : ℝ := 59485 * π / (524288 * √3)
def pA : ℝ := 34105 * π / 524288
theorem tableP_R : tableP (tableR.map IntWave.toCoef) = pR • e (π / 2) := by
  have h1 : (tableR.map fun r => r.c.1 * r.p).sum = 0 := by decide
  have h2 : (tableR.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 118970 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp
  · simp [pR]
    ring
theorem tableP_A : tableP (tableA.map IntWave.toCoef) = pA • e 0 := by
  have h1 : (tableA.map fun r => r.c.1 * r.p).sum = 68210 := by decide
  have h2 : (tableA.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 0 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp [pA]
    ring
  · simp
theorem pA_ge : (0.2043609 : ℝ) ≤ pA := by
  rw [pA, le_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_d6]
theorem pR_ge : (0.2057911 : ℝ) ≤ pR := by
  have h3 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [pR, le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]
theorem twelve (x : ℝ) : (∃ j : ℤ, (0.198 : ℝ) ≤ pA * Real.cos (j * (π / 3) - x)) ∨
    ∃ j : ℤ, (0.198 : ℝ) ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  have hA := pA_ge
  have hR := pR_ge
  have hlt := Real.pi_lt_d6
  have hgt := Real.pi_gt_d6
  have hu0 : (0 : ℝ) ≤ π / 6 - 0.249 := by linarith
  have hu1 : π / 6 - 0.249 ≤ 0.2745989 := by linarith
  have hu2 : (π / 6 - 0.249) * (π / 6 - 0.249) ≤ 0.2745989 * 0.2745989 := mul_le_mul hu1 hu1 hu0 (by norm_num)
  have hsq : (0.2745989 : ℝ) * 0.2745989 ≤ 0.07540456 := by norm_num
  have h2 : (0.962297 : ℝ) ≤ 1 - (π / 6 - 0.249) ^ 2 / 2 := by nlinarith
  refine twelve_of (d₀ := 0.249) (by linarith) (by linarith) (by norm_num) (by linarith) ?_ ?_ x
  · calc (0.198 : ℝ) ≤ 0.2043609 * (1 - 0.249 ^ 2 / 2) := by norm_num
      _ ≤ pA * (1 - 0.249 ^ 2 / 2) := mul_le_mul_of_nonneg_right hA (by norm_num)
  · calc (0.198 : ℝ) ≤ 0.2057911 * 0.962297 := by norm_num
      _ ≤ pR * (1 - (π / 6 - 0.249) ^ 2 / 2) := mul_le_mul hR h2 (by norm_num) (by linarith)
theorem existsWave_of_condC (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.198 :=
  existsWave_of_pair _ _ pR pA 0.198 tableP_R tableP_A twelve hR hA
theorem phiA_mirror (p q : R2d) : phiA (mirX p) (mirX q) = -phiA p q :=
  table_mirror tableA IntWave.mirA mirX IntWave.phi_mirA (by decide) p q
theorem phiR_mirror (p q : R2d) : phiR (-mirX p) (-mirX q) = -phiR p q :=
  table_mirror tableR IntWave.mirR (fun v => -mirX v) IntWave.phi_mirR (by decide) p q
theorem condC_A_of_sorted (h : SortedCert phiA) : CondC phiA :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) mirX dist_mirX
    (fun p q r => by rw [← mirX_sub, ← mirX_sub, cross_mirX]) phiA_mirror h
theorem condC_R_of_sorted (h : SortedCert phiR) : CondC phiR :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) (fun v => -mirX v)
    (fun p q => by rw [dist_neg_neg, dist_mirX])
    (fun p q r => by
      rw [← cross_mirX, mirX_sub, mirX_sub]
      simp only [cross, PiLp.sub_apply, PiLp.neg_apply]
      ring) phiR_mirror h
theorem existsWave_of_sortedCert (hR : SortedCert phiR) (hA : SortedCert phiA) : ExistsWave 0.198 :=
  existsWave_of_condC (condC_R_of_sorted hR) (condC_A_of_sorted hA)
end
end E99Hoop.Slim.S05.W15b198
end

section -- Erdos99Lean.Cut
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def unitFaces (S : Finset R2d) : Set (Set ℂ) :=
  EstablishedExternalResults.faces (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
noncomputable def coreFaces (A : Finset R2d) : Set (Set ℂ) := unitFaces (core A)
noncomputable def faceLen (S : Finset R2d) (f : Set ℂ) : ℕ :=
  (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges S) f).card
noncomputable def faceLenIn (A S : Finset R2d) (F : Set ℂ) : ℕ :=
  ((EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).filter
    (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S)).card
theorem faceLen_eq_faceSize (S : Finset R2d) (f : Set ℂ) : faceLen S f = Erdos99.faceSize S f :=
  rfl
theorem cVerts_card (S : Finset R2d) : (Erdos99.cVerts S).card = S.card := by
  unfold Erdos99.cVerts
  exact Finset.card_image_of_injective _ Erdos99.toC.injective
theorem mk_mem_cUnitEdges (S : Finset R2d) (p q : R2d) :
    s(Erdos99.toC p, Erdos99.toC q) ∈ Erdos99.cUnitEdges S ↔ p ∈ S ∧ q ∈ S ∧ dist p q = 1 := by
  unfold Erdos99.cUnitEdges
  rw [EstablishedExternalResults.mem_unitPairs, Erdos99.mem_cVerts, Erdos99.mem_cVerts,
    Erdos99.dist_toC, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
theorem unitEdges_image_toC (S : Finset R2d) :
    (unitEdges S).image (Sym2.map Erdos99.toC) = Erdos99.cUnitEdges S := by
  unfold Erdos99.cUnitEdges Erdos99.cVerts
  rw [Erdos99.unitPairs_image, unitEdges_eq_factory]
theorem card_cUnitEdges (S : Finset R2d) : (Erdos99.cUnitEdges S).card = (unitEdges S).card := by
  rw [← unitEdges_image_toC,
    Finset.card_image_of_injective _ (Sym2.map.injective Erdos99.toC.injective)]
theorem edgesWithin_eq_unitEdges (A S : Finset R2d) (hS : S ⊆ A) :
    edgesWithin A S = unitEdges S := by
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_edgesWithin, mk_mem_unitEdges]
    constructor
    · rintro ⟨⟨-, -, h⟩, hp, hq⟩
      exact ⟨hp, hq, h⟩
    · rintro ⟨hp, hq, h⟩
      exact ⟨⟨hS hp, hS hq, h⟩, hp, hq⟩
theorem edgesWithin_image_toC (A S : Finset R2d) (hS : S ⊆ A) :
    (edgesWithin A S).image (Sym2.map Erdos99.toC) = Erdos99.cUnitEdges S := by
  rw [edgesWithin_eq_unitEdges A S hS, unitEdges_image_toC]
theorem card_cUnitEdges_eq_edgesWithin (A S : Finset R2d) (hS : S ⊆ A) :
    (Erdos99.cUnitEdges S).card = (edgesWithin A S).card := by
  rw [card_cUnitEdges, edgesWithin_eq_unitEdges A S hS]
theorem isSeparated_of_subset {A S : Finset R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hS : S ⊆ A) : Erdos99.IsSeparated S :=
  fun x hx y hy hxy => hsep x (hS hx) y (hS hy) hxy
theorem not_hasUnitTriangle_of_subset {A S : Finset R2d} (htf : TriangleFree A) (hS : S ⊆ A) :
    ¬ Erdos99.HasUnitTriangle S := by
  rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
  apply htf
  refine ⟨a, hS ha, b, hS hb, c, hS hc, ?_⟩
  unfold Erdos99.FormsEquilateralTriangle
  exact ⟨h1, h2, h3⟩
theorem bdryEdges_subset (E : Finset (Sym2 ℂ)) (f : Set ℂ) :
    EstablishedExternalResults.bdryEdges E f ⊆ E := by
  unfold EstablishedExternalResults.bdryEdges
  exact Finset.filter_subset _ _
theorem four_le_bdryEdges_of_ne (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    {f0 f : Set ℂ}
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hf : f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (hne : f ≠ f0) :
    4 ≤ (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  obtain ⟨x0, hx0, hf0eq⟩ := EstablishedExternalResults.mem_faces_iff.1 hf0
  have hx0f : x0 ∉ f := by
    intro hx
    obtain ⟨y, -, hfy⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
    apply hne
    rw [hf0eq, hfy]
    rw [hfy] at hx
    exact connectedComponentIn_eq hx
  exact (EstablishedExternalResults.cycle_of_not_forest (bdryEdges_subset _ f) htri
    (EstablishedExternalResults.not_forest_bdryEdges hP hf hx0 hx0f)).1
theorem sum_bdryEdges_le (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (F : Finset (Set ℂ))
    (hF : ∀ f ∈ F, f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X)) :
    ∑ f ∈ F, (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card
      ≤ 2 * (EstablishedExternalResults.unitPairs X).card := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  calc ∑ f ∈ F, (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card
      = ∑ f ∈ F, ∑ e ∈ EstablishedExternalResults.unitPairs X,
          if e ∈ EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f
          then 1 else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨bdryEdges_subset _ f h, h⟩, fun h => h.2⟩
    _ = ∑ e ∈ EstablishedExternalResults.unitPairs X,
          (F.filter (fun f => e ∈ EstablishedExternalResults.bdryEdges
            (EstablishedExternalResults.unitPairs X) f)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ e ∈ EstablishedExternalResults.unitPairs X, 2 := by
        refine Finset.sum_le_sum fun e he => ?_
        have h2 := EstablishedExternalResults.encard_faces_bdry_le_two hP he
        have hsub : ((F.filter (fun f => e ∈ EstablishedExternalResults.bdryEdges
            (EstablishedExternalResults.unitPairs X) f) : Finset (Set ℂ)) : Set (Set ℂ)) ⊆
            {f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) |
              e ∈ EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f} := by
          intro f hf
          rw [Finset.coe_filter] at hf
          exact ⟨hF f hf.1, hf.2⟩
        have := (Set.encard_le_encard hsub).trans h2
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
    _ = 2 * (EstablishedExternalResults.unitPairs X).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
noncomputable def planeFaceLen (X : Finset ℂ) (f : Set ℂ) : ℕ :=
  (EstablishedExternalResults.bdryEdges (EstablishedExternalResults.unitPairs X) f).card
theorem plane_unit_count (X : Finset ℂ) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hne : X.Nonempty) (f0 : Set ℂ)
    (hf0 : f0 ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X))
    (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) ∧ f ≠ f0) :
    2 * ((EstablishedExternalResults.unitPairs X).card : ℤ) + 4 + (planeFaceLen X f0 : ℤ) +
        ∑ f ∈ Fs, ((planeFaceLen X f : ℤ) - 4) ≤ 4 * (X.card : ℤ) := by
  have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
  have hfin := EstablishedExternalResults.faces_finite hP
  have heul := EstablishedExternalResults.euler_ineq _ rfl hP hne
  rw [hfin.encard_eq_coe_toFinset_card] at heul
  have heul' : (EstablishedExternalResults.unitPairs X).card + 2 ≤ hfin.toFinset.card + X.card := by
    exact_mod_cast heul
  have hF : ∀ f ∈ hfin.toFinset,
      f ∈ EstablishedExternalResults.faces X (EstablishedExternalResults.unitPairs X) :=
    fun f hf => hfin.mem_toFinset.1 hf
  have hsum : ∑ f ∈ hfin.toFinset, planeFaceLen X f ≤
      2 * (EstablishedExternalResults.unitPairs X).card :=
    sum_bdryEdges_le X hX hfin.toFinset hF
  have hf0F : f0 ∈ hfin.toFinset := hfin.mem_toFinset.2 hf0
  have hFsub : Fs ⊆ hfin.toFinset.erase f0 := by
    intro f hf
    exact Finset.mem_erase.2 ⟨(hFs f hf).2, hfin.mem_toFinset.2 (hFs f hf).1⟩
  have hsplit1 : planeFaceLen X f0 + ∑ f ∈ hfin.toFinset.erase f0, planeFaceLen X f =
      ∑ f ∈ hfin.toFinset, planeFaceLen X f :=
    Finset.add_sum_erase _ _ hf0F
  have hsplit2 : ∑ f ∈ hfin.toFinset.erase f0 \ Fs, planeFaceLen X f +
      ∑ f ∈ Fs, planeFaceLen X f = ∑ f ∈ hfin.toFinset.erase f0, planeFaceLen X f :=
    Finset.sum_sdiff hFsub
  have hR4 : 4 * (hfin.toFinset.erase f0 \ Fs).card ≤
      ∑ f ∈ hfin.toFinset.erase f0 \ Fs, planeFaceLen X f := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf' := Finset.mem_sdiff.1 hf
    have hf'' := Finset.mem_erase.1 hf'.1
    exact four_le_bdryEdges_of_ne X hX htri hf0 (hfin.mem_toFinset.1 hf''.2) hf''.1
  have hRc : (hfin.toFinset.erase f0 \ Fs).card + Fs.card = (hfin.toFinset.erase f0).card :=
    Finset.card_sdiff_add_card_eq_card hFsub
  have hEc : (hfin.toFinset.erase f0).card + 1 = hfin.toFinset.card :=
    Finset.card_erase_add_one hf0F
  have hsumZ : ∑ f ∈ Fs, ((planeFaceLen X f : ℤ) - 4) =
      ((∑ f ∈ Fs, planeFaceLen X f : ℕ) : ℤ) - 4 * (Fs.card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  rw [hsumZ]
  omega
theorem unitFaces_finite (S : Finset R2d) (hS : Erdos99.IsSeparated S) : (unitFaces S).Finite :=
  EstablishedExternalResults.faces_finite (Erdos99.cUnitEdges_isPlaneGraph hS)
theorem exists_unbounded_unitFace (S : Finset R2d) (hS : Erdos99.IsSeparated S) :
    ∃ f0 ∈ unitFaces S, ¬ Bornology.IsBounded f0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hb : Bornology.IsBounded (⋃ f ∈ unitFaces S, f) :=
    (Bornology.isBounded_biUnion (unitFaces_finite S hS)).2 hcon
  have hd := (Erdos99.isCompact_drawing (Erdos99.cVerts S)
    (Erdos99.cUnitEdges S)).isBounded
  obtain ⟨p, hp⟩ := Erdos99.exists_not_mem_of_isBounded (hd.union hb)
  apply hp
  by_cases hpd : p ∈ EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S)
  · exact Or.inl hpd
  · have hpc : p ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts S)
        (Erdos99.cUnitEdges S))ᶜ := hpd
    exact Or.inr (Set.mem_iUnion₂.2 ⟨connectedComponentIn _ p,
      EstablishedExternalResults.mem_faces_iff.2 ⟨p, hpc, rfl⟩, mem_connectedComponentIn hpc⟩)
theorem exists_finset_boundedFaces (S : Finset R2d) (hS : Erdos99.IsSeparated S) :
    ∃ Fs : Finset (Set ℂ), ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f := by
  refine ⟨(unitFaces_finite S hS).toFinset.filter (fun f => Bornology.IsBounded f), fun f => ?_⟩
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
theorem IsPinned.cut_ineq {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  have hSA : S ⊆ A := fun p hp => core_subset A (hSC hp)
  have hM1 := sub_patch_count_of_isPinned hA S hne hSC hST
  have h := plane_unit_count (Erdos99.cVerts S)
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hSA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) (hne.image _) f0 hf0 Fs hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts S)).card : ℤ) =
      (edgesWithin A S).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A S hSA
  have hV : ((Erdos99.cVerts S).card : ℤ) = S.card := by exact_mod_cast cVerts_card S
  rw [hE, hV] at h
  have h' : 2 * ((edgesWithin A S).card : ℤ) + 4 + (faceLen S f0 : ℤ) +
      ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤ 4 * (S.card : ℤ) := h
  have hM1' : 2 * (S.card : ℤ) + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card := by
    exact_mod_cast hM1
  linarith
theorem IsPinned.cut_ineq_outer {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) := by
  refine hA.cut_ineq hsep htf S hne hSC hST f0 hf0 Fs (fun f hf => ?_)
  have h := (hFs f).1 hf
  refine ⟨h.1, fun hff => hf0b ?_⟩
  rw [← hff]
  exact h.2
theorem drawing_subset {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hV : V' ⊆ V) (hE : E' ⊆ E) :
    EstablishedExternalResults.drawing V' E' ⊆ EstablishedExternalResults.drawing V E := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz ⊢
  rcases hz with hz | hz
  · exact Or.inl (hV hz)
  · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hz
    exact Or.inr (Set.mem_iUnion₂.2 ⟨e, hE he, hze⟩)
theorem cVerts_mono {S S' : Finset R2d} (h : S ⊆ S') : Erdos99.cVerts S ⊆ Erdos99.cVerts S' := by
  unfold Erdos99.cVerts
  exact Finset.image_subset_image h
theorem cUnitEdges_mono {S S' : Finset R2d} (h : S ⊆ S') :
    Erdos99.cUnitEdges S ⊆ Erdos99.cUnitEdges S' := by
  intro e he
  unfold Erdos99.cUnitEdges at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rw [EstablishedExternalResults.mem_unitPairs] at he ⊢
    exact ⟨cVerts_mono h he.1, cVerts_mono h he.2.1, he.2.2⟩
theorem exists_face_superset (A S : Finset R2d) (hSC : S ⊆ core A) (F : Set ℂ)
    (hF : F ∈ coreFaces A) :
    ∃ Φ ∈ unitFaces S, F ⊆ Φ ∧ faceLenIn A S F ≤ faceLen S Φ := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  have hsub : EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S) ⊆
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    drawing_subset (cVerts_mono hSC) (cUnitEdges_mono hSC)
  have hxS : x ∈ (EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S))ᶜ :=
    fun h => hx (hsub h)
  have hFΦ : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (Erdos99.cUnitEdges (core A)))ᶜ x ⊆
      connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
        (Erdos99.cUnitEdges S))ᶜ x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans (Set.compl_subset_compl.2 hsub))
  refine ⟨_, EstablishedExternalResults.mem_faces_iff.2 ⟨x, hxS, rfl⟩, hFΦ, ?_⟩
  unfold faceLenIn faceLen
  apply Finset.card_le_card
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_filter] at he
    obtain ⟨heB, hab⟩ := he
    unfold EstablishedExternalResults.bdryEdges at heB ⊢
    rw [Finset.mem_filter] at heB ⊢
    refine ⟨?_, heB.2.mono (Set.inter_subset_inter_right _ (closure_mono hFΦ))⟩
    have heE := heB.1
    unfold Erdos99.cUnitEdges at heE ⊢
    rw [EstablishedExternalResults.mem_unitPairs] at heE ⊢
    exact ⟨Erdos99.mem_cVerts.2 (hab a (Sym2.mem_mk_left a b)),
      Erdos99.mem_cVerts.2 (hab b (Sym2.mem_mk_right a b)), heE.2.2⟩
theorem IsPinned.cut_ineq_one_face {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  obtain ⟨Φ, hΦ, -, hle⟩ := exists_face_superset A S hSC F hF
  have hmain := hA.cut_ineq hsep htf S hne hSC hST Φ hΦ ∅ (fun f hf => absurd hf (Finset.notMem_empty f))
  rw [Finset.sum_empty, add_zero] at hmain
  have hle' : (faceLenIn A S F : ℤ) ≤ faceLen S Φ := by exact_mod_cast hle
  linarith
theorem IsPinned.cut_ineq_one_face_registry {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    faceLenIn A S F + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_one_face hsep htf S hne hSC hST F hF
  omega
theorem IsNormalForm.cut_ineq {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq hsep htf S hne hSC hST f0 hf0 Fs hFs
theorem IsNormalForm.cut_ineq_outer {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (hf0b : ¬ Bornology.IsBounded f0)
    (Fs : Finset (Set ℂ)) (hFs : ∀ f, f ∈ Fs ↔ f ∈ unitFaces S ∧ Bornology.IsBounded f) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_outer hsep htf S hne hSC hST f0 hf0 hf0b Fs hFs
theorem IsNormalForm.cut_ineq_one_face {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_one_face hsep htf S hne hSC hST F hF
theorem IsOptimal.sep {n : ℕ} {A : Finset R2d} (h : IsOptimal n A) :
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q :=
  h.2.1.1
theorem IsMinimalOptimum.cut_ineq {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq h.isOptimal.sep h.triangleFree S hne hSC hST f0 hf0 Fs hFs
theorem IsMinimalOptimum.cut_ineq_one_face {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isNormalForm.cut_ineq_one_face h.isOptimal.sep h.triangleFree S hne hSC hST F hF
theorem IsLexMinimalOptimum.cut_ineq {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (f0 : Set ℂ) (hf0 : f0 ∈ unitFaces S) (Fs : Finset (Set ℂ))
    (hFs : ∀ f ∈ Fs, f ∈ unitFaces S ∧ f ≠ f0) :
    6 + (faceLen S f0 : ℤ) + ∑ f ∈ Fs, ((faceLen S f : ℤ) - 4) ≤
      2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq S hne hSC hST f0 hf0 Fs hFs
theorem IsLexMinimalOptimum.cut_ineq_one_face {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    6 + (faceLenIn A S F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  h.isMinimalOptimum.cut_ineq_one_face S hne hSC hST F hF
theorem card_unitEdges_add_two_le (A : Finset R2d)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hC : (core A).Nonempty) :
    (unitEdges A).card + 2 ≤ 2 * (core A).card := by
  have hCA : core A ⊆ A := core_subset A
  have h := EstablishedExternalResults.unit_graph_counts
    (Erdos99.cVerts_sep (isSeparated_of_subset hsep hCA))
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)) (hC.image _)
  have hE : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
      (unitEdges A).card := by
    have h1 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
        (edgesWithin A (core A)).card := card_cUnitEdges_eq_edgesWithin A (core A) hCA
    rw [h1]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, (mem_core A p).2 ⟨h.1, q, h.2.1, h.2.2⟩,
          (mem_core A q).2 ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩
  rw [hE, cVerts_card] at h
  exact h.1
end Erdos99Lean
end

section -- Erdos99Lean.Lemma13
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def betaD (D : ℝ) : ℝ := 2 * Real.arcsin (1 / (2 * D))
theorem half_sq_le_inner_of_dist_le {s t w : R2d} (h : dist s w ≤ dist t w) :
    ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t) := by
  have h2 : dist s w ^ 2 ≤ dist t w ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_eq_norm, dist_eq_norm] at h2
  have e1 : s - w = (s - t) - (w - t) := by abel
  have e2 : t - w = -(w - t) := by abel
  rw [e1, e2, norm_neg, norm_sub_sq_real] at h2
  linarith
theorem lemma13b_inner {A : Finset R2d} {s t w : R2d} (hs : s ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) :
    ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t) :=
  half_sq_le_inner_of_dist_le (by rw [htw]; exact dist_le_diam A s w hs hw)
theorem lemma13b_angle {A : Finset R2d} {s t w : R2d} (hs : s ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) (hD : 0 < Metric.diam (A : Set R2d)) :
    ∠ s t w ≤ Real.pi / 2 - Real.arcsin (dist s t / (2 * Metric.diam (A : Set R2d))) := by
  have key := lemma13b_inner hs hw htw
  set D := Metric.diam (A : Set R2d)
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  rw [← Real.arccos_eq_pi_div_two_sub_arcsin]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  apply Real.arccos_le_arccos
  rw [vsub_eq_sub, vsub_eq_sub, hwt, dist_eq_norm]
  rcases eq_or_lt_of_le (norm_nonneg (s - t)) with h0 | hpos
  · rw [← h0]
    simp
  · rw [div_le_div_iff₀ (by linarith) (mul_pos hpos hD)]
    have h1 := mul_le_mul_of_nonneg_right key hD.le
    nlinarith
theorem lemma13b_angle_pair {A : Finset R2d} {s₁ s₂ t w : R2d} (hs₁ : s₁ ∈ A) (hs₂ : s₂ ∈ A)
    (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set R2d)) (hD : 0 < Metric.diam (A : Set R2d)) :
    ∠ s₁ t s₂ ≤ Real.pi - Real.arcsin (dist s₁ t / (2 * Metric.diam (A : Set R2d))) -
      Real.arcsin (dist s₂ t / (2 * Metric.diam (A : Set R2d))) := by
  have h1 := lemma13b_angle hs₁ hw htw hD
  have h2 := lemma13b_angle hs₂ hw htw hD
  have h3 := EuclideanGeometry.angle_le_angle_add_angle t s₁ w s₂
  rw [EuclideanGeometry.angle_comm w t s₂] at h3
  linarith
theorem lemma13b_le_pi_sub_beta {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {s₁ s₂ t w : R2d} (hs₁ : s₁ ∈ A.erase t) (hs₂ : s₂ ∈ A.erase t) (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) (hD : 0 < Metric.diam (A : Set R2d)) :
    ∠ s₁ t s₂ ≤ Real.pi - betaD (Metric.diam (A : Set R2d)) := by
  obtain ⟨hne₁, hA₁⟩ := Finset.mem_erase.1 hs₁
  obtain ⟨hne₂, hA₂⟩ := Finset.mem_erase.1 hs₂
  have h := lemma13b_angle_pair hA₁ hA₂ hw htw hD
  set D := Metric.diam (A : Set R2d)
  have hmono : ∀ s ∈ A, s ≠ t → Real.arcsin (1 / (2 * D)) ≤ Real.arcsin (dist s t / (2 * D)) := by
    intro s hs hst
    apply Real.arcsin_le_arcsin
    exact div_le_div_of_nonneg_right (hsep s hs t ht hst) (by linarith)
  have e1 := hmono s₁ hA₁ hne₁
  have e2 := hmono s₂ hA₂ hne₂
  unfold betaD
  linarith
theorem lemma13c_arc {A : Finset R2d} {t w : R2d} (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) (hD : 0 < Metric.diam (A : Set R2d)) :
    ∃ c : R2d, ‖c‖ = 1 ∧ ∀ u ∈ A, dist t u = 1 →
      InnerProductGeometry.angle (u - t) c ≤ (Real.pi - betaD (Metric.diam (A : Set R2d))) / 2 := by
  set D := Metric.diam (A : Set R2d) with hDdef
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  refine ⟨(1 / D) • (w - t), ?_, ?_⟩
  · rw [norm_smul, hwt, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD)]
    exact one_div_mul_cancel hD.ne'
  · intro u hu htu
    rw [InnerProductGeometry.angle_smul_right_of_pos _ _ (one_div_pos.2 hD)]
    have h := lemma13b_angle hu hw htw hD
    rw [← hDdef] at h
    have hut : dist u t = 1 := by rw [dist_comm]; exact htu
    rw [hut] at h
    unfold EuclideanGeometry.angle at h
    rw [vsub_eq_sub, vsub_eq_sub] at h
    unfold betaD
    linarith
theorem inner_eq_frame {n : R2d} (hn : ‖n‖ = 1) (d d' : R2d) :
    inner ℝ d d' = inner ℝ d n * inner ℝ d' n + inner ℝ d (rot90 n) * inner ℝ d' (rot90 n) := by
  have h1 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [E99.Skeleton.inner_eq_coord] at h1
  simp only [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  linear_combination (-(d 0 * d' 0 + d 1 * d' 1)) * h1
theorem inner_le_half_of_unit {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {t u u' : R2d} (hu : u ∈ A) (hu' : u' ∈ A) (huu' : u ≠ u') (htu : dist t u = 1)
    (htu' : dist t u' = 1) : inner ℝ (u - t) (u' - t) ≤ 1 / 2 := by
  have h1 : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
  have h2 : ‖u' - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu'
  have h3 : 1 ≤ ‖(u - t) - (u' - t)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hsep u hu u' hu' huu'
  have h4 : 1 ≤ ‖(u - t) - (u' - t)‖ ^ 2 := by nlinarith
  rw [norm_sub_sq_real, h1, h2] at h4
  linarith
theorem lemma13c_card {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {t w : R2d}
    (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set R2d)) (hD : 0 < Metric.diam (A : Set R2d)) :
    unitDegree A t ≤ 3 := by
  set D := Metric.diam (A : Set R2d)
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  set n : R2d := (1 / D) • (w - t) with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, hwt, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD)]
    exact one_div_mul_cancel hD.ne'
  set N := A.filter (fun q => dist t q = 1) with hNdef
  have hmemN : ∀ u, u ∈ N ↔ u ∈ A ∧ dist t u = 1 := fun u => Finset.mem_filter
  have ha : ∀ u ∈ N, 1 / (2 * D) ≤ inner ℝ (u - t) n := by
    intro u huN
    obtain ⟨hu, htu⟩ := (hmemN u).1 huN
    have key := lemma13b_inner hu hw htw
    have hut : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
    rw [hut] at key
    rw [hndef, real_inner_smul_right]
    have e : 1 / (2 * D) = (1 / D) * (1 / 2) := by rw [one_div_mul_one_div, mul_comm D 2]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hD).le
  have hab : ∀ u ∈ N, inner ℝ (u - t) n ^ 2 + inner ℝ (u - t) (rot90 n) ^ 2 = 1 := by
    intro u huN
    obtain ⟨-, htu⟩ := (hmemN u).1 huN
    have hut : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
    have e := inner_eq_frame hn (u - t) (u - t)
    rw [real_inner_self_eq_norm_sq, hut] at e
    nlinarith
  have hpos2 : 0 < 1 / (2 * D) := one_div_pos.2 (by linarith)
  have hb1 : ∀ u ∈ N, -1 < inner ℝ (u - t) (rot90 n) ∧ inner ℝ (u - t) (rot90 n) < 1 := by
    intro u huN
    have h1 := ha u huN
    have h2 := hab u huN
    have ha0 : 0 < inner ℝ (u - t) n := lt_of_lt_of_le hpos2 h1
    have h3 : inner ℝ (u - t) (rot90 n) ^ 2 < 1 := by nlinarith [mul_pos ha0 ha0]
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).1 h3)
  set φ : R2d → ℝ := fun u => Real.arcsin (inner ℝ (u - t) (rot90 n)) with hφdef
  have hcos : ∀ u ∈ N, Real.cos (φ u) = inner ℝ (u - t) n := by
    intro u huN
    simp only [hφdef]
    rw [Real.cos_arcsin]
    have h2 := hab u huN
    have e : 1 - inner ℝ (u - t) (rot90 n) ^ 2 = inner ℝ (u - t) n ^ 2 := by linarith
    rw [e, Real.sqrt_sq (le_trans hpos2.le (ha u huN))]
  have hsin : ∀ u ∈ N, Real.sin (φ u) = inner ℝ (u - t) (rot90 n) := by
    intro u huN
    simp only [hφdef]
    exact Real.sin_arcsin (hb1 u huN).1.le (hb1 u huN).2.le
  have hrange : ∀ u ∈ N, -(Real.pi / 2) < φ u ∧ φ u < Real.pi / 2 := by
    intro u huN
    simp only [hφdef]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (hb1 u huN).1, Real.arcsin_lt_pi_div_two.2 (hb1 u huN).2⟩
  have hgap : ∀ u ∈ N, ∀ u' ∈ N, u ≠ u' → Real.pi / 3 ≤ |φ u - φ u'| := by
    intro u huN u' hu'N huu'
    obtain ⟨hu, htu⟩ := (hmemN u).1 huN
    obtain ⟨hu', htu'⟩ := (hmemN u').1 hu'N
    have hle := inner_le_half_of_unit hsep hu hu' huu' htu htu'
    have hc : Real.cos (φ u - φ u') = inner ℝ (u - t) (u' - t) := by
      rw [Real.cos_sub, hcos u huN, hcos u' hu'N, hsin u huN, hsin u' hu'N]
      exact (inner_eq_frame hn (u - t) (u' - t)).symm
    by_contra hlt
    push Not at hlt
    have hlt2 : Real.cos (Real.pi / 3) < Real.cos (|φ u - φ u'|) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hlt
    rw [Real.cos_abs, hc, Real.cos_pi_div_three] at hlt2
    linarith
  by_contra hgt
  push Not at hgt
  have hcard : (Finset.Ico (0 : ℤ) 3).card < N.card := by
    have h3 : (Finset.Ico (0 : ℤ) 3).card = 3 := by simp
    rw [h3]
    unfold unitDegree at hgt
    rw [← hNdef] at hgt
    exact hgt
  have hpi3 : 0 < Real.pi / 3 := by positivity
  set box : R2d → ℤ := fun u => ⌊(φ u + Real.pi / 2) / (Real.pi / 3)⌋ with hboxdef
  have hmaps : Set.MapsTo box (N : Set R2d) (Finset.Ico (0 : ℤ) 3 : Set ℤ) := by
    intro u huN
    have huN' : u ∈ N := Finset.mem_coe.1 huN
    obtain ⟨hlo, hhi⟩ := hrange u huN'
    rw [Finset.coe_Ico, Set.mem_Ico]
    simp only [hboxdef]
    constructor
    · apply Int.floor_nonneg.2
      apply div_nonneg _ hpi3.le
      linarith
    · apply Int.floor_lt.2
      rw [div_lt_iff₀ hpi3]
      push_cast
      linarith
  obtain ⟨u, huN, u', hu'N, huu', hbox⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hlt1 : |(φ u + Real.pi / 2) / (Real.pi / 3) - (φ u' + Real.pi / 2) / (Real.pi / 3)| < 1 :=
    Int.abs_sub_lt_one_of_floor_eq_floor hbox
  have e : (φ u + Real.pi / 2) / (Real.pi / 3) - (φ u' + Real.pi / 2) / (Real.pi / 3) =
      (φ u - φ u') / (Real.pi / 3) := by ring
  rw [e, abs_div, abs_of_pos hpi3, div_lt_one hpi3] at hlt1
  have := hgap u huN u' hu'N huu'
  linarith
theorem IsNormalForm.diamPoint_of_unitDegree_le_two {A : Finset R2d} (hA : IsNormalForm A) {p : R2d}
    (hp : p ∈ core A) (hdeg : unitDegree A p ≤ 2) : p ∈ diamPoints A := by
  by_contra hpd
  have h3 := hA.three_le_unitDegree p hp hpd
  omega
theorem IsNormalForm.lemma13 {n : ℕ} {A : Finset R2d} (hopt : IsOptimal n A) (hA : IsNormalForm A) :
    (∀ x t : R2d, t ∈ unitComponent A x →
      (t ∈ diamPoints A ↔ t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set R2d)))) ∧
    (∀ t ∈ A, ∀ w ∈ A, dist t w = Metric.diam (A : Set R2d) →
      (∀ s ∈ A, ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t)) ∧
      (∀ s ∈ A, ∠ s t w ≤ Real.pi / 2 - Real.arcsin (dist s t / (2 * Metric.diam (A : Set R2d)))) ∧
      (∀ s₁ ∈ A.erase t, ∀ s₂ ∈ A.erase t, ∠ s₁ t s₂ ≤ Real.pi - betaD (Metric.diam (A : Set R2d)))) ∧
    (∀ t ∈ diamPoints A, unitDegree A t ≤ 3 ∧
      ∃ c : R2d, ‖c‖ = 1 ∧ ∀ u ∈ A, dist t u = 1 →
        InnerProductGeometry.angle (u - t) c ≤ (Real.pi - betaD (Metric.diam (A : Set R2d))) / 2) ∧
    (∀ p ∈ core A, unitDegree A p ≤ 2 → p ∈ diamPoints A) := by
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := hopt.2.1.1
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A hopt.2.1)
  refine ⟨fun x t ht => hA.mem_diamPoints_iff_extremePoint_component x t ht, ?_, ?_,
    fun p hp hdeg => hA.diamPoint_of_unitDegree_le_two hp hdeg⟩
  · intro t ht w hw htw
    exact ⟨fun s hs => lemma13b_inner hs hw htw, fun s hs => lemma13b_angle hs hw htw hD,
      fun s₁ hs₁ s₂ hs₂ => lemma13b_le_pi_sub_beta hsep hs₁ hs₂ ht hw htw hD⟩
  · intro t ht
    obtain ⟨-, w, hw, htw⟩ := (mem_diamPoints A t).1 ht
    exact ⟨lemma13c_card hsep hw htw hD, lemma13c_arc hw htw hD⟩
end Erdos99Lean
end

section -- Erdos99Lean.RigidPiece
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem rot90_sub (x y : R2d) : rot90 (x - y) = rot90 x - rot90 y := by
  ext i
  fin_cases i
  · show rot90 (x - y) 0 = rot90 x 0 - rot90 y 0
    rw [rot90_apply_zero, rot90_apply_zero, rot90_apply_zero]
    show -(x 1 - y 1) = -x 1 - -y 1
    ring
  · show rot90 (x - y) 1 = rot90 x 1 - rot90 y 1
    rw [rot90_apply_one, rot90_apply_one, rot90_apply_one]
    rfl
noncomputable def pieceVel (S : Finset R2d) (β : R2d) (ω : ℝ) (c x : R2d) : R2d :=
  if x ∈ S then β + ω • rot90 (x - c) else 0
theorem pieceVel_of_mem {S : Finset R2d} {β : R2d} {ω : ℝ} {c x : R2d} (h : x ∈ S) :
    pieceVel S β ω c x = β + ω • rot90 (x - c) := if_pos h
theorem pieceVel_of_not_mem {S : Finset R2d} {β : R2d} {ω : ℝ} {c x : R2d} (h : x ∉ S) :
    pieceVel S β ω c x = 0 := if_neg h
theorem pieceVel_zero (S : Finset R2d) (β c : R2d) : pieceVel S β 0 c = cutVel S β := by
  funext x
  by_cases h : x ∈ S
  · rw [pieceVel_of_mem h, cutVel_of_mem h, zero_smul, add_zero]
  · rw [pieceVel_of_not_mem h, cutVel_of_not_mem h]
theorem pieceVel_sub_of_mem {S : Finset R2d} {β : R2d} {ω : ℝ} {c x y : R2d} (hx : x ∈ S)
    (hy : y ∈ S) : pieceVel S β ω c x - pieceVel S β ω c y = ω • rot90 (x - y) := by
  rw [pieceVel_of_mem hx, pieceVel_of_mem hy, add_sub_add_left_eq_sub, ← smul_sub, ← rot90_sub,
    sub_sub_sub_cancel_right]
theorem IsMinimalOptimum.exists_diam_of_moved {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    (v : R2d → R2d)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q))
    (hmove : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ v p ≠ v q) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = Metric.diam (A : Set R2d) ∧ v x ≠ v y ∧
      0 ≤ inner ℝ (x - y) (v x - v y) := by
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hA
  by_contra hno
  push Not at hno
  obtain ⟨p, hp, q, hq, hpq, hne⟩ := hmove
  apply hne
  refine E99.ContactMinimal.perturbation_of_unit_min hT hU v hunit ?_ p hp q hq hpq
  intro x hx y hy hxy
  by_cases h : v x = v y
  · exact Or.inl h
  · exact Or.inr (hno x hx y hy hxy h)
theorem IsMinimalOptimum.rigidPiece {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {S : Finset R2d} (β : R2d) (ω : ℝ) (c : R2d)
    (ha : ω = 0 ∨ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ Metric.diam (A : Set R2d))
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c)))
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β ω c p ≠ pieceVel S β ω c q) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      β + ω • rot90 (t - c) ≠ 0 ∧ 0 ≤ inner ℝ (t - t') (β + ω • rot90 (t - c)) := by
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) := by
    intro x hx y hy hxy
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · rw [pieceVel_sub_of_mem hxS hyS, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS, sub_zero]
      exact hb x hxS y hy hyS hxy
    · have h := hb y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS, zero_sub, inner_neg_right, ← neg_sub y x,
        inner_neg_left, neg_neg]
      exact h
    · rw [pieceVel_of_not_mem hxS, pieceVel_of_not_mem hyS, sub_self, inner_zero_right]
  obtain ⟨x, hx, y, hy, hxy, hne, hin⟩ := hA.exists_diam_of_moved (pieceVel S β ω c) hunit hc
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · exfalso
    rcases ha with h0 | hnod
    · apply hne
      rw [← sub_eq_zero, pieceVel_sub_of_mem hxS hyS, h0, zero_smul]
    · exact hnod x hxS y hyS hxy
  · rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS] at hne
    rw [pieceVel_of_mem hxS, pieceVel_of_not_mem hyS, sub_zero] at hin
    exact ⟨x, hxS, y, hy, hyS, hxy, hne, hin⟩
  · rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS] at hne
    rw [pieceVel_of_not_mem hxS, pieceVel_of_mem hyS, zero_sub, inner_neg_right, ← neg_sub y x,
      inner_neg_left, neg_neg] at hin
    exact ⟨y, hyS, x, hx, hxS, by rw [dist_comm]; exact hxy, fun h => hne h.symm, hin⟩
  · exfalso
    apply hne
    rw [pieceVel_of_not_mem hxS, pieceVel_of_not_mem hyS]
theorem IsLexMinimalOptimum.rigidPiece {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {S : Finset R2d} (β : R2d) (ω : ℝ) (c : R2d)
    (ha : ω = 0 ∨ ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ Metric.diam (A : Set R2d))
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c)))
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β ω c p ≠ pieceVel S β ω c q) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      β + ω • rot90 (t - c) ≠ 0 ∧ 0 ≤ inner ℝ (t - t') (β + ω • rot90 (t - c)) :=
  hA.1.rigidPiece β ω c ha hb hc
theorem moved_iff_translate {A S : Finset R2d} (hSA : S ⊆ A) (β : R2d) :
    (∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) ↔
      β ≠ 0 ∧ ∃ p ∈ S, ∃ q ∈ A, q ∉ S ∧ dist p q = 1 := by
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
    · exact (hne (by rw [cutVel_of_mem hpS, cutVel_of_mem hqS])).elim
    · rw [cutVel_of_mem hpS, cutVel_of_not_mem hqS] at hne
      exact ⟨hne, p, hpS, q, hq, hqS, hpq⟩
    · rw [cutVel_of_not_mem hpS, cutVel_of_mem hqS] at hne
      exact ⟨fun h => hne h.symm, q, hqS, p, hp, hpS, by rw [dist_comm]; exact hpq⟩
    · exact (hne (by rw [cutVel_of_not_mem hpS, cutVel_of_not_mem hqS])).elim
  · rintro ⟨hβ, p, hpS, q, hq, hqS, hpq⟩
    exact ⟨p, hSA hpS, q, hq, hpq, by rw [cutVel_of_mem hpS, cutVel_of_not_mem hqS]; exact hβ⟩
theorem IsMinimalOptimum.rigidPiece_translate {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {S : Finset R2d} (β : R2d)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) :
    β ≠ 0 ∧ ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 ≤ inner ℝ (t - t') β := by
  have hb' : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (β + (0 : ℝ) • rot90 (p - 0)) := by
    intro p hp q hq hqS hpq
    rw [zero_smul, add_zero]
    exact hb p hp q hq hqS hpq
  have hc' : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ pieceVel S β 0 0 p ≠ pieceVel S β 0 0 q := by
    rw [pieceVel_zero]
    exact hc
  obtain ⟨t, ht, t', ht', ht'S, hd, hne, hin⟩ := hA.rigidPiece β 0 0 (Or.inl rfl) hb' hc'
  rw [zero_smul, add_zero] at hne hin
  exact ⟨hne, t, ht, t', ht', ht'S, hd, hin⟩
theorem IsMinimalOptimum.rigidPiece_translate' {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {S : Finset R2d} (hSA : S ⊆ A) (β : R2d) (hβ : β ≠ 0)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hcross : ∃ p ∈ S, ∃ q ∈ A, q ∉ S ∧ dist p q = 1) :
    ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 ≤ inner ℝ (t - t') β :=
  (hA.rigidPiece_translate β hb ((moved_iff_translate hSA β).2 ⟨hβ, hcross⟩)).2
theorem IsLexMinimalOptimum.rigidPiece_translate {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) {S : Finset R2d} (β : R2d)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) β)
    (hc : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ cutVel S β p ≠ cutVel S β q) :
    β ≠ 0 ∧ ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 ≤ inner ℝ (t - t') β :=
  hA.1.rigidPiece_translate β hb hc
theorem IsMinimalOptimum.hinge_pm_of_rigidPiece {n : ℕ} {A : Finset R2d} (hA : IsMinimalOptimum n A)
    {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  have hu0 := exists_rung_ne_pm hpm hrung
  have hperp : ∀ σ : ℝ, ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (σ • rot90 u) := by
    intro σ p hp q hq hqH hpq
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [h, inner_neg_left, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  constructor
  · obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := hA.rigidPiece_translate' hHA ((1 : ℝ) • rot90 u)
      (by rw [one_smul]; exact rot90_ne_zero hu0) (hperp 1) hrung
    rw [one_smul] at hin
    exact ⟨t, ht, t', ht', ht'H, hd, hin⟩
  · obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := hA.rigidPiece_translate' hHA ((-1 : ℝ) • rot90 u)
      (by rw [neg_one_smul, neg_ne_zero]; exact rot90_ne_zero hu0) (hperp (-1)) hrung
    rw [neg_one_smul, inner_neg_right] at hin
    exact ⟨t, ht, t', ht', ht'H, hd, by linarith⟩
end Erdos99Lean
end

section -- E99Hoop.Dens.DiskRim
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
noncomputable def circ (c : Pl) (R α : ℝ) : Pl := c + R • e α
noncomputable def arcMeasure (c : Pl) (R : ℝ) (G' : Set Pl) : Measure Pl :=
  (Measure.map (circ c R) (ENNReal.ofReal R • volume.restrict (Ioc (-Real.pi) Real.pi))).restrict G'
lemma e_eq (α : ℝ) : e α = Real.cos α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.sin α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [e]
lemma J_e_eq (α : ℝ) : J (e α) = (-Real.sin α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.cos α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [e, J]
lemma hasDerivAt_e (α : ℝ) : HasDerivAt e (J (e α)) α := by
  have h1 : e = fun α => Real.cos α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.sin α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext e_eq
  rw [J_e_eq, h1]
  exact ((Real.hasDerivAt_cos α).smul_const _).add ((Real.hasDerivAt_sin α).smul_const _)
lemma hasDerivAt_J_e (α : ℝ) : HasDerivAt (fun α => J (e α)) (-e α) α := by
  have h1 : (fun α => J (e α)) = fun α => (-Real.sin α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.cos α • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext J_e_eq
  have h2 : -e α = (-Real.cos α) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (-Real.sin α) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [e_eq, neg_add, neg_smul, neg_smul]
  rw [h1, h2]
  exact ((Real.hasDerivAt_sin α).neg.smul_const _).add ((Real.hasDerivAt_cos α).smul_const _)
lemma continuous_e : Continuous e := continuous_iff_continuousAt.2 fun α => (hasDerivAt_e α).continuousAt
lemma continuous_J_e : Continuous fun α => J (e α) := continuous_iff_continuousAt.2 fun α => (hasDerivAt_J_e α).continuousAt
lemma continuous_circ (c : Pl) (R : ℝ) : Continuous (circ c R) := continuous_const.add (continuous_e.const_smul R)
lemma expand_e (α : ℝ) (v : Pl) : v = inner ℝ v (e α) • e α + inner ℝ v (J (e α)) • J (e α) := by
  have h := Real.sin_sq_add_cos_sq α
  ext k
  fin_cases k
  · simp [E99Hoop.inner_eq]
    linear_combination (-v 0) * h
  · simp [E99Hoop.inner_eq]
    linear_combination (-v 1) * h
lemma integral_polar (c : Pl) (f : Pl → ℝ) :
    ∫ z, f z = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (circ c p.1 p.2) := by
  let T : ℝ × ℝ → Pl := fun p => WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm p)
  have hT : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hTe : MeasurableEmbedding T :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have h1 : ∫ z, f z = ∫ z, f (c + z) := (integral_add_left_eq_self f c).symm
  rw [h1, ← hT.integral_comp hTe, ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ => ?_
  simp only [smul_eq_mul]
  congr 2
  rw [circ]
  congr 1
  ext k
  fin_cases k <;> simp [T, e, MeasurableEquiv.finTwoArrow]
theorem green_disk (c : Pl) {R : ℝ} (hR : 0 < R) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (v : Pl) :
    ∫ z in ball c R, fderiv ℝ φ z v = R * ∫ α in (-Real.pi)..Real.pi, φ (circ c R α) * inner ℝ v (e α) := by
  have hpi := Real.pi_pos
  let A : ℝ → ℝ → ℝ := fun ρ α => φ (circ c ρ α) * inner ℝ v (e α) + ρ * (fderiv ℝ φ (circ c ρ α) (e α) * inner ℝ v (e α))
  let B : ℝ → ℝ → ℝ := fun ρ α => ρ * fderiv ℝ φ (circ c ρ α) (J (e α)) * inner ℝ v (J (e α)) - φ (circ c ρ α) * inner ℝ v (e α)
  have hAB : ∀ ρ α, ρ * fderiv ℝ φ (circ c ρ α) v = A ρ α + B ρ α := by
    intro ρ α
    simp only [A, B]
    conv_lhs => rw [expand_e α v]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hcirc : Continuous fun p : ℝ × ℝ => circ c p.1 p.2 :=
    continuous_const.add (continuous_fst.smul (continuous_e.comp continuous_snd))
  have he2 : Continuous fun p : ℝ × ℝ => e p.2 := continuous_e.comp continuous_snd
  have hJ2 : Continuous fun p : ℝ × ℝ => J (e p.2) := continuous_J_e.comp continuous_snd
  have hφ2 : Continuous fun p : ℝ × ℝ => φ (circ c p.1 p.2) := hφ.cont.comp hcirc
  have hD2 : Continuous fun p : ℝ × ℝ => fderiv ℝ φ (circ c p.1 p.2) := hφ.cont_fderiv.comp hcirc
  have hAc : Continuous fun p : ℝ × ℝ => A p.1 p.2 :=
    (hφ2.mul (continuous_const.inner he2)).add (continuous_fst.mul ((hD2.clm_apply he2).mul (continuous_const.inner he2)))
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 :=
    ((continuous_fst.mul (hD2.clm_apply hJ2)).mul (continuous_const.inner hJ2)).sub (hφ2.mul (continuous_const.inner he2))
  have h1 : ∫ z in ball c R, fderiv ℝ φ z v = ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, (A p.1 p.2 + B p.1 p.2) := by
    rw [← integral_indicator isOpen_ball.measurableSet, integral_polar c]
    have hdist : ∀ p : ℝ × ℝ, 0 < p.1 → dist (circ c p.1 p.2) c = p.1 := fun p hp => by
      rw [dist_eq_norm, circ, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hp.le]
    have h2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * (ball c R).indicator (fun z => fderiv ℝ φ z v) (circ c p.1 p.2) =
        ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, (A p.1 p.2 + B p.1 p.2) := by
      rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo), ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · have hp1 : 0 < p.1 := hp.1
        rw [indicator_of_mem hp]
        by_cases hpR : p.1 < R
        · rw [indicator_of_mem (show p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp1, hpR⟩, hp.2⟩),
            indicator_of_mem (show circ c p.1 p.2 ∈ ball c R by rw [mem_ball, hdist p hp1]; exact hpR), ← hAB]
        · rw [indicator_of_notMem (fun h : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi => hpR h.1.2),
            indicator_of_notMem (show circ c p.1 p.2 ∉ ball c R by rw [mem_ball, hdist p hp1]; exact hpR), mul_zero]
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h : p ∈ Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi => hp ⟨h.1.1, h.2⟩]
    rw [h2]
    refine setIntegral_congr_set ?_
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  have hint : ∀ {F : ℝ × ℝ → ℝ}, Continuous F → IntegrableOn F (Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi) (volume.prod volume) := fun hF =>
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hda : ∀ ρ α, HasDerivAt (fun ρ => circ c ρ α) (e α) ρ := fun ρ α => by
    have := ((hasDerivAt_id ρ).smul_const (e α)).const_add c
    rw [one_smul] at this
    exact this
  have hdb : ∀ ρ α, HasDerivAt (fun α => circ c ρ α) (ρ • J (e α)) α := fun ρ α => ((hasDerivAt_e α).const_smul ρ).const_add c
  have hA : ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, A p.1 p.2 = R * ∫ α in (-Real.pi)..Real.pi, φ (circ c R α) * inner ℝ v (e α) := by
    have h0 := hint hAc
    rw [IntegrableOn, ← Measure.prod_restrict] at h0
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ h0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith)]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    simp only
    rw [← intervalIntegral.integral_of_le hR.le]
    have hd : ∀ ρ ∈ uIcc 0 R, HasDerivAt (fun ρ => ρ * (φ (circ c ρ α) * inner ℝ v (e α))) (A ρ α) ρ := by
      intro ρ _
      have h3 : HasDerivAt (fun ρ => φ (circ c ρ α)) (fderiv ℝ φ (circ c ρ α) (e α)) ρ :=
        HasFDerivAt.comp_hasDerivAt (f := fun ρ => circ c ρ α) ρ (hφ.diff _).hasFDerivAt (hda ρ α)
      refine ((hasDerivAt_id ρ).mul (h3.mul_const (inner ℝ v (e α)))).congr_deriv ?_
      simp only [A, id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hAc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    ring
  have hB : ∫ p in Ioc 0 R ×ˢ Ioc (-Real.pi) Real.pi, B p.1 p.2 = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hint hBc)]
    refine (integral_congr_ae (ae_of_all _ fun ρ => ?_)).trans (integral_zero _ _)
    simp only
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ α ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun α => φ (circ c ρ α) * inner ℝ v (J (e α))) (B ρ α) α := by
      intro α _
      have h3 : HasDerivAt (fun α => φ (circ c ρ α)) (fderiv ℝ φ (circ c ρ α) (ρ • J (e α))) α :=
        HasFDerivAt.comp_hasDerivAt (f := fun α => circ c ρ α) α (hφ.diff _).hasFDerivAt (hdb ρ α)
      have h4 : HasDerivAt (fun α => inner ℝ v (J (e α))) (inner ℝ v (-e α)) α := by
        have := (hasDerivAt_const α v).inner ℝ (hasDerivAt_J_e α)
        rw [inner_zero_left, add_zero] at this
        exact this
      refine (h3.mul h4).congr_deriv ?_
      simp only [B, map_smul, smul_eq_mul, inner_neg_right]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hBc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have h5 : e (-Real.pi) = e Real.pi := by
      have := e_add_two_pi (-Real.pi)
      rw [← this]
      congr 1
      ring
    simp only [circ, h5, sub_self]
  rw [h1, integral_add, hA, hB, add_zero]
  · have := hint hAc
    rwa [← Measure.volume_eq_prod] at this
  · have := hint hBc
    rwa [← Measure.volume_eq_prod] at this
lemma arcMeasure_apply (c : Pl) (R : ℝ) {G' S : Set Pl} (hS : MeasurableSet S) (hG' : MeasurableSet G') :
    arcMeasure c R G' S = ENNReal.ofReal R * volume ({α : ℝ | circ c R α ∈ S ∩ G'} ∩ Ioc (-Real.pi) Real.pi) := by
  have hm : MeasurableSet {α : ℝ | circ c R α ∈ S ∩ G'} := (continuous_circ c R).measurable (hS.inter hG')
  rw [arcMeasure, Measure.restrict_apply hS, Measure.map_apply (continuous_circ c R).measurable (hS.inter hG'), Measure.smul_apply,
    smul_eq_mul]
  congr 1
  exact Measure.restrict_apply hm
instance arcMeasure_finite (c : Pl) (R : ℝ) (G' : Set Pl) : IsFiniteMeasure (arcMeasure c R G') := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal R • (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [arcMeasure]
  infer_instance
lemma integral_arc (c : Pl) {R : ℝ} (hR : 0 < R) {G' : Set Pl} (hG' : IsOpen G') {f : Pl → ℝ} (hf : Continuous f)
    (h0 : ∀ z ∉ G', f z = 0) : ∫ z, f z ∂(arcMeasure c R G') = R * ∫ α in (-Real.pi)..Real.pi, f (circ c R α) := by
  have hpi := Real.pi_pos
  rw [arcMeasure, ← integral_indicator hG'.measurableSet]
  have h1 : G'.indicator f = f := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra h
    exact hz (h0 z h)
  rw [h1, integral_map (continuous_circ c R).measurable.aemeasurable hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hR.le, intervalIntegral.integral_of_le (by linarith), smul_eq_mul]
theorem isRim_disk (c : Pl) {R : ℝ} (hR : 0 < R) {G' : Set Pl} (hG' : IsOpen G') (hsub : G' ⊆ ball c (2 * R)) :
    IsRim (ball c R ∩ G') G' (arcMeasure c R G') (fun z => R⁻¹ • (z - c)) 1 := by
  have hpi := Real.pi_pos
  have hfr : G' ∩ frontier (ball c R ∩ G') = sphere c R ∩ G' := by
    rw [inter_comm, frontier_inter_open_inter hG', frontier_ball c hR.ne']
  have hsph : ∀ α, circ c R α ∈ sphere c R := fun α => by
    rw [mem_sphere, dist_eq_norm, circ, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hR.le]
  have hconc : arcMeasure c R G' (G' ∩ frontier (ball c R ∩ G'))ᶜ = 0 := by
    rw [hfr, arcMeasure_apply c R (isClosed_sphere.measurableSet.inter hG'.measurableSet).compl hG'.measurableSet]
    have : {α : ℝ | circ c R α ∈ (sphere c R ∩ G')ᶜ ∩ G'} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun α hα => hα.1 ⟨hsph α, hα.2⟩
    rw [this, empty_inter, measure_empty, mul_zero]
  have hnc : Continuous fun z : Pl => R⁻¹ • (z - c) := (continuous_id.sub continuous_const).const_smul R⁻¹
  refine ⟨isOpen_ball.inter hG', hG', inter_subset_right, ?_, hconc, hnc.measurable, ?_, ?_, ?_⟩
  · rw [hfr]
    exact measure_mono_null inter_subset_left (Measure.addHaar_sphere _ c R)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hconc] with z hz
    rw [hfr] at hz
    have h1 := (not_not.1 hz).1
    rw [mem_sphere, dist_eq_norm] at h1
    rw [norm_smul, h1, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne']
  · intro p hp ρ hρ hpρ
    rw [hfr] at hp
    have hpn : ‖p - c‖ = R := by rw [← dist_eq_norm]; exact hp.1
    have hρR : ρ < R := by
      have h1 : p + (ρ / R) • (p - c) ∈ closedBall p ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hpn, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hR.ne']
      have h2 := hsub (hpρ h1)
      rw [mem_ball, dist_eq_norm, show p + (ρ / R) • (p - c) - c = (1 + ρ / R) • (p - c) by rw [add_smul, one_smul]; abel,
        norm_smul, hpn, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hR.ne'] at h2
      linarith
    obtain ⟨β, hβ, hpβ⟩ : ∃ β ∈ Ioc (-Real.pi) Real.pi, p = circ c R β := by
      let w : ℂ := ⟨(p - c) 0, (p - c) 1⟩
      have hw : ‖w‖ = R := by
        rw [← hpn, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
        congr 1
        simp only [w, Real.norm_eq_abs, sq_abs]
        ring
      refine ⟨Complex.arg w, Complex.arg_mem_Ioc w, ?_⟩
      have h1 := Complex.norm_mul_cos_arg w
      have h2 := Complex.norm_mul_sin_arg w
      rw [hw] at h1 h2
      have h3 : p - c = R • e (Complex.arg w) := by
        ext k
        have h4 : (p - c) 0 = R * Real.cos (Complex.arg w) := h1.symm
        have h5 : (p - c) 1 = R * Real.sin (Complex.arg w) := h2.symm
        fin_cases k
        · simpa [e] using h4
        · simpa [e] using h5
      rw [circ, ← h3]
      abel
    have hlip : ∀ α, dist (circ c R α) p ≤ R * |α - β| := by
      intro α
      have h1 : dist (e α) (e β) ≤ 1 * dist α β := by
        have h2 : LipschitzWith 1 e := by
          refine lipschitzWith_of_nnnorm_deriv_le (fun α => (hasDerivAt_e α).differentiableAt) fun α => ?_
          rw [(hasDerivAt_e α).deriv, ← NNReal.coe_le_coe, coe_nnnorm]
          have h3 : ‖J (e α)‖ ^ 2 = 1 := by
            rw [norm_sq_eq]
            simp
          have h4 := norm_nonneg (J (e α))
          have : ‖J (e α)‖ ≤ 1 := by nlinarith
          simpa using this
        exact h2.dist_le_mul α β
      rw [hpβ, dist_eq_norm, circ, circ, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
      rw [one_mul, Real.dist_eq] at h1
      exact mul_le_mul_of_nonneg_left h1 hR.le
    set k := ρ / R with hk
    have hk0 : 0 < k := by positivity
    have hk1 : k < 1 := (div_lt_one hR).2 hρR
    have hRk : R * k = ρ := by rw [hk]; field_simp
    have hpi3 := Real.two_le_pi
    have hsubset : ∀ α, |α - β| ≤ k → circ c R α ∈ closedBall p ρ ∩ G' := by
      intro α hα
      have h1 : circ c R α ∈ closedBall p ρ := by
        rw [mem_closedBall]
        exact (hlip α).trans ((mul_le_mul_of_nonneg_left hα hR.le).trans hRk.le)
      exact ⟨h1, hpρ h1⟩
    have hlen : ENNReal.ofReal k ≤ volume ({α : ℝ | circ c R α ∈ closedBall p ρ ∩ G'} ∩ Ioc (-Real.pi) Real.pi) := by
      rcases le_total β 0 with h0 | h0
      · refine le_trans (le_of_eq ?_) (measure_mono (s := Ioc β (β + k)) fun α hα => ⟨hsubset α ?_, ?_⟩)
        · rw [Real.volume_Ioc]
          congr 1
          ring
        · exact abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
        · exact ⟨by linarith [hα.1, hβ.1], by linarith [hα.2]⟩
      · refine le_trans (le_of_eq ?_) (measure_mono (s := Ioc (β - k) β) fun α hα => ⟨hsubset α ?_, ?_⟩)
        · rw [Real.volume_Ioc]
          congr 1
          ring
        · exact abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩
        · exact ⟨by linarith [hα.1], hα.2.trans hβ.2⟩
    have h6 : ENNReal.ofReal ρ ≤ arcMeasure c R G' (closedBall p ρ) := by
      rw [arcMeasure_apply c R isClosed_closedBall.measurableSet hG'.measurableSet]
      calc ENNReal.ofReal ρ = ENNReal.ofReal R * ENNReal.ofReal k := by rw [← ENNReal.ofReal_mul hR.le, hRk]
        _ ≤ _ := by gcongr
    have h7 := ENNReal.toReal_mono (measure_ne_top _ _) h6
    rw [ENNReal.toReal_ofReal hρ.le] at h7
    rw [measureReal_def, one_mul]
    exact h7
  · intro φ v hφ
    have e1 : ∫ z in ball c R ∩ G', fderiv ℝ φ z v = ∫ z in ball c R, fderiv ℝ φ z v := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet inter_subset_left fun z hz => ?_).symm
      rw [hφ.fderiv_eq_zero fun h => hz.2 ⟨hz.1, h⟩]
      rfl
    rw [e1, green_disk c hR hφ v, integral_arc (f := fun z => φ z * inner ℝ v (R⁻¹ • (z - c))) c hR hG' (hφ.cont.mul (continuous_const.inner hnc))
      (fun z hz => by rw [hφ.eq_zero hz, zero_mul])]
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    simp only [circ]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
end E99Hoop.Dens
end

section -- E99Hoop.Dens.HalfRim
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
def halfPlane (x₀ ν : Pl) : Set Pl := {z | inner ℝ (z - x₀) ν < 0}
noncomputable def lineMeasure (x₀ τ : Pl) (G' : Set Pl) : Measure Pl :=
  (Measure.map (fun t : ℝ => x₀ + t • τ) volume).restrict G'
variable {τ ν x₀ : Pl}
lemma isOpen_halfPlane (x₀ ν : Pl) : IsOpen (halfPlane x₀ ν) :=
  isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
lemma line_continuous (x₀ τ : Pl) : Continuous fun t : ℝ => x₀ + t • τ :=
  continuous_const.add (continuous_id.smul continuous_const)
lemma frontier_halfPlane (hν : ‖ν‖ = 1) (x₀ : Pl) : frontier (halfPlane x₀ ν) = {z | inner ℝ (z - x₀) ν = 0} := by
  refine Subset.antisymm (frontier_lt_subset_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const) ?_
  intro z hz
  have hz : inner ℝ (z - x₀) ν = 0 := hz
  rw [frontier_eq (isOpen_halfPlane x₀ ν)]
  refine ⟨?_, fun h => ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨z - (ε / 2) • ν, ?_, ?_⟩
    · change inner ℝ (z - (ε / 2) • ν - x₀) ν < 0
      rw [show z - (ε / 2) • ν - x₀ = (z - x₀) - (ε / 2) • ν by abel, inner_sub_left, hz, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν]
      linarith
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, hν, Real.norm_of_nonneg (by positivity)]
      linarith
  · have h : inner ℝ (z - x₀) ν < 0 := h
    exact absurd hz h.ne
lemma flux_half_tangent (hτ : IsFrame τ ν) {G : Set Pl} {φ : Pl → ℝ} (hφ : IsTest G φ) (x₀ : Pl) :
    ∫ z in halfPlane x₀ ν, fderiv ℝ φ z τ = 0 := by
  have hm := (isOpen_halfPlane x₀ ν).measurableSet
  have h1 : ∀ u : ℝ, shiftInt (halfPlane x₀ ν) φ (u • τ) = shiftInt (halfPlane x₀ ν) φ 0 := by
    intro u
    rw [shiftInt_eq_integral_indicator hm, shiftInt_eq_integral_indicator hm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 : y - u • τ ∈ halfPlane x₀ ν ↔ y - 0 ∈ halfPlane x₀ ν := by
      change inner ℝ (y - u • τ - x₀) ν < 0 ↔ inner ℝ (y - 0 - x₀) ν < 0
      rw [show y - u • τ - x₀ = (y - x₀) - u • τ by abel, inner_sub_left, real_inner_smul_left, hτ.orth, mul_zero, sub_zero, sub_zero]
    change (halfPlane x₀ ν).indicator (fun _ => (1 : ℝ)) (y - u • τ) * φ y = (halfPlane x₀ ν).indicator (fun _ => (1 : ℝ)) (y - 0) * φ y
    by_cases h : y - 0 ∈ halfPlane x₀ ν
    · rw [indicator_of_mem h, indicator_of_mem (h2.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h2.1 h')]
  have h3 : HasDerivAt (fun u : ℝ => shiftInt (halfPlane x₀ ν) φ (u • τ)) (shiftInt (halfPlane x₀ ν) (fderiv ℝ φ) ((0 : ℝ) • τ) τ) 0 := by
    have h4 := hasFDerivAt_shiftInt (halfPlane x₀ ν) hφ ((0 : ℝ) • τ)
    have h5 : HasDerivAt (fun u : ℝ => u • τ) τ (0 : ℝ) := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const τ
      rw [one_smul] at this
      exact this
    exact HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => u • τ) 0 h4 h5
  have h6 : HasDerivAt (fun u : ℝ => shiftInt (halfPlane x₀ ν) φ (u • τ)) 0 0 := by
    simp_rw [h1]
    exact hasDerivAt_const _ _
  have h7 := h3.unique h6
  rw [shiftInt_apply _ hφ] at h7
  simpa [shiftInt] using h7
lemma integral_line {G' : Set Pl} (hG' : IsOpen G') {f : Pl → ℝ} (hf : Continuous f) (h0 : ∀ z ∉ G', f z = 0) (x₀ τ : Pl) :
    ∫ z, f z ∂(lineMeasure x₀ τ G') = ∫ t : ℝ, f (x₀ + t • τ) := by
  rw [lineMeasure, ← integral_indicator hG'.measurableSet]
  have h1 : G'.indicator f = f := by
    refine indicator_eq_self.2 fun z hz => ?_
    by_contra h
    exact hz (h0 z h)
  rw [h1, integral_map (line_continuous x₀ τ).measurable.aemeasurable hf.aestronglyMeasurable]
lemma lineMeasure_apply {G' S : Set Pl} (hS : MeasurableSet S) (hG' : MeasurableSet G') (x₀ τ : Pl) :
    lineMeasure x₀ τ G' S = volume {t : ℝ | x₀ + t • τ ∈ S ∩ G'} := by
  rw [lineMeasure, Measure.restrict_apply hS, Measure.map_apply (line_continuous x₀ τ).measurable (hS.inter hG')]
  rfl
lemma lineMeasure_finite (hτ : ‖τ‖ = 1) {G' : Set Pl} (hG' : IsOpen G') (hb : Bornology.IsBounded G') (x₀ : Pl) :
    IsFiniteMeasure (lineMeasure x₀ τ G') := by
  refine ⟨?_⟩
  rw [lineMeasure_apply MeasurableSet.univ hG'.measurableSet, univ_inter]
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  refine (measure_mono (t := Icc (-R) R) fun t ht => ?_).trans_lt (by simp)
  have h1 := hR ht
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hτ, mul_one] at h1
  exact abs_le.1 h1
theorem isRim_half (hτ : IsFrame τ ν) (x₀ : Pl) {G' : Set Pl} (hG' : IsOpen G') (hb : Bornology.IsBounded G') :
    IsRim (halfPlane x₀ ν ∩ G') G' (lineMeasure x₀ τ G') (fun _ => ν) 1 := by
  have hfr : G' ∩ frontier (halfPlane x₀ ν ∩ G') = {z | inner ℝ (z - x₀) ν = 0} ∩ G' := by
    rw [inter_comm, frontier_inter_open_inter hG', frontier_halfPlane hτ.norm_right]
  have hlin : ∀ t : ℝ, inner ℝ (x₀ + t • τ - x₀) ν = 0 := fun t => by
    rw [add_sub_cancel_left, real_inner_smul_left, hτ.orth, mul_zero]
  have hlm : MeasurableSet {z : Pl | inner ℝ (z - x₀) ν = 0} :=
    (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hfin := lineMeasure_finite hτ.norm_left hG' hb x₀
  refine ⟨(isOpen_halfPlane x₀ ν).inter hG', hG', inter_subset_right, ?_, ?_, measurable_const,
    ae_of_all _ fun _ => hτ.norm_right, ?_, ?_⟩
  · rw [hfr]
    obtain ⟨R, hR⟩ := hb.subset_ball_lt 0 x₀
    have h1 := hτ.strip_le x₀ hR.1.le le_rfl
    rw [mul_zero] at h1
    have h2 : volume.real {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0} = 0 := le_antisymm h1 measureReal_nonneg
    have h3 : volume {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0} ≠ ⊤ :=
      ((measure_mono fun z (hz : z ∈ {z | z ∈ ball x₀ R ∧ |inner ℝ (z - x₀) ν| ≤ 0}) => hz.1).trans_lt (measure_ball_lt_top (x := x₀) (r := R))).ne
    refine measure_mono_null ?_ ((measureReal_eq_zero_iff h3).1 h2)
    rintro z ⟨hz1, hz2⟩
    exact ⟨hR.2 hz2, by rw [show inner ℝ (z - x₀) ν = 0 from hz1, abs_zero]⟩
  · rw [hfr, lineMeasure_apply (hlm.inter hG'.measurableSet).compl hG'.measurableSet]
    have : {t : ℝ | x₀ + t • τ ∈ ({z | inner ℝ (z - x₀) ν = 0} ∩ G')ᶜ ∩ G'} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun t ht => ht.1 ⟨hlin t, ht.2⟩
    rw [this, measure_empty]
  · intro p hp ρ hρ hpρ
    rw [hfr] at hp
    have hp0 : inner ℝ (p - x₀) ν = 0 := hp.1
    set t₀ := inner ℝ τ (p - x₀) with ht₀
    have hpe : p = x₀ + t₀ • τ := by
      have h1 := hτ.expand (p - x₀)
      rw [real_inner_comm (p - x₀) ν, hp0, zero_smul, add_zero] at h1
      rw [ht₀, ← h1]
      abel
    have h2 : Icc (t₀ - ρ) (t₀ + ρ) ⊆ {t : ℝ | x₀ + t • τ ∈ closedBall p ρ ∩ G'} := by
      intro t ht
      have h3 : x₀ + t • τ ∈ closedBall p ρ := by
        rw [mem_closedBall, dist_eq_norm, hpe, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hτ.norm_left, mul_one,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      exact ⟨h3, hpρ h3⟩
    have h4 := measure_mono (μ := (volume : Measure ℝ)) h2
    rw [← lineMeasure_apply isClosed_closedBall.measurableSet hG'.measurableSet, Real.volume_Icc] at h4
    have h5 := ENNReal.toReal_mono (measure_ne_top _ _) h4
    rw [ENNReal.toReal_ofReal (by linarith)] at h5
    rw [measureReal_def]
    linarith
  · intro φ v hφ
    have hi := hφ.integrable_fderiv_apply
    have hHm := (isOpen_halfPlane x₀ ν).measurableSet
    have e1 : ∫ z in halfPlane x₀ ν ∩ G', fderiv ℝ φ z v = ∫ z in halfPlane x₀ ν, fderiv ℝ φ z v := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hHm inter_subset_left fun z hz => ?_).symm
      rw [hφ.fderiv_eq_zero fun h => hz.2 ⟨hz.1, h⟩]
      rfl
    have e2 : ∀ z, fderiv ℝ φ z v = inner ℝ τ v * fderiv ℝ φ z τ + inner ℝ ν v * fderiv ℝ φ z ν := by
      intro z
      conv_lhs => rw [hτ.expand v]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e1]
    simp_rw [e2]
    rw [integral_add ((hi τ).const_mul _).integrableOn ((hi ν).const_mul _).integrableOn, integral_const_mul, integral_const_mul,
      flux_half_tangent hτ hφ, mul_zero, zero_add, show ∫ z in halfPlane x₀ ν, fderiv ℝ φ z ν = ∫ t : ℝ, φ (x₀ + t • τ) from
        hτ.flux_half hφ x₀, integral_mul_const, integral_line hG' hφ.cont (fun z hz => hφ.eq_zero hz), real_inner_comm, mul_comm]
end E99Hoop.Dens
end

section -- E99Hoop.Dens.RimCount
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
universe u
variable {ι : Type u} {G G' : Set Pl} {m σ : Measure Pl} {E : ι → Set Pl} {n : Pl → Pl} {C₁ : ℝ} {g : ι → Pl → Pl}
noncomputable def rimTerm (σ : Measure Pl) (n : Pl → Pl) (g : ι → Pl → Pl) (φ : Pl → ℝ) (V : ι → Pl → Pl) (i : ι) : ℝ :=
  ∫ z in {z | g i z = n z}, φ z * inner ℝ (V i z) (n z) ∂σ
lemma flux_sub_rim (hg : RimStructure G G' m σ n E C₁ g) {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {φ : Pl → ℝ}
    (hφ : IsTest G' φ) (i : ι) :
    ∫ z, φ z * inner ℝ (V i z) (g i z) ∂(m.restrict G) = (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i := by
  have h := hg.flux i (fun z => φ z • V i z) (hφ.smooth.smul (hV i)) hφ.compact.smul_right
    ((tsupport_smul_subset_left φ (V i)).trans hφ.supp)
  simp only [real_inner_smul_left] at h
  rw [rimTerm, h]
  ring
theorem rim_count [Countable ι] [IsFiniteMeasure m] (hG : MeasurableSet G) (hg : RimStructure G G' m σ n E C₁ g)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G' φ) (h0 : ∀ x, 0 ≤ φ x) {q : ℝ} (hq : 0 ≤ q)
    (hVq : ∀ᵐ x ∂(m.restrict G), ∀ i j, PairAt (m.restrict G) E g x i j → inner ℝ (V i x - V j x) (g i x) ≤ q) :
    ∃ S, HasSum (fun i => (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i) S ∧ S ≤ q * ∫ x in G, φ x ∂m := by
  obtain ⟨S, h1, h2⟩ := count_density hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair (fun i => (hV i).continuous) hΛ0
    (fun i => by filter_upwards [ae_restrict_mem hG] with x hx using hΛ i x hx) (hφ.integrable _) h0 hq hVq
  exact ⟨S, h1.congr_fun fun i => (flux_sub_rim hg hV hφ i).symm, h2⟩
theorem rim_count_abs [Countable ι] [IsFiniteMeasure m] (hG : MeasurableSet G) (hg : RimStructure G G' m σ n E C₁ g)
    {V : ι → Pl → Pl} (hV : ∀ i, ContDiff ℝ 1 (V i)) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ x ∈ G, ‖V i x‖ ≤ Λ)
    {φ : Pl → ℝ} (hφ : IsTest G' φ) (h0 : ∀ x, 0 ≤ φ x) {κ b : ℝ} (hκ : 0 ≤ κ) (hb0 : 0 < b)
    (hVκ : ∀ i j, ∀ x ∈ G, ‖V i x - V j x‖ ≤ κ) (hgb : ∀ᵐ x ∂(m.restrict G), ∀ i, ‖g i x‖ ≤ 1 / b) :
    ∃ S, HasSum (fun i => (∫ z in E i, divg (fun z => φ z • V i z) z) - rimTerm σ n g φ V i) S ∧ |S| ≤ κ / b * ∫ x in G, φ x ∂m := by
  obtain ⟨S, h1, h2⟩ := count_density_abs hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair (fun i => (hV i).continuous) hΛ0
    (fun i => by filter_upwards [ae_restrict_mem hG] with x hx using hΛ i x hx) (hφ.integrable _) h0 hκ hb0
    (by filter_upwards [ae_restrict_mem hG] with x hx i j using hVκ i j x hx) hgb
  exact ⟨S, h1.congr_fun fun i => (flux_sub_rim hg hV hφ i).symm, h2⟩
end E99Hoop.Dens
end

section -- E99Hoop.Cert.Spec
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
def IsPack (w n x : ℕ) (f : ℕ → ℤ) : Prop := (x : ℤ) = ∑ i ∈ Finset.range n, f i * 2 ^ (w * i)
namespace Par
variable (P : Par)
def n : ℕ := P.c * P.nc
def nn : ℕ := 12 * 2 ^ P.L
def mm : ℕ := 12 * 2 ^ P.L / (P.c * P.nc)
def sX : ℕ := P.sm + (P.se + 1) - P.sx
def tau : ℕ := 20 + P.ff - P.L
def st : ℕ := 12 * 2 ^ 20 / (P.c * P.nc)
def bX : ℕ := 2 ^ (P.F - 2 - P.sX)
def kY : ℕ := 2 ^ (P.sx + 4) * P.tt
def k0 : ℕ := 2 ^ (P.sx + 4) * (P.tt * P.tt)
structure Good : Prop where
  c_lo : 3 ≤ P.c
  c_hi : P.c ≤ 45
  nc_pos : 0 < P.nc
  nc_three : 3 ∣ P.nc
  su_lo : 24 ≤ P.su
  su_hi : 2 * P.su + 3 ≤ P.F
  se_lo : 8 ≤ P.se
  se_hi : P.se < P.su
  sw_lo : 10 ≤ P.sw
  smsw : P.sm + P.sw + 4 ≤ P.F
  smse : P.sm + P.se + 6 ≤ P.F
  sm_lo : 20 ≤ P.sm
  sx_lo : 16 ≤ P.sx
  sx_hi : P.sx + 2 ≤ P.sm + P.se
  bx_sx : P.sx ≤ P.F - 2 - P.sX
  bx_hi : P.F - 2 - P.sX ≤ P.sx + 4
  tt_lo : 1024 ≤ P.tt
  tests : 81 * (2 * P.k0) < 2 ^ (P.F - 1)
  y_fits : 2 ^ (P.sx + 8) * P.tt < 2 ^ P.F
  nodes : P.c * P.nc ∣ 12 * 2 ^ P.L
  turns : P.c * P.nc ∣ 12 * 2 ^ 20
  L_hi : P.L ≤ 20 + P.ff
  tau_sw : P.sw ≤ 3 * P.tau
end Par
abbrev Dig := ℕ → ℕ → ℕ → ℕ → ℤ × ℤ
def waveNum (groups : List (List Wave)) (p : ℕ) : ℕ := (groups.getD p []).length
def CircHolds (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) : Prop :=
  T.length = P.mm ∧ ∀ r < P.mm, (T.getD r []).length = 5 ∧ ∀ p < 5, ((T.getD r []).getD p []).length = waveNum groups p ∧
    ∀ i < waveNum groups p, IsPack P.F P.n (((T.getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td r p i j).1 + 2 ^ P.sm) ∧
      IsPack P.F P.n (((T.getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td r p i j).2 + 2 ^ P.sm)
def CircBd (P : Par) (groups : List (List Wave)) (td : Dig) : Prop :=
  ∀ r < P.mm, ∀ j < P.n, 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|) ≤ 2 ^ P.sm
def ETabHolds (P : Par) (groups : List (List Wave)) (E : List (List (List Pr))) (ed : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  E.length = 5 ∧ ∀ p < 5, (E.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((E.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, IsPack (47 * P.F) P.c (((E.getD p []).getD i []).getD z ⟨0, 0⟩).re (fun l => (ed p i (P.c * z + l)).1 + 2 ^ (P.se + 1)) ∧
      IsPack (47 * P.F) P.c (((E.getD p []).getD i []).getD z ⟨0, 0⟩).im (fun l => (ed p i (P.c * z + l)).2 + 2 ^ (P.se + 1))
def EBd (P : Par) (groups : List (List Wave)) (ed : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, 16 * |(ed p i j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(ed p i j).2| ≤ 17 * 2 ^ P.se
structure CornerGood (P : Par) (C : Corner) : Prop where
  pos : ∀ nd ∈ C.pos, nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s
  neg : ∀ nd ∈ C.neg, nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s
  bal : (C.pos.map Node.w).sum = (C.neg.map Node.w).sum
  wt : 4 * (C.pos.map Node.w).sum ≤ 11 * 2 ^ P.sw
  rot : C.rot < P.n
def ndSum (P : Par) (f : ℕ → ℕ → ℤ) (l : List Node) (j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * f nd.r ((j + nd.s / P.F) % P.n)).sum
def Gint (P : Par) (td : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ :=
  ((ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw,
   (ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw)
def Xint (P : Par) (td ed : Dig) (Cs : List Corner) (p i j : ℕ) : ℤ × ℤ :=
  (((Cs.map fun C : Corner => (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2).sum
      + 2 ^ (P.sX - 1)) / 2 ^ P.sX,
   ((Cs.map fun C : Corner => (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1).sum
      + 2 ^ (P.sX - 1)) / 2 ^ P.sX)
def Wave.sg (w : Wave) : ℤ := if w.up then 1 else -1
def Yint (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (p y j : ℕ) : ℤ × ℤ :=
  (∑ i ∈ Finset.range (waveNum groups p), ((X p i j).1 * ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) -
      ((groups.getD p []).getD i ⟨0, true⟩).sg * (X p i j).2 * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)),
   ∑ i ∈ Finset.range (waveNum groups p), ((X p i j).2 * ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
      ((groups.getD p []).getD i ⟨0, true⟩).sg * (X p i j).1 * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)))
def Vint (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (σ : ℤ) (x y j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p y j).1 * ct (p * x) - σ * (Yint groups ct sn X p y j).2 * sn (p * x))
def Six (t f0 f1 f2 f3 : ℤ) : Prop :=
  f0 ≤ t ∧ -2 * f0 + 33 * f1 + 6 * f2 - f3 ≤ 36 * t ∧ -5 * f0 + 54 * f1 + 27 * f2 - 4 * f3 ≤ 72 * t ∧ -f0 + 9 * f1 + 9 * f2 - f3 ≤ 16 * t ∧
    -4 * f0 + 27 * f1 + 54 * f2 - 5 * f3 ≤ 72 * t ∧ -f0 + 6 * f1 + 33 * f2 - 2 * f3 ≤ 36 * t
def TrigHolds (P : Par) (tr : Trig) (ct sn : ℕ → ℤ) : Prop :=
  ∀ q < 5, IsPack P.F 48 (tr.c.getD q 0) (fun y => ct (q * y) + P.tt) ∧ IsPack P.F 48 (tr.s.getD q 0) (fun y => sn (q * y) + P.tt) ∧
    IsPack P.F 48 (tr.s'.getD q 0) (fun y => P.tt - sn (q * y))
def TrigBd (P : Par) (ct sn : ℕ → ℤ) : Prop := ∀ j : ℕ, |ct j| ≤ P.tt ∧ |sn j| ≤ P.tt
def XHolds (P : Par) (xr : XRow) (ct sn : ℕ → ℤ) (x : ℕ) : Prop :=
  xr.a.length = 5 ∧ xr.b.length = 5 ∧ ∀ p < 5, ((xr.a.getD p 0 : ℕ) : ℤ) = P.tt + ct (p * x) ∧ ((xr.b.getD p 0 : ℕ) : ℤ) = P.tt + sn (p * x)
def ShapeFits (P : Par) (a : ℕ) (offs : List Off) (s : Shape) : Prop :=
  3 * a + s.b1 + s.b2 ≤ 3 * 2 ^ 20 ∧ s.B1 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.B2 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.B3 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.e2 < offs.length ∧ s.e3 < offs.length ∧ 0 < offs.length
def prods (P : Par) (T : Circ) (groups : List (List Wave)) (Es : List (List (List (List Pr)))) (a : ℕ) (s : Shape) : List (List (List Tr)) :=
  (fun c : List (List (List (List Tr))) => addC (nthL List.nil c 0) (addC (nthL List.nil c 1) (nthL List.nil c 2)))
    (mapL (cornerT P.con (twice P.con T) groups Es) (corners P.con a s))
def XTabHolds (P : Par) (groups : List (List Wave)) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  c.length = 5 ∧ ∀ p < 5, (c.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((c.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, IsPack (48 * P.F) P.c (cutX P.con (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩)).re (fun l => (X p i (P.c * z + l)).1 + P.bX) ∧
      IsPack (48 * P.F) P.c (cutX P.con (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩)).im (fun l => (X p i (P.c * z + l)).2 + P.bX)
def XBd (P : Par) (groups : List (List Wave)) (X : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  ∀ j < P.n, ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) ≤ 15 * 2 ^ P.sx
def XStage : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → groups.length = 5 → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
    (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) ∧
      XBd P groups (Xint P td ed (corners P.con a s))
def TestStage : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (xs : List XRow) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
    P.Good → groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn → t ≤ 2 * P.k0 →
    XTabHolds P groups c X → XBd P groups X → (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
    (fun Y : List Pr => allL (testX P.con t (Nat.add P.con.topA (Nat.mul t P.con.rA)) (Nat.add P.con.topA (Nat.mul (Nat.mul 6 t) P.con.rA))
        (Nat.mul P.con.tt (sumL (mapL Pr.re Y))) (Nat.mul P.con.tt (sumL (mapL Pr.im Y))) Y) xs) (zipL (groupY P.con tr) groups c) = true →
    ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      Six ((t : ℤ) - P.k0) (Vint groups ct sn X σ x y j) (Vint groups ct sn X σ x y ((j + 1) % P.n)) (Vint groups ct sn X σ x y ((j + 2) % P.n))
        (Vint groups ct sn X σ x y ((j + 3) % P.n))
structure PowOK (P : Par) (G : Glob) (M : ℕ) : Prop where
  sinT : ∃ f : ℕ → ℤ, IsPack P.F P.n G.sinT (fun j => f j + 2 ^ P.su) ∧ ∀ j < P.n, |(f j : ℝ) - 2 ^ P.su * Real.sin (2 * π * j / P.n)| ≤ 1
  cosT : ∃ f : ℕ → ℤ, IsPack P.F P.n G.cosT (fun j => f j + 2 ^ P.su) ∧ ∀ j < P.n, |(f j : ℝ) - 2 ^ P.su * Real.cos (2 * π * j / P.n)| ≤ 1
  cs_len : G.cs.length = M
  sn_len : G.sn.length = M
  cs : ∀ m < M, |((G.cs.getD m 0 : ℕ) : ℝ) - 2 ^ P.su / (2 * m).factorial| ≤ 1
  sn : ∀ m < M, |((G.sn.getD m 0 : ℕ) : ℝ) - 2 ^ P.su / (2 * m + 1).factorial| ≤ 1
  cl : ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / (2 * M).factorial| ≤ 1 ∧ IsPack P.F P.c G.cl (fun _ => v + 2 ^ (P.su + 1))
  sl : ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / (2 * M + 1).factorial| ≤ 1 ∧ IsPack P.F P.c G.sl (fun _ => v + 2 ^ (P.su + 1))
  one : IsPack P.F P.c G.one (fun _ => 2 ^ P.su + 2 ^ (P.su + 1))
  zero : IsPack P.F P.c G.zero (fun _ => 2 ^ (P.su + 1))
  M_lo : 4 ≤ M
  M_hi : M ≤ 12
  taylor : ((91 : ℝ) / 100) ^ (2 * M + 2) / (2 * M + 2).factorial ≤ 1 / 2 ^ P.su
def OffOK (P : Par) (R : ℝ) (o : Off) : Prop :=
  |(o.x1 : ℝ) - 2 ^ (P.su + 1) * (4 * π * R / √3 / 8) * Real.cos (ang o.f)| ≤ 1 ∧ |(o.x2 : ℝ) - 2 ^ (P.su + 1) * (4 * π * R / √3 / 8) * Real.sin (ang o.f)| ≤ 1
def phase (R θ : ℝ) (p : ℕ) (w : Wave) : ℝ := 4 * π * R / √3 * (p * Real.sin (θ + 2 * π / 3) + w.sg * w.q * Real.sin θ)
def EStage (EE : ℝ) : Prop :=
  ∀ (P : Par) (G : Glob) (M : ℕ) (R : ℝ) (o : Off), P.Good → PowOK P G M → 1 / 2 ≤ R → R ≤ 1 → OffOK P R o → o.f ≤ P.st → G.groups.length = 5 →
    (∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5) →
    ∃ ed : ℕ → ℕ → ℕ → ℤ × ℤ,
      ETabHolds P G.groups (eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) ed ∧
      EBd P G.groups ed ∧
      ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((ed p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang o.f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang o.f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su)
def gw (w : WaveCoef) (β : ℝ) : ℂ := w.W (e β) * w.E ((1 / 2 : ℝ) • e β)
def wavesOf (Ws : List (List WaveCoef)) : List (List Wave) := Ws.map fun g : List WaveCoef => g.map fun w : WaveCoef => ⟨w.q.natAbs, decide (0 ≤ w.q)⟩
def WavesOK (Ws : List (List WaveCoef)) : Prop :=
  Ws.length = 5 ∧ ∀ p < 5, (Ws.getD p []).length ≤ 9 ∧ ∀ w ∈ Ws.getD p [], w.p = (p : ℤ) ∧ w.q.natAbs ≤ 4
def waveAt (Ws : List (List WaveCoef)) (p i : ℕ) : WaveCoef := (Ws.getD p []).getD i ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
def CircOK (P : Par) (Ws : List (List WaveCoef)) (td : Dig) : Prop :=
  ∀ r < P.mm, ∀ p < 5, ∀ i < (Ws.getD p []).length, ∀ j < P.n,
    |((td r p i j).1 : ℝ) - 2 ^ P.sm * (gw (waveAt Ws p i) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)).re| ≤ 1 ∧
    |((td r p i j).2 : ℝ) - 2 ^ P.sm * (gw (waveAt Ws p i) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)).im| ≤ 1
def TrigOK (P : Par) (ct sn : ℕ → ℤ) (eT : ℝ) : Prop :=
  ∀ j : ℕ, |(ct j : ℝ) - P.tt * Real.cos (2 * π * j / 48)| ≤ eT ∧ |(sn j : ℝ) - P.tt * Real.sin (2 * π * j / 48)| ≤ eT
def fine (P : Par) (x : ℕ) : ℝ := π / 6 * ((x : ℝ) / 2 ^ (20 + P.ff))
def cornerG' (g : ℝ → ℂ) (θ Al Bl Ac Bc : ℝ) : ℂ :=
  g (θ + Al + π / 2 + Bl) + g (θ + Al + π / 2 - Bl) - g (θ + 3 * π / 2 - Ac + Bc) - g (θ + 3 * π / 2 - Ac - Bc)
def cornerX' (w : WaveCoef) (g : ℝ → ℂ) (ω R A₁ A₂ A₃ B₁ B₂ B₃ : ℝ) : ℂ :=
  (cornerG' g ω A₃ B₃ A₂ B₂ * w.E (R • e ω) + cornerG' g (ω + 2 * A₃) A₁ B₁ A₃ B₃ * w.E (R • e (ω + 2 * A₃)) +
    cornerG' g (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁ * w.E (R • e (ω + 2 * A₃ + 2 * A₁))) / 2
def CornerForm : Prop :=
  ∀ (ws : List WaveCoef) (O : R2d) (ω α A₁ A₂ A₃ : ℝ), AngleShape α A₁ A₂ A₃ → circR α * Real.sin A₁ < 1 → circR α * Real.sin A₂ < 1 → circR α * Real.sin A₃ < 1 →
    circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w : WaveCoef => (w.E O * cornerX' w (gw w) ω (circR α) A₁ A₂ A₃ (Real.arccos (circR α * Real.sin A₁))
      (Real.arccos (circR α * Real.sin A₂)) (Real.arccos (circR α * Real.sin A₃))).re).sum
def lag4 (N : ℕ) (g : ℝ → ℂ) (β : ℝ) : ℂ :=
  let u : ℝ := β * N / (2 * π)
  let i : ℝ := (⌊u⌋ : ℝ)
  let x : ℝ := u - i
  ((-(x * (1 - x) * (2 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i - 1) / N) + (((1 + x) * (1 - x) * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * i / N) +
    (((1 + x) * x * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * (i + 1) / N) + ((-((1 + x) * x * (1 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i + 2) / N)
def Vreal (P : Par) (Ws : List (List WaveCoef)) (a : ℕ) (s : Shape) (σ : ℤ) (x y j : ℕ) : ℝ :=
  ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length,
    ((waveAt Ws p i).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws p i) (lag4 P.nn (gw (waveAt Ws p i))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re
def ErrBound (P : Par) (EE eT gs : ℝ) (K : ℕ) : ℝ :=
  100 * K / 2 ^ P.sm + 100 * gs / 2 ^ P.sw + 12 * gs * (1 / 2 ^ P.se + EE / 2 ^ P.su) + 3 / 4 * K / 2 ^ P.sx + 24 * gs * eT / P.tt
def RoundStage : Prop :=
  ∀ (P : Par) (Ws : List (List WaveCoef)) (td ed : Dig) (ct sn : ℕ → ℤ) (EE eT gs : ℝ) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → WavesOK Ws → CircOK P Ws td → CircBd P (wavesOf Ws) td → TrigOK P ct sn eT → 0 ≤ EE → EE ≤ 2 ^ P.su / 1000 → 0 ≤ eT → eT ≤ 1 → 0 ≤ gs → gs ≤ 1 →
    (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → ShapeFits P a offs s → offsOK P.con a offs s = true →
    (∀ e < offs.length, ∀ p < 5, ∀ i < waveNum (wavesOf Ws) p, ∀ j < P.n,
        |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
          1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
          1 + 2 ^ P.se * (EE / 2 ^ P.su)) →
    ∀ (σ : ℤ) (x y j : ℕ), (σ = 1 ∨ σ = -1) → j < P.n →
      |(Vint (wavesOf Ws) ct sn (Xint P td ed (corners P.con a s)) σ x y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - Vreal P Ws a s σ x y j| ≤ ErrBound P EE eT gs Ws.flatten.length
structure ChBounds (ws : List WaveCoef) (C : StepConst) (D1 : ℝ) : Prop where
  k40 : ∀ t : ℝ, derivSum ws 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum ws 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum ws 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum ws 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum ws 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.c01
  first : ∀ t : ℝ, derivSum ws 1 0 t + derivSum ws 0 1 t ≤ D1
def InterpStage : Prop :=
  ∀ (P : Par) (Ws : List (List WaveCoef)) (C : StepConst) (D1 : ℝ) (a : ℕ) (offs : List Off) (s : Shape) (δ : ℝ), P.Good → WavesOK Ws → ChBounds Ws.flatten C D1 → 0 ≤ δ →
    ShapeFits P a offs s →
    AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) →
    |fine P s.B1 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1))| ≤ δ →
    |fine P s.B2 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2))| ≤ δ →
    |fine P s.B3 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)))| ≤ δ →
    ∀ (σ : ℤ) (x y j : ℕ), (σ = 1 ∨ σ = -1) →
      |Vreal P Ws a s σ x y j - circSum (tablePhi Ws.flatten) ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) (2 * π * j / P.n) (π / 6 + ang a) (π / 6 + ang a + ang s.b1)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))| ≤ 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * D1 * δ
def normI (r : IntWave) : IntWave := if r.p < 0 ∨ (r.p = 0 ∧ r.q < 0) then r.cn else r
def groupsI (T : List IntWave) : List (List IntWave) := (List.range 5).map fun p : ℕ => (T.map normI).filter fun r : IntWave => decide (r.p = (p : ℤ))
def groupsW (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => changed r.toCoef
def GroupPhi (T : List IntWave) : Prop := tablePhi (groupsW T).flatten = tablePhi ((T.map IntWave.toCoef).map changed)
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.Paths
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Sound
noncomputable section
structure Path2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Set ℝ) (f f1 f2 : ℝ → F) : Prop where
  d1 : ∀ s ∈ I, HasDerivAt f (f1 s) s
  d2 : ∀ s ∈ I, HasDerivAt f1 (f2 s) s
namespace Path2
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
theorem const (c : F) : Path2 I (fun _ : ℝ => c) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
  ⟨fun s _ => hasDerivAt_const s c, fun s _ => hasDerivAt_const s 0⟩
theorem add {f f1 f2 g g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (hg : Path2 I g g1 g2) :
    Path2 I (fun s : ℝ => f s + g s) (fun s : ℝ => f1 s + g1 s) (fun s : ℝ => f2 s + g2 s) :=
  ⟨fun s hs => (hf.d1 s hs).add (hg.d1 s hs), fun s hs => (hf.d2 s hs).add (hg.d2 s hs)⟩
theorem sub {f f1 f2 g g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (hg : Path2 I g g1 g2) :
    Path2 I (fun s : ℝ => f s - g s) (fun s : ℝ => f1 s - g1 s) (fun s : ℝ => f2 s - g2 s) :=
  ⟨fun s hs => (hf.d1 s hs).sub (hg.d1 s hs), fun s hs => (hf.d2 s hs).sub (hg.d2 s hs)⟩
theorem neg {f f1 f2 : ℝ → F} (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => -f s) (fun s : ℝ => -f1 s) (fun s : ℝ => -f2 s) :=
  ⟨fun s hs => (hf.d1 s hs).neg, fun s hs => (hf.d2 s hs).neg⟩
theorem const_smul {f f1 f2 : ℝ → F} (c : ℝ) (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => c • f s) (fun s : ℝ => c • f1 s) (fun s : ℝ => c • f2 s) :=
  ⟨fun s hs => (hf.d1 s hs).const_smul c, fun s hs => (hf.d2 s hs).const_smul c⟩
theorem smul {a a1 a2 : ℝ → ℝ} {f f1 f2 : ℝ → F} (ha : Path2 I a a1 a2) (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => a s • f s) (fun s : ℝ => a s • f1 s + a1 s • f s)
      (fun s : ℝ => a s • f2 s + (2 * a1 s) • f1 s + a2 s • f s) := by
  refine ⟨fun s hs => (ha.d1 s hs).smul (hf.d1 s hs), fun s hs => ?_⟩
  have h := ((ha.d1 s hs).smul (hf.d2 s hs)).add ((ha.d2 s hs).smul (hf.d1 s hs))
  refine h.congr_deriv ?_
  rw [two_mul, add_smul]
  abel
theorem mul {a a1 a2 b b1 b2 : ℝ → ℝ} (ha : Path2 I a a1 a2) (hb : Path2 I b b1 b2) :
    Path2 I (fun s : ℝ => a s * b s) (fun s : ℝ => a1 s * b s + a s * b1 s) (fun s : ℝ => a2 s * b s + 2 * a1 s * b1 s + a s * b2 s) := by
  refine ⟨fun s hs => (ha.d1 s hs).mul (hb.d1 s hs), fun s hs => ?_⟩
  refine (((ha.d2 s hs).mul (hb.d1 s hs)).add ((ha.d1 s hs).mul (hb.d2 s hs))).congr_deriv ?_
  ring
theorem lin (c₀ c₁ : ℝ) : Path2 I (fun s : ℝ => c₀ + c₁ * s) (fun _ : ℝ => c₁) (fun _ : ℝ => 0) :=
  ⟨fun s _ => by simpa using ((hasDerivAt_id s).const_mul c₁).const_add c₀, fun s _ => hasDerivAt_const s c₁⟩
theorem mono {I' : Set ℝ} {f f1 f2 : ℝ → F} (hf : Path2 I f f1 f2) (h : I' ⊆ I) : Path2 I' f f1 f2 :=
  ⟨fun s hs => hf.d1 s (h hs), fun s hs => hf.d2 s (h hs)⟩
theorem congr {f f1 f2 g : ℝ → F} (hf : Path2 I f f1 f2) (hI : IsOpen I) (h : ∀ s ∈ I, g s = f s) : Path2 I g f1 f2 :=
  ⟨fun s hs => (hf.d1 s hs).congr_of_eventuallyEq (by filter_upwards [hI.mem_nhds hs] with x hx using h x hx), hf.d2⟩
theorem congr' {f f1 f2 g : ℝ → F} (hf : Path2 I f f1 f2) (h : ∀ s : ℝ, g s = f s) : Path2 I g f1 f2 := by
  rw [show g = f from funext h]
  exact hf
theorem congr_deriv {f f1 f2 g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (h1 : ∀ s : ℝ, g1 s = f1 s) (h2 : ∀ s : ℝ, g2 s = f2 s) :
    Path2 I f g1 g2 := by
  have e1 : g1 = f1 := funext h1
  have e2 : g2 = f2 := funext h2
  rw [e1, e2]
  exact hf
theorem comp {φ φ1 φ2 : ℝ → F} {t t1 t2 : ℝ → ℝ} (hφ : ∀ x : ℝ, HasDerivAt φ (φ1 x) x) (hφ1 : ∀ x : ℝ, HasDerivAt φ1 (φ2 x) x)
    (ht : Path2 I t t1 t2) :
    Path2 I (fun s : ℝ => φ (t s)) (fun s : ℝ => t1 s • φ1 (t s)) (fun s : ℝ => (t1 s ^ 2) • φ2 (t s) + t2 s • φ1 (t s)) := by
  refine ⟨fun s hs => (hφ (t s)).scomp s (ht.d1 s hs), fun s hs => ?_⟩
  have h := (ht.d2 s hs).smul ((hφ1 (t s)).scomp s (ht.d1 s hs))
  refine h.congr_deriv ?_
  rw [smul_smul, sq]
  rfl
theorem sin {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => Real.sin (t s)) (fun s : ℝ => t1 s * Real.cos (t s))
    (fun s : ℝ => t2 s * Real.cos (t s) - t1 s ^ 2 * Real.sin (t s)) := by
  refine (comp (φ := Real.sin) (φ1 := Real.cos) (φ2 := fun x : ℝ => -Real.sin x) Real.hasDerivAt_sin Real.hasDerivAt_cos ht).congr_deriv
    (fun s => rfl) fun s => ?_
  simp only [smul_eq_mul]
  ring
theorem cos {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => Real.cos (t s)) (fun s : ℝ => -(t1 s * Real.sin (t s)))
    (fun s : ℝ => -(t2 s * Real.sin (t s)) - t1 s ^ 2 * Real.cos (t s)) := by
  refine (comp (φ := Real.cos) (φ1 := fun x : ℝ => -Real.sin x) (φ2 := fun x : ℝ => -Real.cos x) Real.hasDerivAt_cos
    (fun x => (Real.hasDerivAt_sin x).neg) ht).congr_deriv (fun s => ?_) fun s => ?_
  · simp only [smul_eq_mul]
    ring
  · simp only [smul_eq_mul]
    ring
end Path2
end
end E99Hoop.Sound
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
theorem E99Hoop.Sound.hasDerivAt_e (t : ℝ) : HasDerivAt e (J (e t)) t := by
  have h1 : ∀ x : ℝ, E99Hoop.e x = Real.cos x • E99Hoop.e 0 + Real.sin x • J (E99Hoop.e 0) := fun x => by
    apply ext2 <;> simp
  have h2 : J (E99Hoop.e t) = (-Real.sin t) • E99Hoop.e 0 + Real.cos t • J (E99Hoop.e 0) := by apply ext2 <;> simp
  rw [h2]
  exact (((Real.hasDerivAt_cos t).smul_const (E99Hoop.e 0)).add ((Real.hasDerivAt_sin t).smul_const (J (E99Hoop.e 0)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h1)
end
namespace E99Hoop.Sound
noncomputable section
namespace Path2
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
end Path2
end
end E99Hoop.Sound
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
theorem E99Hoop.Sound.hasDerivAt_J_e (t : ℝ) : HasDerivAt (fun x : ℝ => J (e x)) (-e t) t := by
  have h1 : ∀ x : ℝ, J (E99Hoop.e x) = (-Real.sin x) • E99Hoop.e 0 + Real.cos x • J (E99Hoop.e 0) := fun x => by
    apply ext2 <;> simp
  have h2 : -E99Hoop.e t = (-Real.cos t) • E99Hoop.e 0 + (-Real.sin t) • J (E99Hoop.e 0) := by apply ext2 <;> simp
  rw [h2]
  exact (((Real.hasDerivAt_sin t).neg.smul_const (E99Hoop.e 0)).add
    ((Real.hasDerivAt_cos t).smul_const (J (E99Hoop.e 0)))).congr_of_eventuallyEq (Filter.Eventually.of_forall h1)
end
namespace E99Hoop.Sound
noncomputable section
namespace Path2
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}
theorem e {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => E99Hoop.e (t s)) (fun s : ℝ => t1 s • J (E99Hoop.e (t s)))
    (fun s : ℝ => t2 s • J (E99Hoop.e (t s)) - (t1 s ^ 2) • E99Hoop.e (t s)) := by
  refine (comp (φ := E99Hoop.e) (φ1 := fun x : ℝ => J (E99Hoop.e x)) (φ2 := fun x : ℝ => -E99Hoop.e x) hasDerivAt_e hasDerivAt_J_e
    ht).congr_deriv (fun s => rfl) fun s => ?_
  rw [smul_neg]
  abel
theorem le_interp {S S1 S2 : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hc : ContinuousOn S (Set.Icc a b)) (h : Path2 (Set.Ioo a b) S S1 S2)
    (hM : ∀ s ∈ Set.Ioo a b, -M ≤ S2 s) (x : ℝ) (h0 : a ≤ x) (h1 : x ≤ b) :
    S x ≤ ((b - x) * S a + (x - a) * S b) / (b - a) + M * ((x - a) * (b - x)) / 2 := by
  have hconv : ConvexOn ℝ (Set.Icc a b) fun s : ℝ => S s + M / 2 * s ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (hc.add (by fun_prop)) (f' := fun s : ℝ => S1 s + M * s)
      (f'' := fun s : ℝ => S2 s + M) ?_ ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs ⊢
      refine ((h.d1 s hs).add (((hasDerivAt_id s).pow 2).const_mul (M / 2))).hasDerivWithinAt.congr_deriv ?_
      simp
      ring
    · intro s hs
      rw [interior_Icc] at hs ⊢
      refine ((h.d2 s hs).add ((hasDerivAt_id s).const_mul M)).hasDerivWithinAt.congr_deriv ?_
      simp
    · intro s hs
      rw [interior_Icc] at hs
      linarith [hM s hs]
  have hba : 0 < b - a := by linarith
  have h2 := hconv.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le)
    (div_nonneg (by linarith : 0 ≤ b - x) hba.le) (div_nonneg (by linarith : 0 ≤ x - a) hba.le) (by field_simp; ring)
  have h3 : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [h3] at h2
  simp only [smul_eq_mul] at h2
  have h4 : (b - x) / (b - a) * (S a + M / 2 * a ^ 2) + (x - a) / (b - a) * (S b + M / 2 * b ^ 2) - M / 2 * x ^ 2 =
      ((b - x) * S a + (x - a) * S b) / (b - a) + M * ((x - a) * (b - x)) / 2 := by
    field_simp
    ring
  linarith
end Path2
end
end E99Hoop.Sound
end
