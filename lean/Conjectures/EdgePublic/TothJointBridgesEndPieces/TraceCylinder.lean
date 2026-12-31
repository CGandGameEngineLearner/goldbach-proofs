import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.ExposureKernel
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DelayedTail
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWKernelBridge
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling
import Conjectures.EdgePublic.TothJointBridgesEndPieces.WalkMGF

/-!
# End-Piece Decomposition, Exact Cylinder Bijection, and Shift Approximation

Implements the §16.4 band decomposition into:
- Band `L` (first `r_h` rounds forward under real `ωL`),
- Band `R` (last `r_h` rounds backward under real `ωR`), and
- Unfolded middle RW tracks `midWalk` of length `j a * S - 2 * S_h` using independent Bernoulli
  bits `B a`.

Proves:
1. `edgeProb_GoodReal_eq_refMass_GoodSys`: exact switch-overwrite bijection `Φ ↔ Ψ` on
   `EdgeCfg × EdgeCfg × EdgeCfg × MidBits`, giving an EXACT equality between the good real event
   probability and the good reference mass (zero quotients, zero subtype configs!).
2. `refMass_matchEnd_approx_kernel`: end-piece shift comparison bounding
   `|∑_{j ∈ lapTuples} refMatchMass j - ∑_{j ∈ lapTuples} ∏ a, TothGreen.kernel (j a * β) (φ a - a)|`
   by `C_sh * β^(-|A|*s) * √(h / β)` plus an explicit `(L, N, R_disp)` error vanishing as `R_disp → ∞`,
   `L → ∞`, `N → ∞`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Band `L` and Band `R` End-Piece Walks and Touched Switches -/

/-- Starting layer `0` of Band `L`. -/
def sLStart {d N : ℕ} (hd : 0 < d) (hN : 0 < N) : Fin (numLayers d N) :=
  ⟨0, numLayers_pos hd hN⟩

/-- Starting layer `2*d*(N - r_h)` of Band `R`. -/
def sRStart {d N : ℕ} (hd : 0 < d) (_hN : 0 < N) (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) :
    Fin (numLayers d N) :=
  ⟨2 * d * (N - r_h), by
    unfold numLayers
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩

/-- Forward layer sequence of Band `L` (`r_h` rounds starting from layer `0`). -/
def fwdEndSeq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_h : ℕ) :
    Fin (2 * d * r_h) → Fin (numLayers d N) :=
  fwdRoundSeq (sLStart hd hN) r_h

/-- Backward layer sequence of Band `R` (`r_h` rounds ending at layer `S - 1`, traversed downward). -/
def bwdEndSeq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) :
    Fin (2 * d * r_h) → Fin (numLayers d N) :=
  bwdRoundSeq (sRStart hd hN r_h hr1 hrN) r_h

/-- Band `L` endpoint `uEnd ωL x` after `r_h` forward rounds from seam `0`. -/
def uEnd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (ωL : EdgeCfg d L N hd) (x : Tor d L) : Tor d L :=
  seqWalk hL hd ωL (fwdEndSeq hd hN r_h) x (2 * d * r_h) le_rfl

/-- Band `R` endpoint `vEnd ωR y` after `r_h` backward rounds from seam `0`. -/
def vEnd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (ωR : EdgeCfg d L N hd) (y : Tor d L) : Tor d L :=
  seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) y (2 * d * r_h) le_rfl

/-- Set of edge switches touched by a particle starting at `x` along layer sequence `seq`. -/
def seqTouchedSw {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L) :
    Finset (EdgeSw d L N hd) :=
  Finset.univ.image (fun t : Fin K =>
    edgeSwOf hL hd (seq t) (seqWalk hL hd ωe seq x t.val (le_of_lt t.isLt)))

/-- Union of Band `L` switches touched by particles starting from `A₀` under `ωL`. -/
def Q_L_all {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (ωL : EdgeCfg d L N hd) : Finset (EdgeSw d L N hd) :=
  A₀.biUnion (fun a => seqTouchedSw hL hd ωL (fwdEndSeq hd hN r_h) a)

/-- Union of Band `R` switches touched backward from `φ₀ '' A₀` under `ωR`. -/
def Q_R_all {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (ωR : EdgeCfg d L N hd) :
    Finset (EdgeSw d L N hd) :=
  A₀.biUnion (fun a => seqTouchedSw hL hd ωR (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a))

lemma fwdEndSeq_val {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {r_h : ℕ} (hrN : r_h ≤ N)
    (t : Fin (2 * d * r_h)) :
    (fwdEndSeq hd hN r_h t).val = t.val := by
  dsimp only [fwdEndSeq, fwdRoundSeq, cycLayer, sLStart]
  rw [Nat.zero_add, Nat.mod_eq_of_lt]
  have hle : 2 * d * r_h ≤ numLayers d N := Nat.mul_le_mul_left (2 * d) hrN
  exact lt_of_lt_of_le t.isLt hle

lemma bwdEndSeq_val {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (t : Fin (2 * d * r_h)) :
    (bwdEndSeq hd hN r_h hr1 hrN t).val = 2 * d * N - 1 - t.val := by
  dsimp only [bwdEndSeq, bwdRoundSeq, cycLayer, sRStart]
  have hsum : 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * N := by
    have : (N - r_h) + r_h = N := Nat.sub_add_cancel hrN
    calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
      _ = 2 * d * N := by rw [this]
  have hlt : 2 * d * (N - r_h) + (2 * d * r_h - 1 - t.val) < numLayers d N := by
    unfold numLayers; have := t.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]
  have := t.isLt; omega

lemma uEnd_eq_segPermE {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h ≤ N) (ωL : EdgeCfg d L N hd) (x : Tor d L) :
    uEnd hL hd hN r_h ωL x =
      segPermE hL hd ωL 0 (2 * d * r_h) (by unfold numLayers; nlinarith) x := by
  unfold uEnd
  have hseq : fwdEndSeq hd hN r_h = fun j : Fin (2 * d * r_h) =>
      ⟨0 + j.val, by unfold numLayers; have := j.isLt; nlinarith⟩ := by
    funext j; apply Fin.ext; rw [fwdEndSeq_val hd hN hrN j]; dsimp only; omega
  rw [hseq]
  exact seqWalk_fwd_eq_segPermE hL hd ωL 0 (2 * d * r_h) (by unfold numLayers; nlinarith) x (2 * d * r_h) le_rfl

lemma vEnd_eq_segPermE_inv {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N) (ωR : EdgeCfg d L N hd) (y : Tor d L) :
    vEnd hL hd hN r_h hr1 hrN ωR y =
      (segPermE hL hd ωR (2 * d * (N - r_h)) (2 * d * r_h) (by
        unfold numLayers
        have : (N - r_h) + r_h = N := Nat.sub_add_cancel hrN
        nlinarith))⁻¹ y := by
  unfold vEnd
  have hsum : 2 * d * (N - r_h) + 2 * d * r_h = numLayers d N := by
    unfold numLayers
    have : (N - r_h) + r_h = N := Nat.sub_add_cancel hrN
    calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
      _ = 2 * d * N := by rw [this]
  have hseq : bwdEndSeq hd hN r_h hr1 hrN = fun j : Fin (2 * d * r_h) =>
      ⟨2 * d * (N - r_h) + 2 * d * r_h - 1 - j.val, by have := j.isLt; omega⟩ := by
    funext j; apply Fin.ext; rw [bwdEndSeq_val hd hN hr1 hrN j]; dsimp only
    unfold numLayers at hsum; omega
  rw [hseq]
  exact seqWalk_bwd_eq_segPermE_inv hL hd ωR (2 * d * (N - r_h)) (2 * d * r_h) (by omega) y

lemma seqTouchedSw_agree {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    {ω₁ ω₂ : EdgeCfg d L N hd}
    (hag : ∀ e ∈ seqTouchedSw hL hd ω₁ seq x, ω₁ e = ω₂ e) :
    (∀ (k : ℕ) (hk : k ≤ K), seqWalk hL hd ω₁ seq x k hk = seqWalk hL hd ω₂ seq x k hk) ∧
    seqTouchedSw hL hd ω₁ seq x = seqTouchedSw hL hd ω₂ seq x := by
  have hwalk : ∀ (k : ℕ) (hk : k ≤ K), seqWalk hL hd ω₁ seq x k hk = seqWalk hL hd ω₂ seq x k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hw := ih (by omega)
      have hmem : edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ω₁ seq x k (by omega)) ∈
          seqTouchedSw hL hd ω₁ seq x :=
        Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
      have hbit := hag _ hmem
      rw [seqWalk, seqWalk, layerPermE_apply, layerPermE_apply, ← hw, hbit]
  refine ⟨hwalk, ?_⟩
  unfold seqTouchedSw
  apply Finset.image_congr; intro t _; dsimp only
  rw [hwalk t.val (le_of_lt t.isLt)]

lemma Q_L_all_agree {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) {ω₁ ω₂ : EdgeCfg d L N hd}
    (hag : ∀ e ∈ Q_L_all hL hd hN r_h A₀ ω₁, ω₁ e = ω₂ e) :
    Q_L_all hL hd hN r_h A₀ ω₁ = Q_L_all hL hd hN r_h A₀ ω₂ ∧
    ∀ a ∈ A₀, uEnd hL hd hN r_h ω₁ a = uEnd hL hd hN r_h ω₂ a := by
  have hper : ∀ a ∈ A₀,
      uEnd hL hd hN r_h ω₁ a = uEnd hL hd hN r_h ω₂ a ∧
      seqTouchedSw hL hd ω₁ (fwdEndSeq hd hN r_h) a = seqTouchedSw hL hd ω₂ (fwdEndSeq hd hN r_h) a := by
    intro a ha
    have hsub := seqTouchedSw_agree hL hd (fwdEndSeq hd hN r_h) a
      (fun e he => hag e (Finset.mem_biUnion.mpr ⟨a, ha, he⟩))
    exact ⟨hsub.1 (2 * d * r_h) le_rfl, hsub.2⟩
  refine ⟨?_, fun a ha => (hper a ha).1⟩
  unfold Q_L_all
  exact Finset.biUnion_congr rfl (fun a ha => (hper a ha).2)

lemma Q_R_all_agree {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) {ω₁ ω₂ : EdgeCfg d L N hd}
    (hag : ∀ e ∈ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ω₁, ω₁ e = ω₂ e) :
    Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ω₁ = Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ω₂ ∧
    ∀ a ∈ A₀, vEnd hL hd hN r_h hr1 hrN ω₁ (φ₀ a) = vEnd hL hd hN r_h hr1 hrN ω₂ (φ₀ a) := by
  have hper : ∀ a ∈ A₀,
      vEnd hL hd hN r_h hr1 hrN ω₁ (φ₀ a) = vEnd hL hd hN r_h hr1 hrN ω₂ (φ₀ a) ∧
      seqTouchedSw hL hd ω₁ (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a) =
        seqTouchedSw hL hd ω₂ (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a) := by
    intro a ha
    have hsub := seqTouchedSw_agree hL hd (bwdEndSeq hd hN r_h hr1 hrN) (φ₀ a)
      (fun e he => hag e (Finset.mem_biUnion.mpr ⟨a, ha, he⟩))
    exact ⟨hsub.1 (2 * d * r_h) le_rfl, hsub.2⟩
  refine ⟨?_, fun a ha => (hper a ha).1⟩
  unfold Q_R_all
  exact Finset.biUnion_congr rfl (fun a ha => (hper a ha).2)

lemma edgeSwOf_layer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (s : Fin (numLayers d N)) (u : Tor d L) :
    (edgeSwOf hL hd s u).1.1 = s := by
  unfold edgeSwOf; split_ifs <;> rfl

lemma Q_L_layer_lt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h ≤ N) (A₀ : Finset (Tor d L)) (ωL : EdgeCfg d L N hd)
    {e : EdgeSw d L N hd} (he : e ∈ Q_L_all hL hd hN r_h A₀ ωL) :
    e.1.1.val < 2 * d * r_h := by
  obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hea
  rw [edgeSwOf_layer, fwdEndSeq_val hd hN hrN t]
  exact t.isLt

lemma Q_R_layer_ge {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (ωR : EdgeCfg d L N hd)
    {e : EdgeSw d L N hd} (he : e ∈ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) :
    2 * d * (N - r_h) ≤ e.1.1.val := by
  obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hea
  rw [edgeSwOf_layer, bwdEndSeq_val hd hN hr1 hrN t]
  have hsum : 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * N := by
    have : (N - r_h) + r_h = N := Nat.sub_add_cancel hrN
    calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
      _ = 2 * d * N := by rw [this]
  have := t.isLt; omega

lemma disjoint_Q_L_Q_R {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (ωL ωR : EdgeCfg d L N hd) :
    Disjoint (Q_L_all hL hd hN r_h A₀ ωL) (Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR) := by
  rw [Finset.disjoint_left]; intro e heL heR
  have h1 := Q_L_layer_lt hL hd hN (by omega) A₀ ωL heL
  have h2 := Q_R_layer_ge hL hd hN hr1 (by omega) A₀ φ₀ ωR heR
  have hle : 2 * d * r_h ≤ 2 * d * (N - r_h) := Nat.mul_le_mul_left (2 * d) (by omega)
  omega

/-! ## Section 2: Unfolded Middle Walks and Markov Matrix Factorization -/

/-- Number of middle layers for a `k`-lap path excluding Band `L` and Band `R`. -/
def midLen (d N r_h k : ℕ) : ℕ :=
  k * numLayers d N - 2 * (2 * d * r_h)

lemma midLen_eq_rounds {d N r_h k : ℕ} (hk : 1 ≤ k) (h2rh : 2 * r_h ≤ N) :
    midLen d N r_h k = 2 * d * (k * N - 2 * r_h) := by
  unfold midLen numLayers
  have h1 : 2 * r_h ≤ k * N := by nlinarith
  have h2 : 2 * d * (k * N - 2 * r_h) + 2 * (2 * d * r_h) = k * (2 * d * N) := by
    have hsub : (k * N - 2 * r_h) + 2 * r_h = k * N := Nat.sub_add_cancel h1
    calc 2 * d * (k * N - 2 * r_h) + 2 * (2 * d * r_h)
        = 2 * d * ((k * N - 2 * r_h) + 2 * r_h) := by ring
      _ = 2 * d * (k * N) := by rw [hsub]
      _ = k * (2 * d * N) := by ring
  omega

/-- Torus layer index at step `t` of the unfolded middle walk (starting at `2 * d * r_h`). -/
def midLayer {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (r_h t : ℕ) : Fin (numLayers d N) :=
  ⟨(2 * d * r_h + t) % numLayers d N, Nat.mod_lt _ (numLayers_pos hd hN)⟩

lemma midLayer_eq_cycLayer {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {r_h : ℕ} (hrN : r_h < N) (t : ℕ) :
    midLayer hd hN r_h t = cycLayer (midLayer hd hN r_h 0) t := by
  apply Fin.ext; simp only [midLayer, cycLayer, Nat.add_zero]
  have hlt : 2 * d * r_h < numLayers d N := by
    unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrN (by positivity)
  rw [Nat.mod_eq_of_lt hlt]

/-- Independent Bernoulli bit sequences for all middle tracks `a ∈ A₀` given lap tuple `j`. -/
abbrev MidBits (d L N r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ) :=
  (a : ↥A₀) → Fin (midLen d N r_h (j a)) → Bool

/-- Unfolded single-track middle walk driven by explicit bit sequence `b : Fin K → Bool`. -/
def midWalk {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (u : Tor d L) (b : Fin K → Bool) : (t : ℕ) → t ≤ K → Tor d L
  | 0, _ => u
  | t + 1, ht =>
    let v := midWalk hL hd hN r_h u b t (by omega)
    if b ⟨t, by omega⟩ then mate (layerM hd (midLayer hd hN r_h t)) v else v

/-- Edge switch visited at step `t` of the unfolded middle walk. -/
def midSw {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (u : Tor d L) (b : Fin K → Bool) (t : Fin K) : EdgeSw d L N hd :=
  edgeSwOf hL hd (midLayer hd hN r_h t.val) (midWalk hL hd hN r_h u b t.val (le_of_lt t.isLt))

/-- Bernoulli bit weight for a single switch bit. -/
def bitW (β : ℝ) (N : ℕ) (b : Bool) : ℝ :=
  if b then pEdge β N else 1 - pEdge β N

/-- Product weight of a single unfolded bit sequence `b : Fin K → Bool`. -/
def singleMidMass (β : ℝ) (N : ℕ) {K : ℕ} (b : Fin K → Bool) : ℝ :=
  ∏ t : Fin K, bitW β N (b t)

/-- Product weight of the joint middle bit family `B : MidBits`. -/
def midBitMass (β : ℝ) {d L N : ℕ} (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (B : MidBits d L N r_h A₀ j) : ℝ :=
  ∏ a : ↥A₀, singleMidMass β N (B a)

lemma bitW_nonneg {β : ℝ} {N : ℕ} (hβ : 0 < β) (hN : 0 < N) (b : Bool) : 0 ≤ bitW β N b := by
  unfold bitW; cases b
  · simp [sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le]
  · simp [(pEdge_pos hβ hN).le]

lemma singleMidMass_nonneg {β : ℝ} {N K : ℕ} (hβ : 0 < β) (hN : 0 < N) (b : Fin K → Bool) :
    0 ≤ singleMidMass β N b :=
  Finset.prod_nonneg (fun _ _ => bitW_nonneg hβ hN _)

lemma midBitMass_nonneg {β : ℝ} {d L N : ℕ} (hβ : 0 < β) (hN : 0 < N)
    (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ) (B : MidBits d L N r_h A₀ j) :
    0 ≤ midBitMass β r_h A₀ j B :=
  Finset.prod_nonneg (fun _ _ => singleMidMass_nonneg hβ hN _)

lemma sum_singleMidMass_eq_one (β : ℝ) (N K : ℕ) :
    ∑ b : Fin K → Bool, singleMidMass β N b = 1 := by
  unfold singleMidMass
  rw [← Fintype.prod_sum (fun (_ : Fin K) (x : Bool) => bitW β N x)]
  apply Finset.prod_eq_one; intro _ _; rw [Fintype.sum_bool]
  unfold bitW; simp only [ite_true, Bool.false_eq_true, ite_false]; ring

lemma sum_midBitMass_eq_one (β : ℝ) {d L N : ℕ} (r_h : ℕ) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ) :
    ∑ B : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B = 1 := by
  unfold midBitMass
  rw [← Fintype.prod_sum (fun (a : ↥A₀) (b : Fin (midLen d N r_h (j a)) → Bool) => singleMidMass β N b)]
  apply Finset.prod_eq_one; intro _ _; exact sum_singleMidMass_eq_one β N _

/-- Exact Markov matrix identity: summing `singleMidMass` over all `K`-step bit sequences ending at `v`
gives `rwSegMat hd β (midLayer 0) K v u`. -/
lemma sum_singleMidMass_eq_rwSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) {r_h : ℕ} (hrN : r_h < N) (u v : Tor d L) (K : ℕ) :
    ∑ b : Fin K → Bool, (if midWalk hL hd hN r_h u b K le_rfl = v then singleMidMass β N b else 0) =
      rwSegMat (L := L) hd β (midLayer hd hN r_h 0) K v u := by
  induction K generalizing v with
  | zero =>
    have huniq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext (fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single Fin.elim0 (fun b _ hb => absurd (huniq b) hb) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [midWalk, singleMidMass, Finset.univ_eq_empty, Finset.prod_empty, rwSegMat, Matrix.one_apply]
    by_cases h : u = v <;> simp [h, eq_comm]
  | succ K ih =>
    let eFin : (Fin (K + 1) → Bool) ≃ (Fin K → Bool) × Bool :=
      { toFun := fun b => (fun t => b t.castSucc, b (Fin.last K))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun b => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by
          ext i
          · simp
          · simp }
    rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type]
    have hwalk_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool) (t : ℕ) (ht : t ≤ K),
        midWalk hL hd hN r_h u (Fin.snoc b₀ lastB) t (by omega) =
          midWalk hL hd hN r_h u b₀ t ht := by
      intro b₀ lastB t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        simp only [midWalk, iht (by omega)]
        have hbit : Fin.snoc (α := fun _ => Bool) b₀ lastB ⟨t, by omega⟩ = b₀ ⟨t, by omega⟩ := by
          have htK : t < K := by omega
          have : (⟨t, by omega⟩ : Fin (K + 1)) = (⟨t, htK⟩ : Fin K).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        rw [hbit]
    have hmass_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool),
        singleMidMass β N (Fin.snoc b₀ lastB) = singleMidMass β N b₀ * bitW β N lastB := by
      intro b₀ lastB; unfold singleMidMass
      rw [Fin.prod_univ_castSucc]; simp
    have hstep_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool),
        midWalk hL hd hN r_h u (Fin.snoc b₀ lastB) (K + 1) le_rfl =
          if lastB then mate (layerM hd (midLayer hd hN r_h K)) (midWalk hL hd hN r_h u b₀ K le_rfl)
          else midWalk hL hd hN r_h u b₀ K le_rfl := by
      intro b₀ lastB
      simp only [midWalk, hwalk_snoc b₀ lastB K le_rfl]
      have hlast : (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K := rfl
      rw [hlast, Fin.snoc_last]
    have hinner : ∀ b₀ : Fin K → Bool,
        ∑ lastB : Bool,
          (if midWalk hL hd hN r_h u (eFin.symm (b₀, lastB)) (K + 1) le_rfl = v then
            singleMidMass β N (eFin.symm (b₀, lastB)) else 0) =
          singleMidMass β N b₀ *
            rwLayerMat (L := L) hd β (midLayer hd hN r_h K) v (midWalk hL hd hN r_h u b₀ K le_rfl) := by
      intro b₀
      change ∑ lastB : Bool,
          (if midWalk hL hd hN r_h u (Fin.snoc b₀ lastB) (K + 1) le_rfl = v then
            singleMidMass β N (Fin.snoc b₀ lastB) else 0) = _
      simp_rw [hstep_snoc b₀, hmass_snoc b₀]
      rw [Fintype.sum_bool]
      set w := midWalk hL hd hN r_h u b₀ K le_rfl
      set sK := midLayer hd hN r_h K
      change (if (if true then mate (layerM hd sK) w else w) = v then singleMidMass β N b₀ * pEdge β N else 0) +
          (if (if false then mate (layerM hd sK) w else w) = v then singleMidMass β N b₀ * (1 - pEdge β N) else 0) =
        singleMidMass β N b₀ * (if v = w then 1 - pEdge β N else if v = mate (layerM hd sK) w then pEdge β N else 0)
      have hne : mate (layerM hd sK) w ≠ w := mate_ne hL (layerM hd sK) w
      by_cases h1 : v = w
      · subst h1; simp only [ite_true, Bool.false_eq_true, ite_false, hne, eq_comm]; ring
      · by_cases h2 : v = mate (layerM hd sK) w
        · subst h2; simp only [ite_true, Bool.false_eq_true, ite_false, hne.symm, h1]; ring
        · have h2' : mate (layerM hd sK) w ≠ v := fun h => h2 h.symm
          have h1' : w ≠ v := fun h => h1 h.symm
          simp only [ite_true, Bool.false_eq_true, ite_false, h1, h2, h1', h2']; ring
    simp_rw [hinner]
    rw [rwSegMat, Matrix.mul_apply, ← midLayer_eq_cycLayer hd hN hrN K]
    -- Group sum over `b₀` by `w := midWalk ... u b₀ K`:
    have hgroup : ∑ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (midLayer hd hN r_h K) v (midWalk hL hd hN r_h u b₀ K le_rfl) =
        ∑ w : Tor d L, rwLayerMat (L := L) hd β (midLayer hd hN r_h K) v w *
          ∑ b₀ : Fin K → Bool, if midWalk hL hd hN r_h u b₀ K le_rfl = w then singleMidMass β N b₀ else 0 := by
      have hrew : ∀ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (midLayer hd hN r_h K) v (midWalk hL hd hN r_h u b₀ K le_rfl) =
          ∑ w : Tor d L, rwLayerMat (L := L) hd β (midLayer hd hN r_h K) v w *
            if midWalk hL hd hN r_h u b₀ K le_rfl = w then singleMidMass β N b₀ else 0 := by
        intro b₀
        rw [Finset.sum_eq_single (midWalk hL hd hN r_h u b₀ K le_rfl)
          (fun w _ hw => by simp [hw.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [mul_comm]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _; rw [← Finset.mul_sum]
    rw [hgroup]
    apply Finset.sum_congr rfl; intro w _; rw [ih w]

/-! ## Section 3: Exact Cylinder Bijection (`edgeProb GoodReal = refMass GoodSys`) -/

/-- Real middle trajectory starting from `u` at layer `2*d*r_h` under `ωe`. -/
def realMidWalk {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (ωe : EdgeCfg d L N hd) (u : Tor d L) : ℕ → Tor d L
  | 0 => u
  | t + 1 => layerPermE hL hd ωe (midLayer hd hN r_h t) (realMidWalk hL hd hN r_h ωe u t)

/-- Bits read by the real middle trajectory from `uEnd ωe a` under `ωe`. -/
def realMidBits {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (ωe : EdgeCfg d L N hd) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ) : MidBits d L N r_h A₀ j :=
  fun a t => ωe (edgeSwOf hL hd (midLayer hd hN r_h t.val)
    (realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a.1) t.val))

lemma midWalk_realMidBits {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (ωe : EdgeCfg d L N hd) (A₀ : Finset (Tor d L)) (j : ↥A₀ → ℕ)
    (a : ↥A₀) (t : ℕ) (ht : t ≤ midLen d N r_h (j a)) :
    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωe a.1) (realMidBits hL hd hN r_h ωe A₀ j a) t ht =
      realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a.1) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [midWalk, realMidWalk, realMidBits, layerPermE_apply, ih (by omega)]

lemma realMidWalk_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (r_h : ℕ)
    (ωe : EdgeCfg d L N hd) (u : Tor d L) (t₁ t₂ : ℕ) :
    realMidWalk hL hd hN r_h ωe u (t₁ + t₂) =
      seqWalk hL hd ωe (fun s : Fin t₂ => midLayer hd hN r_h (t₁ + s.val))
        (realMidWalk hL hd hN r_h ωe u t₁) t₂ le_rfl := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    have h1 : ∀ (k : ℕ) (hk : k ≤ t₂),
        seqWalk hL hd ωe (fun s : Fin (t₂ + 1) => midLayer hd hN r_h (t₁ + s.val))
          (realMidWalk hL hd hN r_h ωe u t₁) k (by omega) =
        seqWalk hL hd ωe (fun s : Fin t₂ => midLayer hd hN r_h (t₁ + s.val))
          (realMidWalk hL hd hN r_h ωe u t₁) k hk := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk => simp only [seqWalk, ihk (by omega)]
    rw [show t₁ + (t₂ + 1) = (t₁ + t₂) + 1 by omega, realMidWalk, ih, seqWalk, h1 t₂ le_rfl]

private lemma segPermE_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a k₁ k₂ : ℕ) (h : a + (k₁ + k₂) ≤ numLayers d N) :
    segPermE hL hd ωe (a + k₁) k₂ (by omega) * segPermE hL hd ωe a k₁ (by omega) =
      segPermE hL hd ωe a (k₁ + k₂) h := by
  induction k₂ with
  | zero => simp [segPermE, segPerm]
  | succ k₂ ih =>
    have hstep1 : segPermE hL hd ωe (a + k₁) (k₂ + 1) (by omega) =
        layerPermE hL hd ωe ⟨a + k₁ + k₂, by omega⟩ * segPermE hL hd ωe (a + k₁) k₂ (by omega) := rfl
    have hstep2 : segPermE hL hd ωe a (k₁ + (k₂ + 1)) h =
        layerPermE hL hd ωe ⟨a + (k₁ + k₂), by omega⟩ * segPermE hL hd ωe a (k₁ + k₂) (by omega) := rfl
    rw [hstep1, mul_assoc, ih (by omega), hstep2]
    congr 2; apply Fin.ext; dsimp only; omega

lemma realMidWalk_at_seam {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h ≤ N) (ωe : EdgeCfg d L N hd) (x : Tor d L) (m : ℕ) (hm : 1 ≤ m) :
    realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe x) (m * numLayers d N - 2 * d * r_h) =
      ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[m]) x := by
  have hSh_le : 2 * d * r_h ≤ numLayers d N := Nat.mul_le_mul_left (2 * d) hrN
  -- Helper: advancing by `S - S_h` from `segPermE 0 S_h y` gives `edgeTorusPerm y`:
  have hrest_period : ∀ y : Tor d L,
      seqWalk hL hd ωe (fun s : Fin (numLayers d N - 2 * d * r_h) => midLayer hd hN r_h s.val)
        (uEnd hL hd hN r_h ωe y) (numLayers d N - 2 * d * r_h) le_rfl =
        edgeTorusPerm hL hd ωe y := by
    intro y
    rw [uEnd_eq_segPermE hL hd hN hrN ωe y]
    have hseq_eq : (fun s : Fin (numLayers d N - 2 * d * r_h) => midLayer hd hN r_h s.val) =
        fun s : Fin (numLayers d N - 2 * d * r_h) => ⟨2 * d * r_h + s.val, by have := s.isLt; omega⟩ := by
      funext s; apply Fin.ext; dsimp only [midLayer]
      rw [Nat.mod_eq_of_lt (by have := s.isLt; omega)]
    rw [hseq_eq, seqWalk_fwd_eq_segPermE hL hd ωe (2 * d * r_h) (numLayers d N - 2 * d * r_h) (by omega) _ _ le_rfl]
    rw [← Equiv.Perm.mul_apply]
    have hseg0 := segPermE_add hL hd ωe 0 (2 * d * r_h) (numLayers d N - 2 * d * r_h) (by omega)
    simp only [Nat.zero_add] at hseg0
    rw [hseg0]
    have hsum : 2 * d * r_h + (numLayers d N - 2 * d * r_h) = numLayers d N := by omega
    unfold edgeTorusPerm torusPerm segPermE
    congr 2
  -- Helper: advancing by `S` layers starting from any seam `t₁` with `(S_h + t₁) % S = 0` applies `edgeTorusPerm`:
  have hone_period : ∀ (t₁ : ℕ) (ht₁ : (2 * d * r_h + t₁) % numLayers d N = 0) (y : Tor d L),
      seqWalk hL hd ωe (fun s : Fin (numLayers d N) => midLayer hd hN r_h (t₁ + s.val)) y (numLayers d N) le_rfl =
        edgeTorusPerm hL hd ωe y := by
    intro t₁ ht₁ y
    have hseq_eq : (fun s : Fin (numLayers d N) => midLayer hd hN r_h (t₁ + s.val)) =
        fun s : Fin (numLayers d N) => ⟨0 + s.val, by have := s.isLt; omega⟩ := by
      funext s; apply Fin.ext; dsimp only [midLayer]
      rw [show 2 * d * r_h + (t₁ + s.val) = (2 * d * r_h + t₁) + s.val by omega,
          Nat.add_mod, ht₁, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt s.isLt, Nat.zero_add]
    rw [hseq_eq, seqWalk_fwd_eq_segPermE hL hd ωe 0 (numLayers d N) (by omega) y (numLayers d N) le_rfl]
    rfl
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, one_mul, Function.iterate_one]
      have h0 := realMidWalk_add hL hd hN r_h ωe (uEnd hL hd hN r_h ωe x) 0 (numLayers d N - 2 * d * r_h)
      simp only [Nat.zero_add, realMidWalk] at h0
      exact h0.trans (hrest_period x)
    · have hm1 : 1 ≤ m := by omega
      have hsplit : (m + 1) * numLayers d N - 2 * d * r_h =
          (m * numLayers d N - 2 * d * r_h) + numLayers d N := by
        have : 2 * d * r_h ≤ m * numLayers d N := le_trans hSh_le (Nat.le_mul_of_pos_left _ hm1)
        have hadd : (m + 1) * numLayers d N = m * numLayers d N + numLayers d N := by ring
        omega
      rw [hsplit, realMidWalk_add, ih hm1, Function.iterate_succ_apply']
      have hmod0 : (2 * d * r_h + (m * numLayers d N - 2 * d * r_h)) % numLayers d N = 0 := by
        have : 2 * d * r_h ≤ m * numLayers d N := le_trans hSh_le (Nat.le_mul_of_pos_left _ hm1)
        rw [Nat.add_sub_of_le this, Nat.mul_mod_left]
      exact hone_period _ hmod0 _

lemma realMidWalk_end_iff {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N) (ωe : EdgeCfg d L N hd)
    (x y : Tor d L) (k : ℕ) (hk : 1 ≤ k) :
    realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe x) (midLen d N r_h k) =
      vEnd hL hd hN r_h hr1 (by omega) ωe y ↔
    ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) x = y := by
  have hSh_le : 2 * d * r_h ≤ numLayers d N := Nat.mul_le_mul_left (2 * d) (by omega)
  have h2Sh_le : 2 * (2 * d * r_h) ≤ k * numLayers d N := by
    have : 2 * (2 * d * r_h) ≤ numLayers d N := by unfold numLayers; nlinarith
    exact this.trans (Nat.le_mul_of_pos_left _ hk)
  have hsplit : k * numLayers d N - 2 * d * r_h = midLen d N r_h k + 2 * d * r_h := by
    unfold midLen; omega
  have hstepR : segPermE hL hd ωe (2 * d * (N - r_h)) (2 * d * r_h) (by
        unfold numLayers; have : (N - r_h) + r_h = N := Nat.sub_add_cancel (by omega); nlinarith)
      (realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe x) (midLen d N r_h k)) =
      ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) x := by
    rw [← realMidWalk_at_seam (r_h := r_h) hL hd hN (by omega) ωe x k hk, hsplit, realMidWalk_add]
    have hsum : 2 * d * (N - r_h) + 2 * d * r_h = numLayers d N := by
      unfold numLayers; have : (N - r_h) + r_h = N := Nat.sub_add_cancel (by omega)
      calc 2 * d * (N - r_h) + 2 * d * r_h = 2 * d * ((N - r_h) + r_h) := by ring
        _ = 2 * d * N := by rw [this]
    have hseq_eq : (fun s : Fin (2 * d * r_h) => midLayer hd hN r_h (midLen d N r_h k + s.val)) =
        fun s : Fin (2 * d * r_h) => ⟨2 * d * (N - r_h) + s.val, by have := s.isLt; omega⟩ := by
      funext s; apply Fin.ext; dsimp only [midLayer]
      have harg : 2 * d * r_h + (midLen d N r_h k + s.val) =
          (k - 1) * numLayers d N + (2 * d * (N - r_h) + s.val) := by
        unfold midLen
        have hk1 : (k - 1) * numLayers d N + numLayers d N = k * numLayers d N := by
          have : (k - 1) + 1 = k := Nat.sub_add_cancel hk
          calc (k - 1) * numLayers d N + numLayers d N = ((k - 1) + 1) * numLayers d N := by ring
            _ = k * numLayers d N := by rw [this]
        omega
      rw [harg, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
    rw [hseq_eq, seqWalk_fwd_eq_segPermE hL hd ωe (2 * d * (N - r_h)) (2 * d * r_h) (by omega) _ _ le_rfl]
  rw [vEnd_eq_segPermE_inv hL hd hN hr1 (by omega) ωe y]
  change _ = (segPermE hL hd ωe (2 * d * (N - r_h)) (2 * d * r_h) _).symm y ↔ _
  rw [Equiv.eq_symm_apply, hstepR]

/-- Middle walk avoids early hits of `T₀` at intermediate seams `1 ≤ m < k`. -/
def midNoEarlyHit {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (h2rh : 2 * r_h ≤ N) (T₀ : Finset (Tor d L)) (u : Tor d L)
    (k : ℕ) (b : Fin (midLen d N r_h k) → Bool) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (hmk_lt : m < k),
    midWalk hL hd hN r_h u b (m * numLayers d N - 2 * d * r_h) (by
      unfold midLen
      have hSh : 2 * (2 * d * r_h) ≤ numLayers d N := by unfold numLayers; nlinarith
      have hm_le : m + 1 ≤ k := by omega
      have hmk : m * numLayers d N + numLayers d N ≤ k * numLayers d N := by
        calc m * numLayers d N + numLayers d N = (m + 1) * numLayers d N := by ring
          _ ≤ k * numLayers d N := Nat.mul_le_mul_right _ hm_le
      omega) ∉ T₀

/-- Switch disjointness of the reference system `(j, ωL, ωR, B)`:
all middle switches avoid `Q_L`, avoid `Q_R`, and are pairwise distinct across `(a, t)`. -/
def SwDisj {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j) : Prop :=
  (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
    midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉ Q_L_all hL hd hN r_h A₀ ωL) ∧
  (∀ (a : ↥A₀) (t : Fin (midLen d N r_h (j a))),
    midSw hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) t ∉ Q_R_all hL hd hN r_h hr1 hrN A₀ φ₀ ωR) ∧
  Function.Injective (fun p : (a : ↥A₀) × Fin (midLen d N r_h (j a)) =>
    midSw hL hd hN r_h (uEnd hL hd hN r_h ωL p.1.1) (B p.1) p.2)

/-- Witness predicate that `j` is the first-hit lap tuple of `ωe` matching `φ₀` on `A₀`. -/
def torusWitness {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (ωe : EdgeCfg d L N hd) (j : ↥A₀ → ℕ) : Prop :=
  ∀ a : ↥A₀, 0 < j a ∧
    ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a]) a.1 = φ₀ a.1 ∧
    ∀ k : ℕ, 0 < k → k < j a → ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k]) a.1 ∉ T₀

/-- Endpoint matching predicate for the reference system `(j, ωL, ωR, B)`. -/
def MatchEnd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j) : Prop :=
  ∀ a : ↥A₀,
    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (midLen d N r_h (j a)) le_rfl =
      vEnd hL hd hN r_h hr1 hrN ωR (φ₀ a.1)

/-- Good reference configuration at fixed lap tuple `j`. -/
def GoodSysAt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j) : Prop :=
  MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
  (∀ a : ↥A₀, midNoEarlyHit hL hd hN r_h h2rh T₀ (uEnd hL hd hN r_h ωL a.1) (j a) (B a)) ∧
  SwDisj hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B

/-- Good real configuration at fixed lap tuple `j`. -/
def GoodRealAt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (ωe : EdgeCfg d L N hd) : Prop :=
  torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
  SwDisj hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωe ωe (realMidBits hL hd hN r_h ωe A₀ j)

/-- Good real event on `torusPrescribedTrunc` (exists witnessing `j ∈ lapTuples` with `SwDisj`). -/
def GoodReal {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (N_ent : ℕ)
    (ωe : EdgeCfg d L N hd) : Prop :=
  ∃ j ∈ lapTuples A₀ N_ent, GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe

lemma torusWitness_unique {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (hφ₀T : ∀ a ∈ A₀, φ₀ a ∈ T₀) (ωe : EdgeCfg d L N hd)
    {j₁ j₂ : ↥A₀ → ℕ}
    (h1 : torusWitness hL hd T₀ A₀ φ₀ ωe j₁) (h2 : torusWitness hL hd T₀ A₀ φ₀ ωe j₂) :
    j₁ = j₂ := by
  funext a
  obtain ⟨hp1, he1, hno1⟩ := h1 a
  obtain ⟨hp2, he2, hno2⟩ := h2 a
  rcases lt_trichotomy (j₁ a) (j₂ a) with hlt | heq | hgt
  · exact absurd (he1 ▸ hφ₀T a.1 a.2) (hno2 (j₁ a) hp1 hlt)
  · exact heq
  · exact absurd (he2 ▸ hφ₀T a.1 a.2) (hno1 (j₂ a) hp2 hgt)

lemma GoodRealAt_iff_GoodSysAt_self {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj_pos : ∀ a : ↥A₀, 1 ≤ j a) (ωe : EdgeCfg d L N hd) :
    GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ↔
      GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ωe (realMidBits hL hd hN r_h ωe A₀ j) := by
  unfold GoodRealAt GoodSysAt torusWitness MatchEnd midNoEarlyHit
  constructor
  · rintro ⟨hwit, hdisj⟩
    refine ⟨?_, ?_, hdisj⟩
    · intro a
      rw [midWalk_realMidBits]
      exact (realMidWalk_end_iff hL hd hN hr1 h2rh ωe a.1 (φ₀ a.1) (j a) (hj_pos a)).mpr (hwit a).2.1
    · intro a m hm0 hmlt
      rw [midWalk_realMidBits, realMidWalk_at_seam hL hd hN (by omega) ωe a.1 m hm0]
      exact (hwit a).2.2 m hm0 hmlt
  · rintro ⟨hmatch, hno, hdisj⟩
    refine ⟨fun a => ⟨hj_pos a, ?_, ?_⟩, hdisj⟩
    · have hm := hmatch a
      rw [midWalk_realMidBits] at hm
      exact (realMidWalk_end_iff hL hd hN hr1 h2rh ωe a.1 (φ₀ a.1) (j a) (hj_pos a)).mp hm
    · intro m hm0 hmlt
      have hna := hno a m hm0 hmlt
      rw [midWalk_realMidBits, realMidWalk_at_seam hL hd hN (by omega) ωe a.1 m hm0] at hna
      exact hna

/-- Fixed-`j` exact cylinder identity via switch-overwrite bijection on
`EdgeCfg × EdgeCfg × EdgeCfg × MidBits`. -/
theorem edgeProb_GoodRealAt_eq_refMass_GoodSysAt {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a) :
    edgeProb (L := L) (N := N) (hd := hd) β (GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j) =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0 := by
  let MidIdx := (a : ↥A₀) × Fin (midLen d N r_h (j a))
  let midSwF : EdgeCfg d L N hd → MidBits d L N r_h A₀ j → MidIdx → EdgeSw d L N hd :=
    fun ωL B p => midSw hL hd hN r_h (uEnd hL hd hN r_h ωL p.1.1) (B p.1) p.2
  let Q_M : EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Finset (EdgeSw d L N hd) :=
    fun ωL B => Finset.univ.image (midSwF ωL B)
  -- Helper: if `ωe` agrees with `B` on `midSwF ωL B` and `uEnd ωe = uEnd ωL`, then `realMidBits ωe = B`.
  have hreal_mid_eq : ∀ (ωe ωL : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j),
      (∀ a ∈ A₀, uEnd hL hd hN r_h ωe a = uEnd hL hd hN r_h ωL a) →
      (∀ p : MidIdx, ωe (midSwF ωL B p) = B p.1 p.2) →
      realMidBits hL hd hN r_h ωe A₀ j = B := by
    intro ωe ωL B hu hB
    funext a t
    have hwalk : ∀ (k : ℕ) (hk : k ≤ midLen d N r_h (j a)),
        realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe a.1) k =
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) k hk := by
      intro k hk; induction k with
      | zero => exact hu a.1 a.2
      | succ k ih =>
        rw [realMidWalk, midWalk, layerPermE_apply, ih (by omega)]
        have hbit : ωe (edgeSwOf hL hd (midLayer hd hN r_h k)
            (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) k (by omega))) =
            B a ⟨k, by omega⟩ := hB ⟨a, ⟨k, by omega⟩⟩
        rw [hbit]
    unfold realMidBits
    rw [hwalk t.val (le_of_lt t.isLt)]
    exact hB ⟨a, t⟩
  -- Rewrite both sides as sums over `U4 := univ ×ˢ univ ×ˢ univ ×ˢ univ`:
  let U4 : Finset (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) :=
    (Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
    ((Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
     ((Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
      (Finset.univ : Finset (MidBits d L N r_h A₀ j))))
  have hmem_U4 : ∀ x, x ∈ U4 := fun x =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  let S_real := U4.filter (fun x => GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j x.1)
  let S_ref := U4.filter (fun y => GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j y.2.1 y.2.2.1 y.2.2.2)
  have hLHS_eq : edgeProb (L := L) (N := N) (hd := hd) β (GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j) =
      ∑ x ∈ S_real, edgeMass β x.1 * edgeMass β x.2.1 * edgeMass β x.2.2.1 * midBitMass β r_h A₀ j x.2.2.2 := by
    dsimp only [S_real, U4]
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    unfold edgeProb
    apply Finset.sum_congr rfl; intro ωe _
    by_cases h : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe
    · simp only [h, ite_true]
      have hfac : (∑ ωL' : EdgeCfg d L N hd, ∑ ωR' : EdgeCfg d L N hd, ∑ B' : MidBits d L N r_h A₀ j,
          edgeMass β ωe * edgeMass β ωL' * edgeMass β ωR' * midBitMass β r_h A₀ j B') =
          edgeMass β ωe * (∑ ωL' : EdgeCfg d L N hd, edgeMass β ωL') *
            (∑ ωR' : EdgeCfg d L N hd, edgeMass β ωR') *
            (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
        calc (∑ ωL' : EdgeCfg d L N hd, ∑ ωR' : EdgeCfg d L N hd, ∑ B' : MidBits d L N r_h A₀ j,
              edgeMass β ωe * edgeMass β ωL' * edgeMass β ωR' * midBitMass β r_h A₀ j B')
            = ∑ ωL' : EdgeCfg d L N hd, ∑ ωR' : EdgeCfg d L N hd,
                (edgeMass β ωe * edgeMass β ωL' * edgeMass β ωR') *
                (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
              simp_rw [← Finset.mul_sum]
          _ = ∑ ωL' : EdgeCfg d L N hd,
                ((edgeMass β ωe * edgeMass β ωL') * (∑ ωR' : EdgeCfg d L N hd, edgeMass β ωR')) *
                (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
              apply Finset.sum_congr rfl; intro ωL' _
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (edgeMass β ωe * (∑ ωL' : EdgeCfg d L N hd, edgeMass β ωL')) *
                (∑ ωR' : EdgeCfg d L N hd, edgeMass β ωR') *
                (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac, sum_edgeMass_eq_one (L := L), sum_midBitMass_eq_one]; ring
    · simp [h]
  have hRHS_eq : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0) =
      ∑ y ∈ S_ref, edgeMass β y.2.1 * edgeMass β y.2.2.1 * midBitMass β r_h A₀ j y.2.2.2 * edgeMass β y.1 := by
    dsimp only [S_ref, U4]
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hfac : (∑ ω_free : EdgeCfg d L N hd, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          ∑ B : MidBits d L N r_h A₀ j,
            if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B * edgeMass β ω_free
            else 0) =
        (∑ ω_free : EdgeCfg d L N hd, edgeMass β ω_free) *
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ω_free _
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωL _
      apply Finset.sum_congr rfl; intro ωR _
      apply Finset.sum_congr rfl; intro B _
      by_cases h : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B <;> simp [h, mul_comm]
    rw [hfac, sum_edgeMass_eq_one (L := L), one_mul]
  rw [hLHS_eq, hRHS_eq]
  -- Define explicit switch-overwrite maps `Φ` and `Ψ`:
  let Φ : (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) →
      (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) := fun x =>
    let ωe := x.1
    let ωL' := x.2.1
    let ωR' := x.2.2.1
    let B' := x.2.2.2
    let QL := Q_L_all hL hd hN r_h A₀ ωe
    let QR := Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
    let B := realMidBits hL hd hN r_h ωe A₀ j
    let ωL : EdgeCfg d L N hd := fun e => if e ∈ QL then ωe e else ωL' e
    let ωR : EdgeCfg d L N hd := fun e => if e ∈ QR then ωe e else ωR' e
    let ω_free : EdgeCfg d L N hd := fun e =>
      if e ∈ QL then ωL' e
      else if e ∈ QR then ωR' e
      else if h : ∃ p : MidIdx, midSwF ωe B p = e then B' (Classical.choose h).1 (Classical.choose h).2
      else ωe e
    (ω_free, ωL, ωR, B)
  let Ψ : (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) →
      (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) := fun y =>
    let ω_free := y.1
    let ωL := y.2.1
    let ωR := y.2.2.1
    let B := y.2.2.2
    let QL := Q_L_all hL hd hN r_h A₀ ωL
    let QR := Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
    let ωe : EdgeCfg d L N hd := fun e =>
      if e ∈ QL then ωL e
      else if e ∈ QR then ωR e
      else if h : ∃ p : MidIdx, midSwF ωL B p = e then B (Classical.choose h).1 (Classical.choose h).2
      else ω_free e
    let ωL' : EdgeCfg d L N hd := fun e => if e ∈ QL then ω_free e else ωL e
    let ωR' : EdgeCfg d L N hd := fun e => if e ∈ QR then ω_free e else ωR e
    let B' : MidBits d L N r_h A₀ j := fun a t => ω_free (midSwF ωL B ⟨a, t⟩)
    (ωe, ωL', ωR', B')
  -- Verify `Φ` maps `S_real` into `S_ref`, `Ψ` maps `S_ref` into `S_real`, they are mutual inverses, and preserve weight!
  have hΦ_mem : ∀ x ∈ S_real, Φ x ∈ S_ref := by
    intro x hx
    have hgood : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j x.1 := (Finset.mem_filter.mp hx).2
    have hsys := (GoodRealAt_iff_GoodSysAt_self hL hd hN hr1 h2rh T₀ A₀ φ₀ hj_pos x.1).mp hgood
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (ω₁ := x.1) (ω₂ := (Φ x).2.1)
      (fun e he => by simp [Φ, he])
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (ω₁ := x.1) (ω₂ := (Φ x).2.2.1)
      (fun e he => by simp [Φ, he])
    refine Finset.mem_filter.mpr ⟨hmem_U4 _, ?_⟩
    obtain ⟨hm, hno, hLdisj, hRdisj, hinj⟩ := hsys
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a; dsimp only [Φ]; rw [← hQL.2 a.1 a.2, ← hQR.2 a.1 a.2]; exact hm a
    · intro a m hm0 hmlt; dsimp only [Φ]; rw [← hQL.2 a.1 a.2]; exact hno a m hm0 hmlt
    · intro a t; dsimp only [Φ]; rw [← hQL.1, ← hQL.2 a.1 a.2]; exact hLdisj a t
    · intro a t; dsimp only [Φ]; rw [← hQR.1, ← hQL.2 a.1 a.2]; exact hRdisj a t
    · intro p₁ p₂ hp; dsimp only [Φ] at hp
      rw [← hQL.2 p₁.1.1 p₁.1.2, ← hQL.2 p₂.1.1 p₂.1.2] at hp
      exact hinj hp
  have hΨ_mem : ∀ y ∈ S_ref, Ψ y ∈ S_real := by
    intro y hy
    have hsys : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j y.2.1 y.2.2.1 y.2.2.2 := (Finset.mem_filter.mp hy).2
    obtain ⟨hm, hno, hLdisj, hRdisj, hinj⟩ := hsys
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ y.2.1 y.2.2.1
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (ω₁ := y.2.1) (ω₂ := (Ψ y).1)
      (fun e he => by simp [Ψ, he])
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (ω₁ := y.2.2.1) (ω₂ := (Ψ y).1)
      (fun e he => by
        have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ y.2.1 := Finset.disjoint_right.mp hLR he
        simp [Ψ, hnotL, he])
    have hMid_bit : ∀ p : MidIdx, (Ψ y).1 (midSwF y.2.1 y.2.2.2 p) = y.2.2.2 p.1 p.2 := by
      intro p
      have hnotL : midSwF y.2.1 y.2.2.2 p ∉ Q_L_all hL hd hN r_h A₀ y.2.1 := hLdisj p.1 p.2
      have hnotR : midSwF y.2.1 y.2.2.2 p ∉ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ y.2.2.1 := hRdisj p.1 p.2
      have hex : ∃ q : MidIdx, midSwF y.2.1 y.2.2.2 q = midSwF y.2.1 y.2.2.2 p := ⟨p, rfl⟩
      dsimp only [Ψ]
      simp only [hnotL, ite_false, hnotR, hex, dite_true]
      have hch : Classical.choose hex = p := hinj (Classical.choose_spec hex)
      rw [hch]
    have hB_eq : realMidBits hL hd hN r_h (Ψ y).1 A₀ j = y.2.2.2 :=
      hreal_mid_eq (Ψ y).1 y.2.1 y.2.2.2 (fun a ha => (hQL.2 a ha).symm) hMid_bit
    refine Finset.mem_filter.mpr ⟨hmem_U4 _, ?_⟩
    rw [GoodRealAt_iff_GoodSysAt_self hL hd hN hr1 h2rh T₀ A₀ φ₀ hj_pos, hB_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a; rw [← hQL.2 a.1 a.2, ← hQR.2 a.1 a.2]; exact hm a
    · intro a m hm0 hmlt; rw [← hQL.2 a.1 a.2]; exact hno a m hm0 hmlt
    · intro a t; rw [← hQL.1, ← hQL.2 a.1 a.2]; exact hLdisj a t
    · intro a t; rw [← hQR.1, ← hQL.2 a.1 a.2]; exact hRdisj a t
    · intro p₁ p₂ hp; dsimp only at hp
      rw [← hQL.2 p₁.1.1 p₁.1.2, ← hQL.2 p₂.1.1 p₂.1.2] at hp
      exact hinj hp
  have hΨΦ : ∀ x ∈ S_real, Ψ (Φ x) = x := by
    intro x hx
    rcases x with ⟨ωe, ωL', ωR', B'⟩
    have hgood : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := (Finset.mem_filter.mp hx).2
    obtain ⟨hLdisj, hRdisj, hinj⟩ := hgood.2
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ ωe ωe
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (ω₁ := ωe) (ω₂ := (Φ (ωe, ωL', ωR', B')).2.1)
      (fun e he => by simp [Φ, he])
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (ω₁ := ωe) (ω₂ := (Φ (ωe, ωL', ωR', B')).2.2.1)
      (fun e he => by simp [Φ, he])
    set B := realMidBits hL hd hN r_h ωe A₀ j with hB_def
    have hmid_eq : ∀ p : MidIdx, midSwF (Φ (ωe, ωL', ωR', B')).2.1 B p = midSwF ωe B p := by
      intro p; dsimp only [midSwF]; rw [← hQL.2 p.1.1 p.1.2]
    have hB_val : ∀ p : MidIdx, B p.1 p.2 = ωe (midSwF ωe B p) := by
      intro p; dsimp only [B, realMidBits, midSwF, midSw]; rw [midWalk_realMidBits]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext e
      dsimp only [Ψ, Φ]
      rw [← hQL.1, ← hQR.1]
      simp only [← hB_def]
      simp_rw [show ∀ p, midSwF (fun e => if e ∈ Q_L_all hL hd hN r_h A₀ ωe then ωe e else ωL' e) B p =
          midSwF ωe B p from hmid_eq]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωe
      · simp [heL]
      · by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
        · simp [heL, heR]
        · by_cases heM : ∃ p : MidIdx, midSwF ωe B p = e
          · simp only [heL, heR, ite_false, heM, dite_true]
            generalize_proofs heM'
            have hspec : midSwF ωe B (Classical.choose heM') = e := by
              rw [← hmid_eq]; exact Classical.choose_spec heM'
            rw [hB_val, hspec]
          · simp [heL, heR, heM]
    · funext e
      dsimp only [Ψ, Φ]; rw [← hQL.1]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωe <;> simp [heL]
    · funext e
      dsimp only [Ψ, Φ]; rw [← hQR.1]
      by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
      · have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ ωe := Finset.disjoint_right.mp hLR heR
        simp [heR, hnotL]
      · simp [heR]
    · funext a t
      dsimp only [Ψ, Φ]
      have hmid_eq' : midSwF (fun e => if e ∈ Q_L_all hL hd hN r_h A₀ ωe then ωe e else ωL' e) B ⟨a, t⟩ =
          midSwF ωe B ⟨a, t⟩ := hmid_eq ⟨a, t⟩
      simp only [← hB_def, hmid_eq']
      have hnotL : midSwF ωe B ⟨a, t⟩ ∉ Q_L_all hL hd hN r_h A₀ ωe := hLdisj a t
      have hnotR : midSwF ωe B ⟨a, t⟩ ∉ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe := hRdisj a t
      split_ifs with hex'
      · generalize_proofs hex''
        have hspec : midSwF ωe B (Classical.choose hex'') = midSwF ωe B ⟨a, t⟩ :=
          (Classical.choose_spec hex'').trans hmid_eq'
        exact congrArg (fun p : MidIdx => B' p.1 p.2) (hinj hspec)
      · exact absurd ⟨⟨a, t⟩, rfl⟩ hex'
  have hΦΨ : ∀ y ∈ S_ref, Φ (Ψ y) = y := by
    intro y hy
    rcases y with ⟨ω_free, ωL, ωR, B⟩
    have hsys : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B := (Finset.mem_filter.mp hy).2
    obtain ⟨_, _, hLdisj, hRdisj, hinj⟩ := hsys
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ ωL ωR
    set ωe := (Ψ (ω_free, ωL, ωR, B)).1
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (ω₁ := ωL) (ω₂ := ωe)
      (fun e he => by simp [ωe, Ψ, he])
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (ω₁ := ωR) (ω₂ := ωe)
      (fun e he => by
        have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ ωL := Finset.disjoint_right.mp hLR he
        simp [ωe, Ψ, hnotL, he])
    have hMid_bit : ∀ p : MidIdx, ωe (midSwF ωL B p) = B p.1 p.2 := by
      intro p
      have hnotL : midSwF ωL B p ∉ Q_L_all hL hd hN r_h A₀ ωL := hLdisj p.1 p.2
      have hnotR : midSwF ωL B p ∉ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR := hRdisj p.1 p.2
      have hex : ∃ q : MidIdx, midSwF ωL B q = midSwF ωL B p := ⟨p, rfl⟩
      dsimp only [ωe, Ψ]
      simp only [hnotL, hnotR, ite_false, hex, dite_true]
      have hch : Classical.choose hex = p := hinj (Classical.choose_spec hex)
      exact congrArg (fun q : MidIdx => B q.1 q.2) hch
    have hB_eq : realMidBits hL hd hN r_h ωe A₀ j = B :=
      hreal_mid_eq ωe ωL B (fun a ha => (hQL.2 a ha).symm) hMid_bit
    have hmid_eq : ∀ p : MidIdx, midSwF ωe B p = midSwF ωL B p := by
      intro p; dsimp only [midSwF]; rw [← hQL.2 p.1.1 p.1.2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext e
      dsimp only [Φ, Ψ]
      change (if e ∈ Q_L_all hL hd hN r_h A₀ ωe then
          (if e ∈ Q_L_all hL hd hN r_h A₀ ωL then ω_free e else ωL e)
        else if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe then
          (if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR then ω_free e else ωR e)
        else if h : ∃ p : MidIdx, midSwF ωe (realMidBits hL hd hN r_h ωe A₀ j) p = e then
          ω_free (midSwF ωL B (Classical.choose h))
        else ωe e) = ω_free e
      rw [← hQL.1, ← hQR.1, hB_eq]
      simp_rw [hmid_eq]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωL
      · simp [heL]
      · by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
        · simp [heL, heR]
        · by_cases heM : ∃ p : MidIdx, midSwF ωL B p = e
          · simp only [heL, heR, ite_false, heM, dite_true]
            rw [Classical.choose_spec heM]
          · simp [heL, heR, heM, ωe, Ψ]
    · funext e
      dsimp only [Φ, Ψ]
      change (if e ∈ Q_L_all hL hd hN r_h A₀ ωe then ωe e else
        if e ∈ Q_L_all hL hd hN r_h A₀ ωL then ω_free e else ωL e) = ωL e
      rw [← hQL.1]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωL
      · simp [heL, ωe, Ψ]
      · simp [heL]
    · funext e
      dsimp only [Φ, Ψ]
      change (if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe then ωe e else
        if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR then ω_free e else ωR e) = ωR e
      rw [← hQR.1]
      by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
      · have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ ωL := Finset.disjoint_right.mp hLR heR
        simp [heR, hnotL, ωe, Ψ]
      · simp [heR]
    · exact hB_eq
  -- Weight preservation under `Φ`:
  have hweight : ∀ x ∈ S_real,
      edgeMass β x.1 * edgeMass β x.2.1 * edgeMass β x.2.2.1 * midBitMass β r_h A₀ j x.2.2.2 =
      edgeMass β (Φ x).2.1 * edgeMass β (Φ x).2.2.1 * midBitMass β r_h A₀ j (Φ x).2.2.2 *
        edgeMass β (Φ x).1 := by
    intro x hx
    rcases x with ⟨ωe, ωL', ωR', B'⟩
    have hgood : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := (Finset.mem_filter.mp hx).2
    obtain ⟨hLdisj, hRdisj, hinj⟩ := hgood.2
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ ωe ωe
    set QL := Q_L_all hL hd hN r_h A₀ ωe
    set QR := Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
    set B := realMidBits hL hd hN r_h ωe A₀ j
    set QM := Q_M ωe B
    have hLM : Disjoint QL QM := by
      rw [Finset.disjoint_right]; intro e heM heL
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heM
      exact hLdisj p.1 p.2 heL
    have hRM : Disjoint QR QM := by
      rw [Finset.disjoint_right]; intro e heM heR
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heM
      exact hRdisj p.1 p.2 heR
    -- Rewrite `midBitMass` as a product over `QM` using injectivity of `midSwF ωe B`:
    have hmid_prod : ∀ (C : MidBits d L N r_h A₀ j),
        midBitMass β r_h A₀ j C =
          ∏ e ∈ QM, if h : ∃ p : MidIdx, midSwF ωe B p = e then
            bitW β N (C (Classical.choose h).1 (Classical.choose h).2) else 1 := by
      intro C
      unfold midBitMass singleMidMass
      rw [← Fintype.prod_sigma (fun p : MidIdx => bitW β N (C p.1 p.2))]
      dsimp only [QM, Q_M]
      rw [Finset.prod_image (fun p₁ _ p₂ _ h => hinj h)]
      apply Finset.prod_congr rfl; intro p _
      split_ifs with hex'
      · have hch : Classical.choose hex' = p := hinj (Classical.choose_spec hex')
        exact (congrArg (fun q : MidIdx => bitW β N (C q.1 q.2)) hch).symm
      · exact absurd ⟨p, rfl⟩ hex'
    have hmid_ext : ∀ (C : MidBits d L N r_h A₀ j),
        midBitMass β r_h A₀ j C =
          ∏ e : EdgeSw d L N hd, if h : ∃ p : MidIdx, midSwF ωe B p = e then
            bitW β N (C (Classical.choose h).1 (Classical.choose h).2) else 1 := by
      intro C
      rw [hmid_prod C]
      refine Finset.prod_subset (Finset.subset_univ QM) ?_
      intro e _ heNot
      have hno : ¬ ∃ p : MidIdx, midSwF ωe B p = e := by
        rintro ⟨p, rfl⟩
        dsimp only [QM, Q_M] at heNot
        exact heNot (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
      simp only [hno, dite_false]
    dsimp only [Φ]
    rw [hmid_ext B', hmid_ext B]
    unfold edgeMass
    change (∏ e, bitW β N (ωe e)) * (∏ e, bitW β N (ωL' e)) * (∏ e, bitW β N (ωR' e)) * _ =
      (∏ e, bitW β N (if e ∈ QL then ωe e else ωL' e)) *
      (∏ e, bitW β N (if e ∈ QR then ωe e else ωR' e)) * _ *
      (∏ e, bitW β N (if e ∈ QL then ωL' e else if e ∈ QR then ωR' e else
        if h : ∃ p : MidIdx, midSwF ωe B p = e then B' (Classical.choose h).1 (Classical.choose h).2 else ωe e))
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    by_cases heL : e ∈ QL
    · have hnotR : e ∉ QR := Finset.disjoint_left.mp hLR heL
      have hnotM : ¬ ∃ p : MidIdx, midSwF ωe B p = e := by
        rintro ⟨p, rfl⟩; exact hLdisj p.1 p.2 heL
      simp only [heL, ite_true, hnotR, ite_false, hnotM, dite_false]; ring
    · by_cases heR : e ∈ QR
      · have hnotM : ¬ ∃ p : MidIdx, midSwF ωe B p = e := by
          rintro ⟨p, rfl⟩; exact hRdisj p.1 p.2 heR
        simp only [heL, ite_false, heR, ite_true, hnotM, dite_false]; ring
      · by_cases heM : ∃ p : MidIdx, midSwF ωe B p = e
        · simp only [heL, heR, ite_false, heM, dite_true]
          have hBe : B (Classical.choose heM).1 (Classical.choose heM).2 = ωe e := by
            set p := Classical.choose heM
            have hp : midSwF ωe B p = e := Classical.choose_spec heM
            rw [← hp]; dsimp only [midSwF, midSw, B, realMidBits]
            rw [midWalk_realMidBits]
          rw [hBe]; ring
        · simp only [heL, heR, ite_false, heM, dite_false]; ring
  exact Finset.sum_bij (fun x _ => Φ x) hΦ_mem
    (fun x₁ hx₁ x₂ hx₂ heq => by rw [← hΨΦ x₁ hx₁, ← hΨΦ x₂ hx₂, heq])
    (fun y hy => ⟨Ψ y, hΨ_mem y hy, hΦΨ y hy⟩)
    hweight

/-- Reference mass summed over all `j ∈ lapTuples A₀ N_ent` of the good reference event `GoodSysAt`. -/
def refGoodMass {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (N_ent : ℕ) : ℝ :=
  ∑ j ∈ lapTuples A₀ N_ent,
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
      if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
        edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
      else 0

/-- Unconstrained reference endpoint-matching mass for a fixed lap tuple `j`
(equals `E_{ωL, ωR}[∏_a rwSegMat (midLen (j a)) (vEnd ωR (φ₀ a)) (uEnd ωL a)]`). -/
def refMatchMassAt {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (j : ↥A₀ → ℕ) : ℝ :=
  ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
    if MatchEnd hL hd hN r_h hr1 hrN A₀ φ₀ j ωL ωR B then
      edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
    else 0

lemma refMatchMassAt_eq_exp_prod_rwSegMat {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h < N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L) (j : ↥A₀ → ℕ) :
    refMatchMassAt hL hd hN β r_h hr1 (le_of_lt hrN) A₀ φ₀ j =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR *
          ∏ a : ↥A₀, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
            (vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ a.1)) (uEnd hL hd hN r_h ωL a.1) := by
  unfold refMatchMassAt
  apply Finset.sum_congr rfl; intro ωL _
  apply Finset.sum_congr rfl; intro ωR _
  have hprod : (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (le_of_lt hrN) A₀ φ₀ j ωL ωR B then
          midBitMass β r_h A₀ j B else 0) =
      ∏ a : ↥A₀, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a))
        (vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ a.1)) (uEnd hL hd hN r_h ωL a.1) := by
    have hrew : ∀ B : MidBits d L N r_h A₀ j,
        (if MatchEnd hL hd hN r_h hr1 (le_of_lt hrN) A₀ φ₀ j ωL ωR B then
          midBitMass β r_h A₀ j B else 0) =
        ∏ a : ↥A₀, if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (midLen d N r_h (j a)) le_rfl =
            vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ a.1) then singleMidMass β N (B a) else 0 := by
      intro B
      by_cases h : MatchEnd hL hd hN r_h hr1 (le_of_lt hrN) A₀ φ₀ j ωL ωR B
      · simp only [h, ite_true]; unfold midBitMass
        exact Finset.prod_congr rfl (fun a _ => by simp [h a])
      · simp only [h, ite_false]
        unfold MatchEnd at h; push Not at h
        obtain ⟨a₀, ha₀⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])).symm
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (a : ↥A₀) (b : Fin (midLen d N r_h (j a)) → Bool) =>
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) b (midLen d N r_h (j a)) le_rfl =
          vEnd hL hd hN r_h hr1 (le_of_lt hrN) ωR (φ₀ a.1) then singleMidMass β N b else 0)]
    apply Finset.prod_congr rfl; intro a _
    exact sum_singleMidMass_eq_rwSegMat hL hd hN β hrN _ _ _
  rw [← hprod, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B _
  by_cases h : MatchEnd hL hd hN r_h hr1 (le_of_lt hrN) A₀ φ₀ j ωL ωR B <;> simp [h]

/-- Exact total cylinder identity summed over `j ∈ lapTuples A₀ N_ent`. -/
theorem edgeProb_GoodReal_eq_refGoodMass {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (hφ₀T : ∀ a ∈ A₀, φ₀ a ∈ T₀) (N_ent : ℕ) :
    edgeProb (L := L) (N := N) (hd := hd) β (GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent) =
      refGoodMass hL hd hN β r_h hr1 h2rh T₀ A₀ φ₀ N_ent := by
  have hsum_j : edgeProb (L := L) (N := N) (hd := hd) β (GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent) =
      ∑ j ∈ lapTuples A₀ N_ent,
        edgeProb (L := L) (N := N) (hd := hd) β (GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j) := by
    unfold edgeProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ωe _
    by_cases h : GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe
    · simp only [h, ite_true]
      obtain ⟨j₀, hj₀, hgood₀⟩ := h
      rw [Finset.sum_eq_single j₀]
      · simp [hgood₀]
      · intro j _ hjne
        have hnot : ¬ GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := fun hg =>
          hjne (torusWitness_unique hL hd T₀ A₀ φ₀ hφ₀T ωe hg.1 hgood₀.1)
        simp [hnot]
      · intro hnot; exact absurd hj₀ hnot
    · simp only [h, ite_false]
      symm; apply Finset.sum_eq_zero; intro j hj
      have hnot : ¬ GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := fun hg => h ⟨j, hj, hg⟩
      simp [hnot]
  rw [hsum_j]; unfold refGoodMass
  apply Finset.sum_congr rfl; intro j hj
  have hj_pos : ∀ a : ↥A₀, 1 ≤ j a := fun a => ((mem_lapTuples.mp hj).1 a).1
  exact edgeProb_GoodRealAt_eq_refMass_GoodSysAt hL hd hN β hr1 h2rh T₀ A₀ φ₀ j hj_pos

/-- Master decomposition inequality comparing `torusPrescribedTrunc` to `∑ j, refMatchMassAt j`. -/
theorem abs_torusPrescribedTrunc_sub_refMatchMass_le {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (hφ₀T : ∀ a ∈ A₀, φ₀ a ∈ T₀) (N_ent : ℕ) :
    |edgeProb (L := L) (N := N) (hd := hd) β (torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent) -
      ∑ j ∈ lapTuples A₀ N_ent, refMatchMassAt hL hd hN β r_h hr1 (by omega) A₀ φ₀ j| ≤
    edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
      torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe ∧
        ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) +
    ∑ j ∈ lapTuples A₀ N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0 := by
  have hreal_diff : edgeProb (L := L) (N := N) (hd := hd) β (torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent) -
      edgeProb (L := L) (N := N) (hd := hd) β (GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent) =
      edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe ∧
          ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) := by
    unfold edgeProb; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ωe _
    by_cases hg : GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe
    · have ht : torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe := by
        obtain ⟨j, hj, hgood⟩ := hg; exact ⟨j, hj, hgood.1⟩
      simp [hg, ht]
    · by_cases ht : torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe <;> simp [hg, ht]
  have href_diff : (∑ j ∈ lapTuples A₀ N_ent, refMatchMassAt hL hd hN β r_h hr1 (by omega) A₀ φ₀ j) -
      refGoodMass hL hd hN β r_h hr1 h2rh T₀ A₀ φ₀ N_ent =
      ∑ j ∈ lapTuples A₀ N_ent,
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
              ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0 := by
    unfold refMatchMassAt refGoodMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ωL _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ωR _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro B _
    by_cases hg : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B
    · simp [hg, hg.1]
    · by_cases hm : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B <;> simp [hg, hm]
  have hnn1 : 0 ≤ edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
      torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe ∧
        ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) :=
    edgeProb_nonneg hβ hN _
  have hnn2 : 0 ≤ ∑ j ∈ lapTuples A₀ N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
            (midBitMass_nonneg hβ hN _ _ _ _)
        · exact le_rfl))))
  have hcy := edgeProb_GoodReal_eq_refGoodMass hL hd hN β hr1 h2rh T₀ A₀ φ₀ hφ₀T N_ent
  exact abs_le.mpr ⟨by linarith only [hreal_diff, href_diff, hcy, hnn1, hnn2],
    by linarith only [hreal_diff, href_diff, hcy, hnn1, hnn2]⟩


/-- Sum of `∏ a, (j a * β)^(-s)` over `lapTuples A N_ent` is bounded by `Z^m * β^(-|A|*s)`. -/
lemma sum_lapTuples_rpow_le {α : Type*} [DecidableEq α] {d m : ℕ} (hd3 : 3 ≤ d)
    {β : ℝ} (hβ : 0 < β) (A : Finset α) (hAm : A.card ≤ m) (N_ent : ℕ) :
    let s : ℝ := (d : ℝ) / 2
    let Z : ℝ := max 1 (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s))
    ∑ j ∈ lapTuples A N_ent, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) ≤
      Z ^ m * β ^ (-((A.card : ℝ) * s)) := by
  intro s Z
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hZ_ge : (∑' k : ℕ, ((k : ℝ) + 1) ^ (-s)) ≤ Z := le_max_right _ _
  let P_all : Finset (↥A → ℕ) := Fintype.piFinset (fun _ : ↥A => Finset.Icc 1 N_ent)
  have hsub : lapTuples A N_ent ⊆ P_all := fun j hj =>
    Fintype.mem_piFinset.mpr (fun a => Finset.mem_Icc.mpr ((mem_lapTuples.mp hj).1 a))
  have hle1 : ∑ j ∈ lapTuples A N_ent, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) ≤
      ∑ j ∈ P_all, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Finset.prod_nonneg (fun a _ => Real.rpow_nonneg (by positivity) _))
  have hexpand : ∑ j ∈ P_all, (∏ a : ↥A, ((j a : ℝ) * β) ^ (-s)) =
      ∏ _a : ↥A, ∑ k ∈ Finset.Icc 1 N_ent, ((k : ℝ) * β) ^ (-s) := by
    dsimp only [P_all]
    exact (Finset.prod_univ_sum (t := fun _ : ↥A => Finset.Icc 1 N_ent)
      (f := fun _ k => ((k : ℝ) * β) ^ (-s))).symm
  have hone_sum : ∑ k ∈ Finset.Icc 1 N_ent, ((k : ℝ) * β) ^ (-s) ≤ Z * β ^ (-s) := by
    have hhs : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
    have hbij : ∑ k ∈ Finset.Icc 1 N_ent, ((k : ℝ) * β) ^ (-s) =
        β ^ (-s) * ∑ i ∈ Finset.range N_ent, ((i : ℝ) + 1) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_range.mpr (by have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2; omega))
        (fun a ha b hb h => by have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega)
        (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        (fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            rw [Nat.cast_sub hk1]; push_cast; ring
          rw [hcast, Real.mul_rpow (Nat.cast_nonneg k) hβ.le, mul_comm])
    rw [hbij]
    have hfin_le : ∑ i ∈ Finset.range N_ent, ((i : ℝ) + 1) ^ (-s) ≤ ∑' i : ℕ, ((i : ℝ) + 1) ^ (-s) :=
      hhs.sum_le_tsum (Finset.range N_ent) (fun _ _ => Real.rpow_nonneg (by positivity) _)
    calc β ^ (-s) * ∑ i ∈ Finset.range N_ent, ((i : ℝ) + 1) ^ (-s)
        ≤ β ^ (-s) * Z := mul_le_mul_of_nonneg_left (hfin_le.trans hZ_ge) (Real.rpow_nonneg hβ.le _)
      _ = Z * β ^ (-s) := mul_comm _ _
  refine hle1.trans ?_
  rw [hexpand, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc (∑ k ∈ Finset.Icc 1 N_ent, ((k : ℝ) * β) ^ (-s)) ^ A.card
      ≤ (Z * β ^ (-s)) ^ A.card :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)) hone_sum _
    _ = Z ^ A.card * β ^ (-((A.card : ℝ) * s)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hβ.le]; congr 2; ring
    _ ≤ Z ^ m * β ^ (-((A.card : ℝ) * s)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 hAm) (Real.rpow_nonneg hβ.le _)


end
end TothJBE
