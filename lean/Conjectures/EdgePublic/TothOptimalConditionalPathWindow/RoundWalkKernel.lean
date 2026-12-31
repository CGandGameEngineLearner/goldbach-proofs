import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LocalDensityD7
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit

/-!
# Section 16.7.1 Discrete Round-Walk Martingale & Unified Forward/Backward Layer Schedule

Sets up the discrete round-by-round stopped walk `roundWalkPos` on `Tor d L` for fixed
exposure `ω`, unified across forward (`dir = false`) and backward (`dir = true`) directions:
1. Elementary analytic inequalities (`exp_sub_one_sub_le`, `finite_Lp_minkowski`,
   `pow_le_factorial_mul_exp_symm`) and exact `liftT` step identities.
2. Unified layer schedule `layDir` / `holeLayerDir` and round-matching bijection `roundMatchEquivDir`.
3. Product Bernoulli measure `wRound` / `wWalk` on `Fin R → (Fin (2 * d) → Bool)` with
   split-last and initial segment/suffix splitting identities.
4. Exact comparison between `roundWalkPos` and `extSegBoxSeq` (both lower bound on `boxT x₀ A`
   and alive upper bound on `boxT x₀ (A + 2 * d)`).
5. Single-round drift & exponential MGF bounds (Cases 1–3) and the global martingale `L^P` bound
   `martingale_Lp_le` (`≤ C_P (1 + √(R * β / N))`).
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 1: Elementary Analytic Inequalities & `liftT` Step Identities -/

/-- Elementary quadratic bound `exp(u) ≤ 1 + u + (e^4 / 2) * u^2` for all `u ≤ 4`. -/
lemma exp_sub_one_sub_le {u : ℝ} (hu : u ≤ 4) :
    Real.exp u ≤ 1 + u + (Real.exp 4 / 2) * u ^ 2 := by
  let f : ℝ → ℝ := fun t => (Real.exp 4 / 2) * t ^ 2 + 1 + t - Real.exp t
  let f' : ℝ → ℝ := fun t => Real.exp 4 * t + 1 - Real.exp t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => (Real.exp 4 / 2) * x ^ 2) ((Real.exp 4 / 2) * (2 * t)) t := by
      simpa [pow_one] using ((hasDerivAt_pow 2 t).const_mul (Real.exp 4 / 2))
    have h2 : HasDerivAt (fun x : ℝ => (Real.exp 4 / 2) * x ^ 2 + 1 + x)
        ((Real.exp 4 / 2) * (2 * t) + 0 + 1) t :=
      (h1.add (hasDerivAt_const t (1 : ℝ))).add (hasDerivAt_id t)
    convert h2.sub (Real.hasDerivAt_exp t) using 1
    dsimp only [f']; ring
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (Real.exp 4 - Real.exp t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp 4 * x + 1) (Real.exp 4 * 1 + 0) t :=
      ((hasDerivAt_id t).const_mul (Real.exp 4)).add (hasDerivAt_const t (1 : ℝ))
    convert h1.sub (Real.hasDerivAt_exp t) using 1; ring
  have hf'_mono : MonotoneOn f' (Set.Iic 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 4)
    · exact fun t _ => (hf'_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf'_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf'_deriv t).deriv]
      have ht4 : t ≤ 4 := interior_subset ht
      linarith [Real.exp_le_exp.mpr ht4]
  have hf'0 : f' 0 = 0 := by simp [f']
  have hf0 : f 0 = 0 := by simp [f]
  have hnn : 0 ≤ f u := by
    rcases le_total 0 u with hu0 | hu0
    · have hmono : MonotoneOn f (Set.Icc 0 4) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 4)
        · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hf_deriv t).deriv]
          have hmem : t ∈ Set.Icc (0 : ℝ) 4 := interior_subset ht
          have := hf'_mono (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 4))
            (Set.mem_Iic.mpr hmem.2) hmem.1
          linarith [hf'0]
      have := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
      linarith [hf0]
    · have hanti : AntitoneOn f (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hf_deriv t).deriv]
          have ht0 : t ≤ 0 := interior_subset ht
          have := hf'_mono (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 4)) ht0
          linarith [hf'0]
      have := hanti (Set.mem_Iic.mpr hu0) (Set.mem_Iic.mpr le_rfl) hu0
      linarith [hf0]
  dsimp only [f] at hnn; linarith

/-- Finite weighted `L^P` Minkowski inequality on any `Fintype Ω`. -/
lemma finite_Lp_minkowski {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) {p : ℕ} (hp : 1 ≤ p) :
    (∑ ω, w ω * (f ω + g ω) ^ p) ^ (1 / (p : ℝ)) ≤
      (∑ ω, w ω * f ω ^ p) ^ (1 / (p : ℝ)) + (∑ ω, w ω * g ω ^ p) ^ (1 / (p : ℝ)) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hrew : ∀ h : Ω → ℝ, (∀ ω, 0 ≤ h ω) →
      ∑ ω : Ω, w ω * h ω ^ p = ∑ ω : Ω, (w ω ^ (1 / (p : ℝ)) * h ω) ^ (p : ℝ) := by
    intro h hh
    apply Finset.sum_congr rfl; intro ω _
    rw [Real.mul_rpow (Real.rpow_nonneg (hw ω) _) (hh ω), ← Real.rpow_mul (hw ω),
      one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_natCast]
  rw [hrew (fun ω => f ω + g ω) (fun ω => add_nonneg (hf ω) (hg ω)), hrew f hf, hrew g hg]
  have hadd : (fun ω : Ω => (w ω ^ (1 / (p : ℝ)) * (f ω + g ω)) ^ (p : ℝ)) =
      fun ω => (w ω ^ (1 / (p : ℝ)) * f ω + w ω ^ (1 / (p : ℝ)) * g ω) ^ (p : ℝ) := by
    funext ω; rw [mul_add]
  rw [hadd]
  exact Real.Lp_add_le_of_nonneg (s := Finset.univ) hpR
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hw ω) _) (hf ω))
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (hw ω) _) (hg ω))

/-- Power-to-exponential bound `(θ * |x|)^p ≤ p! * (exp(θ x) + exp(-θ x))` for `θ > 0`. -/
lemma pow_le_factorial_mul_exp_symm (p : ℕ) {θ x : ℝ} (hθ : 0 < θ) :
    (θ * |x|) ^ p ≤ (p.factorial : ℝ) * (Real.exp (θ * x) + Real.exp (-(θ * x))) := by
  have h1 := Real.pow_div_factorial_le_exp (θ * |x|) (mul_nonneg hθ.le (abs_nonneg x)) p
  have h2 : (θ * |x|) ^ p ≤ (p.factorial : ℝ) * Real.exp (θ * |x|) := by
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have := (div_le_iff₀ hfac).mp h1
    linarith
  have h3 : Real.exp (θ * |x|) ≤ Real.exp (θ * x) + Real.exp (-(θ * x)) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(θ * x))]
    · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (θ * x)]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

/-- Exact `liftT` behavior under `prevT` inside the half-torus. -/
lemma liftT_prevT {d L : ℕ} [NeZero L] {x₀ : Fin d → ℤ} {v : Tor d L} {i : Fin d}
    (h : rhoT v (redT x₀) + 2 < (L : ℝ) / 2) :
    liftT x₀ (prevT v i) = Function.update (liftT x₀ v) i (liftT x₀ v i - 1) := by
  have hprev : rhoT (prevT v i) (redT x₀) + 1 < (L : ℝ) / 2 := by
    have h1 := rhoT_tri (prevT v i) v (redT x₀)
    have h2 := rhoT_prevT_le_one v i
    linarith
  have hstep := liftT_stepT (x₀ := x₀) (v := prevT v i) (i := i) hprev
  rw [stepT_prevT] at hstep
  funext j
  by_cases hj : j = i
  · subst hj
    have hv := congrFun hstep j
    simp only [Function.update_self] at hv ⊢
    omega
  · have hv := congrFun hstep j
    simp only [Function.update_of_ne hj] at hv ⊢
    exact hv.symm

/-- Exact coordinate displacement of `liftT x₀ (mate m v) - liftT x₀ v` inside the half-torus. -/
lemma liftT_mate_sub {d L : ℕ} [NeZero L] {x₀ : Fin d → ℤ} {v : Tor d L}
    (m : Fin (2 * d)) (h : rhoT v (redT x₀) + 2 < (L : ℝ) / 2) (i : Fin d) :
    liftT x₀ (mate m v) i - liftT x₀ v i =
      if i = mdir m then (if isAnchor m v then 1 else -1) else 0 := by
  unfold mate
  by_cases ha : isAnchor m v
  · rw [if_pos ha, if_pos ha, liftT_stepT (by linarith)]
    by_cases hi : i = mdir m
    · subst hi; simp
    · simp [hi]
  · rw [if_neg ha, if_neg ha, liftT_prevT h]
    by_cases hi : i = mdir m
    · subst hi; simp
    · simp [hi]

/-! ## Section 2: Unified Forward/Backward Layer Schedule & Product Bernoulli Space -/

/-- Backward cyclic layer `k` steps before `s`. -/
def cycLayerBack {d N : ℕ} (s : Fin (numLayers d N)) (k : ℕ) : Fin (numLayers d N) :=
  ⟨(s.val + numLayers d N - k % numLayers d N) % numLayers d N,
    Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

lemma cycLayerBack_zero {d N : ℕ} (s : Fin (numLayers d N)) : cycLayerBack s 0 = s := by
  apply Fin.ext
  have hS : 0 < numLayers d N := Nat.zero_lt_of_lt s.isLt
  simp [cycLayerBack, Nat.mod_eq_of_lt s.isLt]

lemma nextLayer_cycLayerBack_succ {d N : ℕ} (s : Fin (numLayers d N)) (k : ℕ) :
    nextLayer (cycLayerBack s (k + 1)) = cycLayerBack s k := by
  apply Fin.ext
  let S := numLayers d N
  have hS : 0 < S := Nat.zero_lt_of_lt s.isLt
  have hs : s.val < S := s.isLt
  unfold nextLayer cycLayerBack
  dsimp only
  let a := (s.val + S - (k + 1) % S) % S
  have ha : a < S := Nat.mod_lt _ hS
  have hnext : (if h : a + 1 < S then (⟨a + 1, h⟩ : Fin S) else ⟨0, hS⟩).val = (a + 1) % S := by
    split_ifs with hlt
    · exact (Nat.mod_eq_of_lt hlt).symm
    · have : a + 1 = S := by omega
      rw [this, Nat.mod_self]
  change (if h : a + 1 < S then (⟨a + 1, h⟩ : Fin S) else ⟨0, hS⟩).val = (s.val + S - k % S) % S
  rw [hnext]
  have hmod1 : (a + 1) % S = (s.val + S - (k + 1) % S + 1) % S := by
    dsimp only [a]; rw [Nat.mod_add_mod]
  rw [hmod1]
  have hkm : k % S < S := Nat.mod_lt _ hS
  by_cases hlt : k % S + 1 < S
  · have hk1 : (k + 1) % S = k % S + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < S by omega), Nat.mod_eq_of_lt hlt]
    rw [hk1]
    have heq : s.val + S - (k % S + 1) + 1 = s.val + S - k % S := by omega
    rw [heq]
  · have hkeq : k % S + 1 = S := by omega
    have hk1 : (k + 1) % S = 0 := by
      have : (k + 1) % S = (k % S + 1) % S := (Nat.mod_add_mod k S 1).symm
      rw [this, hkeq, Nat.mod_self]
    rw [hk1, Nat.sub_zero]
    have heq1 : s.val + S - k % S = s.val + 1 := by omega
    rw [heq1, show s.val + S + 1 = (s.val + 1) + S by omega, Nat.add_mod_right]

lemma cycLayer_sub_eq_cycLayerBack {d N : ℕ} (s : Fin (numLayers d N)) {K k : ℕ} (hk : k < K) :
    cycLayer s (K - 1 - k) = cycLayerBack (cycLayer s K) (k + 1) := by
  apply Fin.ext
  let S := numLayers d N
  have hS : 0 < S := Nat.zero_lt_of_lt s.isLt
  simp only [cycLayer, cycLayerBack]
  have h1 : (s.val + K) % S + S - (k + 1) % S ≡ (s.val + K) + S - (k + 1) % S [MOD S] := by
    have hm : (s.val + K) % S ≡ s.val + K [MOD S] := Nat.mod_modEq _ _
    have hlt : (k + 1) % S ≤ S := (Nat.mod_lt _ hS).le
    rw [show (s.val + K) % S + S - (k + 1) % S = (s.val + K) % S + (S - (k + 1) % S) by omega,
        show (s.val + K) + S - (k + 1) % S = (s.val + K) + (S - (k + 1) % S) by omega]
    exact hm.add_right _
  have h2 : (s.val + (K - 1 - k)) + (k + 1) = s.val + K := by omega
  have h3 : (s.val + (K - 1 - k)) + ((k + 1) % S) ≡ (s.val + K) [MOD S] := by
    have hm : (k + 1) % S ≡ k + 1 [MOD S] := Nat.mod_modEq _ _
    simpa [h2] using hm.add_left (s.val + (K - 1 - k))
  have h4 : (s.val + K) + S - (k + 1) % S + (k + 1) % S = s.val + K + S := by
    have := (Nat.mod_lt (k + 1) hS).le; omega
  have h5 : (s.val + (K - 1 - k)) + (k + 1) % S ≡ (s.val + K + S - (k + 1) % S) + (k + 1) % S [MOD S] := by
    rw [h4]; exact h3.trans (by rw [Nat.ModEq, Nat.add_mod_right])
  exact (Nat.ModEq.add_right_cancel' ((k + 1) % S) h5).trans h1.symm

/-- Unified layer schedule: forward (`dir = false`) or backward (`dir = true`). -/
def layDir {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) (k : ℕ) : Fin (numLayers d N) :=
  if dir then cycLayerBack s_start (k + 1) else cycLayer s_start k

/-- Layer at which the particle sits BEFORE step `k` (equals `layDir` for `dir = false` and
`nextLayer (layDir ...)` for `dir = true`). -/
def holeLayerDir {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) (k : ℕ) : Fin (numLayers d N) :=
  if dir then cycLayerBack s_start k else cycLayer s_start k

lemma layDir_shift_round {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) (r k : ℕ) :
    layDir dir s_start (2 * d * r + k) = layDir dir (holeLayerDir dir s_start (2 * d * r)) k := by
  cases dir
  · simp only [layDir, holeLayerDir, Bool.false_eq_true, ↓reduceIte]
    apply Fin.ext; simp only [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [layDir, holeLayerDir, ↓reduceIte]
    apply Fin.ext
    let S := numLayers d N
    have hS : 0 < S := Nat.zero_lt_of_lt s_start.isLt
    simp only [cycLayerBack]
    have h1 : (s_start.val + S - (2 * d * r) % S) % S + S - (k + 1) % S ≡
        s_start.val + S - (2 * d * r) % S + (S - (k + 1) % S) [MOD S] := by
      have hm := Nat.mod_modEq (s_start.val + S - (2 * d * r) % S) S
      have hlt := (Nat.mod_lt (k + 1) hS).le
      rw [show (s_start.val + S - (2 * d * r) % S) % S + S - (k + 1) % S =
            (s_start.val + S - (2 * d * r) % S) % S + (S - (k + 1) % S) by omega]
      exact hm.add_right _
    have h2 : s_start.val + S - (2 * d * r + (k + 1)) % S + ((2 * d * r) % S + (k + 1) % S) ≡
        s_start.val + S - (2 * d * r) % S + (S - (k + 1) % S) + ((2 * d * r) % S + (k + 1) % S) [MOD S] := by
      have ha := (Nat.mod_lt (2 * d * r) hS).le
      have hb := (Nat.mod_lt (k + 1) hS).le
      have hc := (Nat.mod_lt (2 * d * r + (k + 1)) hS).le
      have hrhs : s_start.val + S - (2 * d * r) % S + (S - (k + 1) % S) + ((2 * d * r) % S + (k + 1) % S) =
          s_start.val + 2 * S := by omega
      rw [hrhs]
      have hmod_sum : (2 * d * r) % S + (k + 1) % S ≡ (2 * d * r + (k + 1)) % S [MOD S] := by
        rw [Nat.ModEq, ← Nat.add_mod, Nat.mod_mod]
      have hlhs := hmod_sum.add_left (s_start.val + S - (2 * d * r + (k + 1)) % S)
      rw [show s_start.val + S - (2 * d * r + (k + 1)) % S + (2 * d * r + (k + 1)) % S =
            s_start.val + S by omega] at hlhs
      exact hlhs.trans (by
        rw [Nat.ModEq, show s_start.val + 2 * S = (s_start.val + S) + S by omega]
        exact (Nat.add_mod_right (s_start.val + S) S).symm)
    have h3 := Nat.ModEq.add_right_cancel' ((2 * d * r) % S + (k + 1) % S) h2
    have h4 : 2 * d * r + k + 1 = 2 * d * r + (k + 1) := by omega
    rw [h4]; exact h3.trans h1.symm

/-- Open-pair invariance across a layer: both endpoints are unblocked at `s` iff both are unblocked at `nextLayer s`. -/
lemma openPair_iff_nextLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s : Fin (numLayers d N)) (x : Tor d L) :
    let P := softPins d L N ∪ testPins s₀ T₀
    (x ∉ blockedAtLayer hL hd hN P s ω ∧ mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω) ↔
    (x ∉ blockedAtLayer hL hd hN P (nextLayer s) ω ∧
      mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P (nextLayer s) ω) := by
  intro P
  have h1 := layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω s x
  have h2 := layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω s (mate (layerM hd s) x)
  rw [layerPerm_apply_eq] at h1 h2; rw [edgeSwOf_mate, mate_invol hL] at h2
  by_cases hsw : ω (Sum.inl (edgeSwOf hL hd s x)) = true
  · simp only [hsw, ↓reduceIte] at h1 h2
    tauto
  · simp only [hsw, ↓reduceIte] at h1 h2
    tauto

/-- In either direction `dir`, the `2 * d` layers of round `r` visit every matching in `Fin (2 * d)` once. -/
def roundMatchEquivDir {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (dir : Bool) (s_start : Fin (numLayers d N)) (r : ℕ) : Fin (2 * d) ≃ Fin (2 * d) :=
  match dir with
  | false =>
    { toFun := fun j => layerM hd (layDir false s_start (2 * d * r + j.val))
      invFun := (roundLayerEquiv hd hN (cycLayer s_start (2 * d * r))).symm
      left_inv := fun j => by
        dsimp only
        have heq : layDir false s_start (2 * d * r + j.val) =
            cycLayer (cycLayer s_start (2 * d * r)) j.val := by
          apply Fin.ext; simp [layDir, cycLayer, Nat.mod_add_mod, Nat.add_assoc]
        rw [heq]
        exact (roundLayerEquiv hd hN (cycLayer s_start (2 * d * r))).left_inv j
      right_inv := fun m => by
        dsimp only
        have heq : layDir false s_start (2 * d * r + ((roundLayerEquiv hd hN (cycLayer s_start (2 * d * r))).symm m).val) =
            cycLayer (cycLayer s_start (2 * d * r)) ((roundLayerEquiv hd hN (cycLayer s_start (2 * d * r))).symm m).val := by
          apply Fin.ext; simp [layDir, cycLayer, Nat.mod_add_mod, Nat.add_assoc]
        rw [heq]
        exact (roundLayerEquiv hd hN (cycLayer s_start (2 * d * r))).right_inv m }
  | true =>
    let revFin : Fin (2 * d) ≃ Fin (2 * d) :=
      { toFun := fun j => ⟨2 * d - 1 - j.val, by omega⟩
        invFun := fun j => ⟨2 * d - 1 - j.val, by omega⟩
        left_inv := fun j => Fin.ext (by dsimp; omega)
        right_inv := fun j => Fin.ext (by dsimp; omega) }
    let s_base := cycLayerBack s_start (2 * d * (r + 1))
    { toFun := fun j => layerM hd (layDir true s_start (2 * d * r + j.val))
      invFun := fun m => revFin ((roundLayerEquiv hd hN s_base).symm m)
      left_inv := fun j => by
        have heq : layDir true s_start (2 * d * r + j.val) = cycLayer s_base (revFin j).val := by
          have hstep : cycLayer s_base (2 * d) = cycLayerBack s_start (2 * d * r) := by
            have hiter : ∀ t : ℕ, cycLayer (cycLayerBack s_start (2 * d * r + t)) t = cycLayerBack s_start (2 * d * r) := by
              intro t
              induction t with
              | zero => simp [cycLayer_zero]
              | succ t ih =>
                have h1 : cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) (t + 1) =
                    cycLayer (nextLayer (cycLayerBack s_start (2 * d * r + t + 1))) t := by
                  have hnext : cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) 1 =
                      nextLayer (cycLayerBack s_start (2 * d * r + t + 1)) := by
                    rw [show 2 * d * r + (t + 1) = 2 * d * r + t + 1 by omega]
                    exact (cycLayer_succ _ 0).trans (by rw [cycLayer_zero])
                  have hadd := show cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) (1 + t) =
                      cycLayer (cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) 1) t by
                    apply Fin.ext; simp [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
                  rw [Nat.add_comm 1 t] at hadd
                  rw [hadd, hnext]
                rw [h1, nextLayer_cycLayerBack_succ, ih]
            simpa [s_base, Nat.mul_add] using hiter (2 * d)
          have hsub := cycLayer_sub_eq_cycLayerBack s_base (K := 2 * d) (k := j.val) j.isLt
          rw [hstep] at hsub
          have hsh := layDir_shift_round true s_start r j.val
          simp only [layDir, holeLayerDir, ↓reduceIte] at hsh ⊢
          dsimp only [revFin]
          rw [hsh, ← hsub]; rfl
        dsimp only
        rw [heq]
        change revFin ((roundLayerEquiv hd hN s_base).symm ((roundLayerEquiv hd hN s_base) (revFin j))) = j
        exact (congrArg revFin ((roundLayerEquiv hd hN s_base).symm_apply_apply (revFin j))).trans (revFin.left_inv j)
      right_inv := fun m => by
        let j := revFin ((roundLayerEquiv hd hN s_base).symm m)
        have heq : layDir true s_start (2 * d * r + j.val) = cycLayer s_base (revFin j).val := by
          have hstep : cycLayer s_base (2 * d) = cycLayerBack s_start (2 * d * r) := by
            have hiter : ∀ t : ℕ, cycLayer (cycLayerBack s_start (2 * d * r + t)) t = cycLayerBack s_start (2 * d * r) := by
              intro t
              induction t with
              | zero => simp [cycLayer_zero]
              | succ t ih =>
                have h1 : cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) (t + 1) =
                    cycLayer (nextLayer (cycLayerBack s_start (2 * d * r + t + 1))) t := by
                  have hnext : cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) 1 =
                      nextLayer (cycLayerBack s_start (2 * d * r + t + 1)) := by
                    rw [show 2 * d * r + (t + 1) = 2 * d * r + t + 1 by omega]
                    exact (cycLayer_succ _ 0).trans (by rw [cycLayer_zero])
                  have hadd := show cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) (1 + t) =
                      cycLayer (cycLayer (cycLayerBack s_start (2 * d * r + (t + 1))) 1) t by
                    apply Fin.ext; simp [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
                  rw [Nat.add_comm 1 t] at hadd
                  rw [hadd, hnext]
                rw [h1, nextLayer_cycLayerBack_succ, ih]
            simpa [s_base, Nat.mul_add] using hiter (2 * d)
          have hsub := cycLayer_sub_eq_cycLayerBack s_base (K := 2 * d) (k := j.val) j.isLt
          rw [hstep] at hsub
          have hsh := layDir_shift_round true s_start r j.val
          simp only [layDir, holeLayerDir, ↓reduceIte] at hsh ⊢
          dsimp only [revFin]
          rw [hsh, ← hsub]; rfl
        change layerM hd (layDir true s_start (2 * d * r + j.val)) = m
        rw [heq]
        have hinv : revFin j = (roundLayerEquiv hd hN s_base).symm m := revFin.right_inv _
        rw [hinv]
        exact (roundLayerEquiv hd hN s_base).right_inv m }

/-- Bitstring of Bernoulli choices for a single round of `2 * d` layers. -/
abbrev BitRound (d : ℕ) := Fin (2 * d) → Bool

/-- Bitstring of Bernoulli choices for `R` rounds. -/
abbrev BitWalk (d R : ℕ) := Fin R → BitRound d

/-- Single-round Bernoulli product weight. -/
def wRound {d : ℕ} (p : ℝ) (b : BitRound d) : ℝ :=
  ∏ j : Fin (2 * d), if b j then p else 1 - p

/-- `R`-round Bernoulli product weight. -/
def wWalk {d : ℕ} (p : ℝ) (R : ℕ) (ξ : BitWalk d R) : ℝ :=
  ∏ r : Fin R, wRound p (ξ r)

lemma wRound_nonneg {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : BitRound d) :
    0 ≤ wRound p b :=
  Finset.prod_nonneg (fun j _ => by split_ifs <;> linarith)

lemma wRound_sum_eq_one {d : ℕ} (p : ℝ) : ∑ b : BitRound d, wRound p b = 1 := by
  change (∑ b : Fin (2 * d) → Bool, ∏ j : Fin (2 * d), if b j = true then p else 1 - p) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin (2 * d)) (x : Bool) => if x = true then p else 1 - p)]
  have h1 : ∀ _j : Fin (2 * d), (∑ x : Bool, if x = true then p else 1 - p) = 1 := fun _ => by simp
  simp [h1]

lemma wWalk_nonneg {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) (ξ : BitWalk d R) :
    0 ≤ wWalk p R ξ :=
  Finset.prod_nonneg (fun r _ => wRound_nonneg hp0 hp1 (ξ r))

lemma wWalk_sum_eq_one {d : ℕ} (p : ℝ) (R : ℕ) : ∑ ξ : BitWalk d R, wWalk p R ξ = 1 := by
  change (∑ ξ : Fin R → BitRound d, ∏ r : Fin R, wRound p (ξ r)) = 1
  rw [← Fintype.prod_sum]
  simp [wRound_sum_eq_one]

/-- Split-last factorization for sums over `BitWalk d (R + 1)`. -/
lemma sum_wWalk_succ_last {d : ℕ} (p : ℝ) (R : ℕ) (f : BitWalk d (R + 1) → ℝ) :
    ∑ ξ : BitWalk d (R + 1), wWalk p (R + 1) ξ * f ξ =
      ∑ ξ' : BitWalk d R, wWalk p R ξ' *
        ∑ b : BitRound d, wRound p b * f (Fin.snoc ξ' b) := by
  let e : (BitWalk d R × BitRound d) ≃ BitWalk d (R + 1) :=
    { toFun := fun q => Fin.snoc q.1 q.2
      invFun := fun ξ => (Fin.init ξ, ξ (Fin.last R))
      left_inv := fun ⟨ξ', b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun ξ => Fin.snoc_init_self ξ }
  rw [← Fintype.sum_equiv e (fun q => wWalk p (R + 1) (e q) * f (e q))
      (fun ξ => wWalk p (R + 1) ξ * f ξ) (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ξ' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  have hw : wWalk p (R + 1) (Fin.snoc ξ' b) = wWalk p R ξ' * wRound p b := by
    unfold wWalk
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hw]; ring

/-- Prefix/suffix factorization for sums over `BitWalk d (R₁ + R₂)`. -/
lemma sum_wWalk_append {d : ℕ} (p : ℝ) (R₁ R₂ : ℕ) (f : BitWalk d (R₁ + R₂) → ℝ) :
    ∑ ξ : BitWalk d (R₁ + R₂), wWalk p (R₁ + R₂) ξ * f ξ =
      ∑ ξ₁ : BitWalk d R₁, wWalk p R₁ ξ₁ *
        ∑ ξ₂ : BitWalk d R₂, wWalk p R₂ ξ₂ * f (Fin.append ξ₁ ξ₂) := by
  let e : (BitWalk d R₁ × BitWalk d R₂) ≃ BitWalk d (R₁ + R₂) :=
    { toFun := fun q => Fin.append q.1 q.2
      invFun := fun ξ => (fun i => ξ (Fin.castAdd R₂ i), fun j => ξ (Fin.natAdd R₁ j))
      left_inv := fun ⟨ξ₁, ξ₂⟩ => Prod.ext
        (funext fun i => Fin.append_left ξ₁ ξ₂ i) (funext fun j => Fin.append_right ξ₁ ξ₂ j)
      right_inv := fun ξ => by
        funext k
        dsimp only
        by_cases hk : k.val < R₁
        · have hk' : k = Fin.castAdd R₂ ⟨k.val, hk⟩ := Fin.ext rfl
          rw [hk', Fin.append_left]
        · have hk' : k = Fin.natAdd R₁ ⟨k.val - R₁, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk', Fin.append_right] }
  rw [← Fintype.sum_equiv e (fun q => wWalk p (R₁ + R₂) (e q) * f (e q))
      (fun ξ => wWalk p (R₁ + R₂) ξ * f ξ) (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ξ₁ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ξ₂ _
  have hw : wWalk p (R₁ + R₂) (Fin.append ξ₁ ξ₂) = wWalk p R₁ ξ₁ * wWalk p R₂ ξ₂ := by
    unfold wWalk
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hw]; ring

/-! ## Section 3: Stopped Round-Walk Markov Chain & Link to `extSegBoxSeq` -/

/-- Single-layer step of the exposed-environment random walk using fresh Bernoulli bit `bit`. -/
def stepOneLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (bit : Bool) (z : Tor d L) : Tor d L :=
  if z ∉ blockedAtLayer hL hd hN P s ω ∧ mate (layerM hd s) z ∉ blockedAtLayer hL hd hN P s ω then
    if bit then mate (layerM hd s) z else z
  else
    layerPerm hL hd ω s z

lemma rhoT_stepOneLayer_le_one {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (bit : Bool) (z : Tor d L) :
    rhoT (stepOneLayer hL hd hN P ω s bit z) z ≤ 1 := by
  unfold stepOneLayer
  split_ifs
  · exact rhoT_mate_le_one _ _
  · rw [rhoT_self]; exact zero_le_one
  · rw [layerPerm_apply_eq]; split_ifs
    · exact rhoT_mate_le_one _ _
    · rw [rhoT_self]; exact zero_le_one

/-- Unstopped `k`-layer iteration (`k ≤ 2 * d`) within round `r` using bitstring `b : BitRound d`. -/
def stepRoundLayers {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (b : BitRound d) (z : Tor d L) :
    (k : ℕ) → k ≤ 2 * d → Tor d L
  | 0, _ => z
  | k + 1, hk =>
    stepOneLayer hL hd hN P ω (lay (2 * d * r + k)) (b ⟨k, hk⟩)
      (stepRoundLayers hL hd hN P ω lay r b z k (by omega))

lemma rhoT_stepRoundLayers_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (b : BitRound d) (z : Tor d L)
    (k : ℕ) (hk : k ≤ 2 * d) :
    rhoT (stepRoundLayers hL hd hN P ω lay r b z k hk) z ≤ (k : ℝ) := by
  induction k with
  | zero => simp [stepRoundLayers, rhoT_self]
  | succ k ih =>
    dsimp only [stepRoundLayers]
    have h1 := rhoT_tri (stepOneLayer hL hd hN P ω (lay (2 * d * r + k)) (b ⟨k, hk⟩) (stepRoundLayers hL hd hN P ω lay r b z k (by omega))) (stepRoundLayers hL hd hN P ω lay r b z k (by omega)) z
    have h2 := rhoT_stepOneLayer_le_one hL hd hN P ω (lay (2 * d * r + k)) (b ⟨k, hk⟩)
      (stepRoundLayers hL hd hN P ω lay r b z k (by omega))
    have h3 := ih (by omega)
    push_cast; linarith

/-- Stopped single-round transition: stops if `z ∉ boxT x₀ A`, otherwise runs all `2 * d` layers of round `r`. -/
def stepRound {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (b : BitRound d) (z : Tor d L) : Tor d L :=
  if z ∈ boxT x₀ A then stepRoundLayers hL hd hN P ω lay r b z (2 * d) le_rfl else z

/-- Position of the stopped round-walk at round `m ≤ R` driven by `ξ : BitWalk d R`. -/
def roundWalkPos {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {R : ℕ} (ξ : BitWalk d R) (u : Tor d L) :
    (m : ℕ) → m ≤ R → Tor d L
  | 0, _ => u
  | m + 1, hm =>
    stepRound hL hd hN P ω x₀ A lay m (ξ ⟨m, hm⟩) (roundWalkPos hL hd hN P ω x₀ A lay ξ u m (by omega))

lemma roundWalkPos_snoc_cast {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {R : ℕ} (ξ' : BitWalk d R) (b : BitRound d) (u : Tor d L)
    (m : ℕ) (hm : m ≤ R) :
    roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u m (by omega) =
      roundWalkPos hL hd hN P ω x₀ A lay ξ' u m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [roundWalkPos]
    have hbit : Fin.snoc (α := fun _ => BitRound d) ξ' b ⟨m, Nat.lt_succ_of_lt hm⟩ = ξ' ⟨m, hm⟩ := by
      have hcast : (⟨m, Nat.lt_succ_of_lt hm⟩ : Fin (R + 1)) = Fin.castSucc ⟨m, hm⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    rw [hbit, ih (by omega)]

lemma roundWalkPos_append_left {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {R₁ R₂ : ℕ} (ξ₁ : BitWalk d R₁) (ξ₂ : BitWalk d R₂)
    (u : Tor d L) (m : ℕ) (hm : m ≤ R₁) :
    roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u m (by omega) =
      roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [roundWalkPos]
    have hbit : Fin.append ξ₁ ξ₂ ⟨m, by omega⟩ = ξ₁ ⟨m, hm⟩ := by
      have hcast : (⟨m, by omega⟩ : Fin (R₁ + R₂)) = Fin.castAdd R₂ ⟨m, hm⟩ := rfl
      rw [hcast, Fin.append_left]
    rw [hbit, ih (by omega)]

lemma roundWalkPos_append_right {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {R₁ R₂ : ℕ} (ξ₁ : BitWalk d R₁) (ξ₂ : BitWalk d R₂)
    (u : Tor d L) (m : ℕ) (hm : m ≤ R₂) :
    roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u (R₁ + m) (by omega) =
      roundWalkPos hL hd hN P ω x₀ A (fun k => lay (2 * d * R₁ + k)) ξ₂
        (roundWalkPos hL hd hN P ω x₀ A lay ξ₁ u R₁ le_rfl) m hm := by
  induction m with
  | zero =>
    simpa [roundWalkPos] using roundWalkPos_append_left hL hd hN P ω x₀ A lay ξ₁ ξ₂ u R₁ le_rfl
  | succ m ih =>
    have hstep : roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u (R₁ + (m + 1)) (by omega) =
        stepRound hL hd hN P ω x₀ A lay (R₁ + m) (Fin.append ξ₁ ξ₂ ⟨R₁ + m, Nat.add_lt_add_left hm R₁⟩)
          (roundWalkPos hL hd hN P ω x₀ A lay (Fin.append ξ₁ ξ₂) u (R₁ + m) (by omega)) := rfl
    rw [hstep, ih (by omega)]
    have hbit : Fin.append ξ₁ ξ₂ ⟨R₁ + m, Nat.add_lt_add_left hm R₁⟩ = ξ₂ ⟨m, hm⟩ := by
      have hcast : (⟨R₁ + m, Nat.add_lt_add_left hm R₁⟩ : Fin (R₁ + R₂)) = Fin.natAdd R₁ ⟨m, hm⟩ := rfl
      rw [hcast, Fin.append_right]
    rw [hbit]
    have hlay_eq : ∀ z, stepRound hL hd hN P ω x₀ A lay (R₁ + m) (ξ₂ ⟨m, hm⟩) z =
        stepRound hL hd hN P ω x₀ A (fun k => lay (2 * d * R₁ + k)) m (ξ₂ ⟨m, hm⟩) z := by
      intro z; unfold stepRound; split_ifs
      · have hgen : ∀ (k : ℕ) (hk : k ≤ 2 * d),
            stepRoundLayers hL hd hN P ω lay (R₁ + m) (ξ₂ ⟨m, hm⟩) z k hk =
            stepRoundLayers hL hd hN P ω (fun j => lay (2 * d * R₁ + j)) m (ξ₂ ⟨m, hm⟩) z k hk := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk; dsimp only [stepRoundLayers]
            rw [ihk (by omega), show 2 * d * (R₁ + m) + k = 2 * d * R₁ + (2 * d * m + k) by ring]
        exact hgen (2 * d) le_rfl
      · rfl
    exact hlay_eq _

/-- If `roundWalkPos` starts at a hole and stays alive, it remains at a hole at every round! -/
lemma roundWalkPos_hole_of_alive {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (dir : Bool) (s_start : Fin (numLayers d N))
    {R : ℕ} (ξ : BitWalk d R) {u : Tor d L}
    (hu : u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start 0) ω)
    (m : ℕ) (hm : m ≤ R)
    (halive : ∀ r (hr : r < m), roundWalkPos hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
      (layDir dir s_start) ξ u r (by omega) ∈ boxT x₀ A) :
    roundWalkPos hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A (layDir dir s_start) ξ u m hm ∉
      blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_start (2 * d * m)) ω := by
  set P := softPins d L N ∪ testPins s₀ T₀
  have hstep1 : ∀ (k : ℕ) (bit : Bool) (z : Tor d L),
      z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_start k) ω →
      stepOneLayer hL hd hN P ω (layDir dir s_start k) bit z ∉
        blockedAtLayer hL hd hN P (holeLayerDir dir s_start (k + 1)) ω := by
    intro k bit z hz
    unfold stepOneLayer
    cases dir
    · -- Forward: `layDir = cycLayer k`, `holeLayerDir k = cycLayer k`, `holeLayerDir (k+1) = nextLayer (cycLayer k)`
      have hnext : holeLayerDir false s_start (k + 1) = nextLayer (layDir false s_start k) := by
        simpa [holeLayerDir, layDir] using cycLayer_succ s_start k
      rw [hnext]
      split_ifs with hopen hbit
      · exact ((openPair_iff_nextLayer hL hd hN s₀ T₀ ω _ z).mp hopen).2
      · exact ((openPair_iff_nextLayer hL hd hN s₀ T₀ ω _ z).mp hopen).1
      · intro hmem
        exact hz ((layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω (layDir false s_start k) z).mp hmem)
    · -- Backward: `layDir = cycLayerBack (k+1)`, `holeLayerDir k = nextLayer (layDir k)`, `holeLayerDir (k+1) = layDir k`
      have hprev : holeLayerDir true s_start k = nextLayer (layDir true s_start k) := by
        simpa [holeLayerDir, layDir] using (nextLayer_cycLayerBack_succ s_start k).symm
      have hcur : holeLayerDir true s_start (k + 1) = layDir true s_start k := rfl
      rw [hcur]
      rw [hprev] at hz
      split_ifs with hopen hbit
      · exact hopen.2
      · exact hopen.1
      · intro hmem
        have h1 := (layerPerm_mem_blockedAtLayer hL hd hN s₀ T₀ ω (layDir true s_start k)
          (layerPerm hL hd ω (layDir true s_start k) z)).mpr hmem
        have hinvol : layerPerm hL hd ω (layDir true s_start k) (layerPerm hL hd ω (layDir true s_start k) z) = z := by
          rw [layerPerm_apply_eq, layerPerm_apply_eq]
          by_cases hsw : ω (Sum.inl (edgeSwOf hL hd (layDir true s_start k) z)) = true
          · simp [hsw, edgeSwOf_mate, mate_invol hL]
          · simp [hsw]
        rw [hinvol] at h1
        exact hz h1
  induction m with
  | zero => simpa [roundWalkPos] using hu
  | succ m ih =>
    have hprev_h := ih (by omega) (fun r hr => halive r (by omega))
    have hin : roundWalkPos hL hd hN P ω x₀ A (layDir dir s_start) ξ u m (by omega) ∈ boxT x₀ A :=
      halive m (Nat.lt_succ_self m)
    dsimp only [roundWalkPos, stepRound]
    rw [if_pos hin]
    have hlay : ∀ (k : ℕ) (hk : k ≤ 2 * d),
        stepRoundLayers hL hd hN P ω (layDir dir s_start) m (ξ ⟨m, hm⟩)
          (roundWalkPos hL hd hN P ω x₀ A (layDir dir s_start) ξ u m (by omega)) k hk ∉
          blockedAtLayer hL hd hN P (holeLayerDir dir s_start (2 * d * m + k)) ω := by
      intro k
      induction k with
      | zero => intro _; simpa [stepRoundLayers] using hprev_h
      | succ k ihk =>
        intro hk
        dsimp only [stepRoundLayers]
        exact hstep1 (2 * d * m + k) (ξ ⟨m, hm⟩ ⟨k, hk⟩) _ (ihk (by omega))
    simpa [Nat.mul_add] using hlay (2 * d) le_rfl

/-- Exact single-layer Bernoulli expectation representation of `extLayerMat`. -/
lemma extLayerMat_eq_bit_sum {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N))
    (y x : Tor d L) :
    extLayerMat hL hd hN β P ω s y x =
      ∑ bit : Bool, (if bit then pEdge β N else 1 - pEdge β N) *
        (if stepOneLayer hL hd hN P ω s bit x = y then 1 else 0) := by
  unfold extLayerMat stepOneLayer
  by_cases hopen : x ∉ blockedAtLayer hL hd hN P s ω ∧ mate (layerM hd s) x ∉ blockedAtLayer hL hd hN P s ω
  · simp only [hopen, and_self, not_false_eq_true, ↓reduceIte, Fintype.sum_bool]
    have hne : x ≠ mate (layerM hd s) x := (mate_ne hL (layerM hd s) x).symm
    by_cases hyx : y = x
    · subst hyx; simp [hne, hne.symm]
    · by_cases hym : y = mate (layerM hd s) x
      · subst hym; simp [hne, hne.symm]
      · simp [hyx, hym, Ne.symm hyx, Ne.symm hym]
  · simp only [hopen, ↓reduceIte, Fintype.sum_bool]
    by_cases hyl : y = layerPerm hL hd ω s x
    · subst hyl; simp
    · simp [hyl, Ne.symm hyl]

/-- Independence of coordinate `m` under the product Bernoulli weight `wRound p`. -/
lemma sum_wRound_indep_coord {d : ℕ} (p : ℝ) (m : Fin (2 * d))
    (f : BitRound d → ℝ) (hf : ∀ b bit, f (Function.update b m bit) = f b)
    (g : BitRound d → Bool → ℝ) (hg : ∀ b bit bit', g (Function.update b m bit) bit' = g b bit') :
    ∑ b : BitRound d, wRound p b * f b * g b (b m) =
      ∑ b : BitRound d, wRound p b * f b *
        (∑ bit : Bool, (if bit then p else 1 - p) * g b bit) := by
  let e : (Bool × ({j : Fin (2 * d) // j ≠ m} → Bool)) ≃ BitRound d :=
    (Equiv.piSplitAt m (fun _ : Fin (2 * d) => Bool)).symm
  have hw : ∀ (bit : Bool) (rest : {j : Fin (2 * d) // j ≠ m} → Bool),
      wRound p (e (bit, rest)) =
        (if bit then p else 1 - p) * ∏ j : {j : Fin (2 * d) // j ≠ m}, if rest j then p else 1 - p := by
    intro bit rest
    unfold wRound
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hm_val : e (bit, rest) m = bit := by simp [e]
    rw [hm_val]; congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) (fun j hj => ?_)
    have hne : j ≠ m := (Finset.mem_erase.mp hj).1
    have hv : e (bit, rest) j = rest ⟨j, hne⟩ := by simp [e, hne]
    rw [hv]
  have hupd : ∀ (bit bit' : Bool) (rest : {j : Fin (2 * d) // j ≠ m} → Bool),
      Function.update (e (bit, rest)) m bit' = e (bit', rest) := by
    intro bit bit' rest; funext j
    by_cases hj : j = m
    · subst hj; simp [e]
    · simp [e, hj]
  have hf_ind : ∀ (bit : Bool) (rest : {j : Fin (2 * d) // j ≠ m} → Bool),
      f (e (bit, rest)) = f (e (false, rest)) := fun bit rest => by
    rw [← hupd false bit rest, hf]
  have hg_ind : ∀ (bit bit' : Bool) (rest : {j : Fin (2 * d) // j ≠ m} → Bool),
      g (e (bit, rest)) bit' = g (e (false, rest)) bit' := fun bit bit' rest => by
    rw [← hupd false bit rest, hg]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), ← Fintype.sum_equiv e _ _ (fun _ => rfl),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro rest _
  have h1 : ∀ bit : Bool,
      wRound p (e (bit, rest)) * f (e (bit, rest)) * g (e (bit, rest)) (e (bit, rest) m) =
      (∏ j : {j : Fin (2 * d) // j ≠ m}, if rest j then p else 1 - p) * f (e (false, rest)) *
        ((if bit then p else 1 - p) * g (e (false, rest)) bit) := by
    intro bit
    have hm_val : e (bit, rest) m = bit := by simp [e]
    rw [hw, hf_ind, hm_val, hg_ind]; ring
  have h2 : ∀ bit₀ : Bool,
      wRound p (e (bit₀, rest)) * f (e (bit₀, rest)) *
        (∑ bit : Bool, (if bit then p else 1 - p) * g (e (bit₀, rest)) bit) =
      (if bit₀ then p else 1 - p) *
        ((∏ j : {j : Fin (2 * d) // j ≠ m}, if rest j then p else 1 - p) * f (e (false, rest)) *
          (∑ bit : Bool, (if bit then p else 1 - p) * g (e (false, rest)) bit)) := by
    intro bit₀
    rw [hw, hf_ind]
    have hsum : (∑ bit : Bool, (if bit then p else 1 - p) * g (e (bit₀, rest)) bit) =
        ∑ bit : Bool, (if bit then p else 1 - p) * g (e (false, rest)) bit :=
      Finset.sum_congr rfl (fun bit _ => by rw [hg_ind])
    rw [hsum]; ring
  simp_rw [h1, h2, ← Finset.mul_sum, ← Finset.sum_mul]
  have hbool : (∑ bit₀ : Bool, if bit₀ = true then p else 1 - p) = 1 := by simp
  rw [hbool, one_mul]

/-- `stepRoundLayers` up to `m` depends only on coordinates `< m`. -/
lemma stepRoundLayers_indep {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (lay : ℕ → Fin (numLayers d N)) (r : ℕ) (b : BitRound d) (z : Tor d L)
    (m : ℕ) (hm : m ≤ 2 * d) (idx : Fin (2 * d)) (hidx : m ≤ idx.val) (bit : Bool) :
    stepRoundLayers hL hd hN P ω lay r (Function.update b idx bit) z m hm =
      stepRoundLayers hL hd hN P ω lay r b z m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [stepRoundLayers]
    have hne : (⟨m, hm⟩ : Fin (2 * d)) ≠ idx := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, ih (by omega) (by omega)]

/-- Exact single-round link between `extSegBoxSeq` (`2 * d` layers) and `stepRoundLayers` for `x ∈ boxT x₀ A`. -/
lemma extSegBoxSeq_one_round_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (r : ℕ)
    {x : Tor d L} (hx : x ∈ boxT x₀ A) (y : Tor d L) :
    extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * r + k)) (2 * d) y x =
      ∑ b : BitRound d, wRound (pEdge β N) b *
        if (∀ k (hk : k ≤ 2 * d), stepRoundLayers hL hd hN P ω lay r b x k hk ∈ boxT x₀ A) ∧
            stepRoundLayers hL hd hN P ω lay r b x (2 * d) le_rfl = y then 1 else 0 := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ 2 * d) (y : Tor d L),
      extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * r + k)) m y x =
        ∑ b : BitRound d, wRound (pEdge β N) b *
          if (∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
              stepRoundLayers hL hd hN P ω lay r b x m hm = y then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro hm y
      have hconst : ∀ b : BitRound d,
          ((∀ k (hk : k ≤ 0), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
            stepRoundLayers hL hd hN P ω lay r b x 0 hm = y) ↔ x = y := by
        intro b; constructor
        · rintro ⟨_, h2⟩; exact h2
        · rintro rfl; exact ⟨fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact hx, rfl⟩
      simp_rw [hconst, ← Finset.sum_mul, wRound_sum_eq_one, one_mul]
      simp [extSegBoxSeq, Matrix.one_apply, eq_comm]
    | succ m ih =>
      intro hm y
      change (extLayerBox hL hd hN β P ω x₀ A (lay (2 * d * r + m)) *
          extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * r + k)) m) y x = _
      rw [Matrix.mul_apply]
      simp_rw [ih (by omega)]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ b : BitRound d,
          (∑ z : Tor d L,
            extLayerBox hL hd hN β P ω x₀ A (lay (2 * d * r + m)) y z *
              (wRound (pEdge β N) b *
                if (∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
                    stepRoundLayers hL hd hN P ω lay r b x m (by omega) = z then 1 else 0)) =
          wRound (pEdge β N) b *
            (if ∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A then 1 else 0) *
            (∑ bit : Bool, (if bit then pEdge β N else 1 - pEdge β N) *
              if y ∈ boxT x₀ A ∧
                  stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) bit
                    (stepRoundLayers hL hd hN P ω lay r b x m (by omega)) = y then 1 else 0) := by
        intro b
        set xm := stepRoundLayers hL hd hN P ω lay r b x m (by omega)
        by_cases hall : ∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A
        · have hxm_in : xm ∈ boxT x₀ A := hall m le_rfl
          have hpick : ∀ z : Tor d L,
              extLayerBox hL hd hN β P ω x₀ A (lay (2 * d * r + m)) y z *
                (wRound (pEdge β N) b * if (∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧ xm = z then 1 else 0) =
              if z = xm then wRound (pEdge β N) b * extLayerBox hL hd hN β P ω x₀ A (lay (2 * d * r + m)) y xm else 0 := by
            intro z; by_cases hz : z = xm
            · subst hz; rw [if_pos ⟨hall, rfl⟩, mul_one, if_pos rfl, mul_comm]
            · rw [if_neg (fun h => hz h.2.symm), mul_zero, mul_zero, if_neg hz]
          simp_rw [hpick]; rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [if_pos hall, mul_one]
          congr 1
          unfold extLayerBox
          by_cases hy : y ∈ boxT x₀ A
          · simp only [hy, hxm_in, and_self, ↓reduceIte, true_and]
            exact extLayerMat_eq_bit_sum hL hd hN β P ω (lay (2 * d * r + m)) y xm
          · simp [hy]
        · simp [hall]
      simp_rw [hinner]
      rw [← sum_wRound_indep_coord (pEdge β N) ⟨m, hm⟩
        (fun b => if ∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A then 1 else 0)
        (fun b bit => by
          congr 1; exact propext (forall_congr' fun k => forall_congr' fun hk => by
            rw [stepRoundLayers_indep hL hd hN P ω lay r b x k (by omega) ⟨m, hm⟩ (by dsimp; omega) bit]))
        (fun b bit => if y ∈ boxT x₀ A ∧
            stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) bit
              (stepRoundLayers hL hd hN P ω lay r b x m (by omega)) = y then 1 else 0)
        (fun b bit bit' => by
          rw [stepRoundLayers_indep hL hd hN P ω lay r b x m (by omega) ⟨m, hm⟩ (by dsimp; omega) bit])]
      apply Finset.sum_congr rfl; intro b _
      rw [mul_assoc]; congr 1
      have hiff : ((∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
          (y ∈ boxT x₀ A ∧
            stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) (b ⟨m, hm⟩)
              (stepRoundLayers hL hd hN P ω lay r b x m (by omega)) = y)) ↔
          ((∀ k (hk : k ≤ m + 1), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
            stepRoundLayers hL hd hN P ω lay r b x (m + 1) hm = y) := by
        constructor
        · rintro ⟨hall, hy, hstep⟩
          refine ⟨fun k hk => ?_, hstep⟩
          rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · dsimp only [stepRoundLayers]; rw [hstep]; exact hy
          · exact hall k (by omega)
        · rintro ⟨hall, hstep⟩
          exact ⟨fun k hk => hall k (by omega), hstep ▸ hall (m + 1) le_rfl, hstep⟩
      by_cases h1 : ∀ k (hk : k ≤ m), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A
      · by_cases h2 : y ∈ boxT x₀ A ∧
            stepOneLayer hL hd hN P ω (lay (2 * d * r + m)) (b ⟨m, hm⟩)
              (stepRoundLayers hL hd hN P ω lay r b x m (by omega)) = y
        · have h3 := hiff.mp ⟨h1, h2⟩
          rw [if_pos h1, if_pos h2, if_pos h3, mul_one]
        · have h3 : ¬ ((∀ k (hk : k ≤ m + 1), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
              stepRoundLayers hL hd hN P ω lay r b x (m + 1) hm = y) := fun hh => h2 (hiff.mpr hh).2
          rw [if_pos h1, if_neg h2, if_neg h3, mul_zero]
      · have h3 : ¬ ((∀ k (hk : k ≤ m + 1), stepRoundLayers hL hd hN P ω lay r b x k (by omega) ∈ boxT x₀ A) ∧
            stepRoundLayers hL hd hN P ω lay r b x (m + 1) hm = y) := fun hh => h1 (hiff.mpr hh).1
        rw [if_neg h1, if_neg h3, zero_mul]
  exact hgen (2 * d) le_rfl y

/-- Matrix splitting for `extSegBoxSeq`: `extSegBoxSeq lay (a + b) = extSegBoxSeq (lay ∘ (a + ·)) b * extSegBoxSeq lay a`. -/
lemma extSegBoxSeq_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (a b : ℕ) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay (a + b) =
      extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (a + k)) b *
      extSegBoxSeq hL hd hN β P ω x₀ A lay a := by
  induction b with
  | zero => simp [extSegBoxSeq]
  | succ b ih =>
    change extLayerBox hL hd hN β P ω x₀ A (lay (a + b)) * extSegBoxSeq hL hd hN β P ω x₀ A lay (a + b) =
      (extLayerBox hL hd hN β P ω x₀ A (lay (a + b)) *
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (a + k)) b) *
      extSegBoxSeq hL hd hN β P ω x₀ A lay a
    rw [ih, Matrix.mul_assoc]

/-- Nonnegativity of `extSegBoxSeq`. -/
lemma extSegBoxSeq_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (m : ℕ) (y x : Tor d L) :
    0 ≤ extSegBoxSeq hL hd hN β P ω x₀ A lay m y x := by
  induction m generalizing y with
  | zero => simp [extSegBoxSeq, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    change 0 ≤ (extLayerBox hL hd hN β P ω x₀ A (lay m) * extSegBoxSeq hL hd hN β P ω x₀ A lay m) y x
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg (fun z _ => mul_nonneg ?_ (ih z))
    unfold extLayerBox; split_ifs
    · exact extLayerMat_nonneg hL hd hN hβ P ω _ _ _
    · exact le_rfl

/-- Lower bound: `extSegBoxSeq` on `boxT x₀ A` is pointwise `≤` the `roundWalkPos` law! -/
lemma extSegBoxSeq_le_roundWalk_prob {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (R : ℕ)
    {u : Tor d L} (hu : u ∈ boxT x₀ A) (v : Tor d L) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) v u ≤
      ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
        if roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl = v then 1 else 0 := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  induction R generalizing v with
  | zero =>
    have hconst : ∀ ξ : BitWalk d 0,
        (roundWalkPos hL hd hN P ω x₀ A lay ξ u 0 le_rfl = v) ↔ u = v := fun _ => Iff.rfl
    simp_rw [hconst, ← Finset.sum_mul, wWalk_sum_eq_one, one_mul]
    simp [extSegBoxSeq, Matrix.one_apply, eq_comm]
  | succ R ih =>
    rw [show 2 * d * (R + 1) = 2 * d * R + 2 * d by ring, extSegBoxSeq_add, Matrix.mul_apply]
    have hsum_box : ∑ z : Tor d L,
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) v z *
          extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) z u =
        ∑ z ∈ boxT x₀ A,
          extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) v z *
            extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) z u := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      have hzero : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) v z = 0 := by
        have h2d_eq : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) =
            extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (1 + (2 * d - 1)) := by
          congr 1; omega
        rw [h2d_eq, extSegBoxSeq_add, Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro w _
        have h1 : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) 1 w z = 0 := by
          simp [extSegBoxSeq, extLayerBox, hz]
        rw [h1, mul_zero]
      rw [hzero, zero_mul]
    rw [hsum_box, sum_wWalk_succ_last]
    have hle1 : ∑ z ∈ boxT x₀ A,
        extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) v z *
          extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) z u ≤
        ∑ z ∈ boxT x₀ A,
          (∑ b : BitRound d, wRound (pEdge β N) b *
              if stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
          (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
              if roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0) := by
      apply Finset.sum_le_sum; intro z hz
      have hstep_le : extSegBoxSeq hL hd hN β P ω x₀ A (fun k => lay (2 * d * R + k)) (2 * d) v z ≤
          ∑ b : BitRound d, wRound (pEdge β N) b *
            if stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0 := by
        rw [extSegBoxSeq_one_round_eq hL hd hN β P ω x₀ A lay R hz v]
        apply Finset.sum_le_sum; intro b _
        apply mul_le_mul_of_nonneg_left _ (wRound_nonneg hp0 hp1 b)
        unfold stepRound; rw [if_pos hz]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact zero_le_one
        · exact le_rfl
      exact mul_le_mul hstep_le (ih z) (extSegBoxSeq_nonneg hL hd hN hβ P ω x₀ A lay (2 * d * R) z u)
        (Finset.sum_nonneg fun b _ => mul_nonneg (wRound_nonneg hp0 hp1 b) (by split_ifs <;> norm_num))
    refine hle1.trans ?_
    calc ∑ z ∈ boxT x₀ A,
          (∑ b : BitRound d, wRound (pEdge β N) b * if stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
          (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' * if roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0)
        ≤ ∑ z : Tor d L,
          (∑ b : BitRound d, wRound (pEdge β N) b * if stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
          (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' * if roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun z => mul_nonneg
            (Finset.sum_nonneg fun b _ => mul_nonneg (wRound_nonneg hp0 hp1 b) (by split_ifs <;> norm_num))
            (Finset.sum_nonneg fun ξ' _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ') (by split_ifs <;> norm_num)))
      _ = ∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
            ∑ b : BitRound d, wRound (pEdge β N) b *
              if roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u (R + 1) le_rfl = v then 1 else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ξ' _
          set xR := roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl
          have hpick : ∀ z : Tor d L,
              (∑ b : BitRound d, wRound (pEdge β N) b * if stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
                (wWalk (pEdge β N) R ξ' * if xR = z then 1 else 0) =
              if z = xR then wWalk (pEdge β N) R ξ' *
                ∑ b : BitRound d, wRound (pEdge β N) b * if stepRound hL hd hN P ω x₀ A lay R b xR = v then 1 else 0 else 0 := by
            intro z; by_cases hz : z = xR
            · subst hz; simp [mul_comm]
            · simp [hz, Ne.symm hz]
          simp_rw [hpick]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          congr 2
          have hsnoc : roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u (R + 1) le_rfl =
              stepRound hL hd hN P ω x₀ A lay R b xR := by
            change stepRound hL hd hN P ω x₀ A lay R (Fin.snoc (α := fun _ => BitRound d) ξ' b ⟨R, Nat.lt_succ_self R⟩)
              (roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u R (Nat.le_succ R)) = _
            have hlast : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) = Fin.last R := rfl
            rw [hlast, Fin.snoc_last, roundWalkPos_snoc_cast]
          rw [hsnoc]

/-- Upper bound: alive `roundWalkPos` probabilities on `boxT x₀ A` are `≤ extSegBoxSeq` on `boxT x₀ A_big`
whenever `A + 2 * d ≤ A_big`! -/
lemma roundWalk_alive_prob_le_extSegBoxSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A A_big : ℝ} (hAbig : A + 2 * (d : ℝ) ≤ A_big)
    (lay : ℕ → Fin (numLayers d N)) (R : ℕ)
    {u : Tor d L} (hu : u ∈ boxT x₀ A) (v : Tor d L) :
    (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
      if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ u r hr ∈ boxT x₀ A) ∧
          roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl = v then 1 else 0) ≤
      extSegBoxSeq hL hd hN β P ω x₀ A_big lay (2 * d * R) v u := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  have hbox_sub : boxT (L := L) x₀ A ⊆ boxT (L := L) x₀ A_big := by
    intro z hz
    have h1 := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]⟩
  induction R generalizing v with
  | zero =>
    have hconst : ∀ ξ : BitWalk d 0,
        ((∀ r (hr : r ≤ 0), roundWalkPos hL hd hN P ω x₀ A lay ξ u r hr ∈ boxT x₀ A) ∧
          roundWalkPos hL hd hN P ω x₀ A lay ξ u 0 le_rfl = v) ↔ u = v := fun _ => by
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · rintro rfl; exact ⟨fun r hr => by cases Nat.eq_zero_of_le_zero hr; exact hu, rfl⟩
    simp_rw [hconst, ← Finset.sum_mul, wWalk_sum_eq_one, one_mul]
    simp [extSegBoxSeq, Matrix.one_apply, eq_comm]
  | succ R ih =>
    rw [show 2 * d * (R + 1) = 2 * d * R + 2 * d by ring, extSegBoxSeq_add, Matrix.mul_apply, sum_wWalk_succ_last]
    have hsplit_alive : ∀ (ξ' : BitWalk d R) (b : BitRound d),
        ((∀ r (hr : r ≤ R + 1), roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u r hr ∈ boxT x₀ A) ∧
          roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u (R + 1) le_rfl = v) ↔
        ((∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧
          v ∈ boxT x₀ A ∧
          stepRound hL hd hN P ω x₀ A lay R b (roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl) = v) := by
      intro ξ' b
      have hsnoc : roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u (R + 1) le_rfl =
          stepRound hL hd hN P ω x₀ A lay R b (roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl) := by
        change stepRound hL hd hN P ω x₀ A lay R (Fin.snoc (α := fun _ => BitRound d) ξ' b ⟨R, Nat.lt_succ_self R⟩)
          (roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u R (Nat.le_succ R)) = _
        have hlast : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) = Fin.last R := rfl
        rw [hlast, Fin.snoc_last, roundWalkPos_snoc_cast]
      constructor
      · rintro ⟨hall, hend⟩
        refine ⟨fun r hr => ?_, hend ▸ hall (R + 1) le_rfl, hsnoc ▸ hend⟩
        have h1 := hall r (by omega)
        rwa [roundWalkPos_snoc_cast hL hd hN P ω x₀ A lay ξ' b u r hr] at h1
      · rintro ⟨hall, hv, hend⟩
        refine ⟨fun r hr => ?_, hsnoc.trans hend⟩
        rcases Nat.eq_or_lt_of_le hr with rfl | hlt
        · rw [hsnoc, hend]; exact hv
        · rw [roundWalkPos_snoc_cast]; exact hall r (by omega)
    have hrew : ∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
          ∑ b : BitRound d, wRound (pEdge β N) b *
            (if (∀ r (hr : r ≤ R + 1), roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u r hr ∈ boxT x₀ A) ∧
                roundWalkPos hL hd hN P ω x₀ A lay (Fin.snoc ξ' b) u (R + 1) le_rfl = v then 1 else 0) =
        ∑ z ∈ boxT x₀ A,
          (∑ b : BitRound d, wRound (pEdge β N) b *
            if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
          (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
            if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧
                roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0) := by
      symm
      have hcomm : ∑ z ∈ boxT x₀ A,
            (∑ b : BitRound d, wRound (pEdge β N) b *
              if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
            (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
              if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧
                  roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0) =
          ∑ ξ' : BitWalk d R, ∑ z ∈ boxT x₀ A,
            (∑ b : BitRound d, wRound (pEdge β N) b *
              if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
            (wWalk (pEdge β N) R ξ' *
              if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧
                  roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hcomm]
      simp_rw [hsplit_alive]
      apply Finset.sum_congr rfl; intro ξ' _
      set xR := roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl
      by_cases hall : ∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A
      · have hxR_in : xR ∈ boxT x₀ A := hall R le_rfl
        have hpick : ∀ z ∈ boxT x₀ A,
            (∑ b : BitRound d, wRound (pEdge β N) b * if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
              (wWalk (pEdge β N) R ξ' * if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧ xR = z then 1 else 0) =
            if z = xR then wWalk (pEdge β N) R ξ' *
              ∑ b : BitRound d, wRound (pEdge β N) b * if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b xR = v then 1 else 0 else 0 := by
          intro z _
          by_cases hz : z = xR
          · subst hz; simp [hall, mul_comm]
          · simp [hall, hz, Ne.symm hz]
        rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' (boxT x₀ A) xR, if_pos hxR_in]
        congr 1; apply Finset.sum_congr rfl; intro b _; simp [hall]
      · simp [hall]
    rw [hrew]
    calc ∑ z ∈ boxT x₀ A,
          (∑ b : BitRound d, wRound (pEdge β N) b * if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) *
          (∑ ξ' : BitWalk d R, wWalk (pEdge β N) R ξ' *
            if (∀ r (hr : r ≤ R), roundWalkPos hL hd hN P ω x₀ A lay ξ' u r hr ∈ boxT x₀ A) ∧
                roundWalkPos hL hd hN P ω x₀ A lay ξ' u R le_rfl = z then 1 else 0)
        ≤ ∑ z ∈ boxT x₀ A,
          extSegBoxSeq hL hd hN β P ω x₀ A_big (fun k => lay (2 * d * R + k)) (2 * d) v z *
          extSegBoxSeq hL hd hN β P ω x₀ A_big lay (2 * d * R) z u := by
          apply Finset.sum_le_sum; intro z hz
          have hstep_le : (∑ b : BitRound d, wRound (pEdge β N) b *
              if v ∈ boxT x₀ A ∧ stepRound hL hd hN P ω x₀ A lay R b z = v then 1 else 0) ≤
              extSegBoxSeq hL hd hN β P ω x₀ A_big (fun k => lay (2 * d * R + k)) (2 * d) v z := by
            rw [extSegBoxSeq_one_round_eq hL hd hN β P ω x₀ A_big lay R (hbox_sub hz) v]
            apply Finset.sum_le_sum; intro b _
            apply mul_le_mul_of_nonneg_left _ (wRound_nonneg hp0 hp1 b)
            unfold stepRound; rw [if_pos hz]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              refine ⟨fun k hk => ?_, h1.2⟩
              have htri := rhoT_tri (stepRoundLayers hL hd hN P ω lay R b z k hk) z (redT x₀)
              have hr1 := rhoT_stepRoundLayers_le hL hd hN P ω lay R b z k hk
              have hr2 : rhoT z (redT x₀) ≤ A := (Finset.mem_filter.mp hz).2
              have hkR : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            · exact zero_le_one
            · exact le_rfl
          exact mul_le_mul hstep_le (ih z)
            (Finset.sum_nonneg fun ξ' _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ') (by split_ifs <;> norm_num))
            (extSegBoxSeq_nonneg hL hd hN hβ P ω x₀ A_big _ (2 * d) v z)
      _ ≤ ∑ z : Tor d L,
          extSegBoxSeq hL hd hN β P ω x₀ A_big (fun k => lay (2 * d * R + k)) (2 * d) v z *
          extSegBoxSeq hL hd hN β P ω x₀ A_big lay (2 * d * R) z u :=
          Finset.sum_le_univ_sum_of_nonneg (fun z => mul_nonneg
            (extSegBoxSeq_nonneg hL hd hN hβ P ω x₀ A_big _ (2 * d) v z)
            (extSegBoxSeq_nonneg hL hd hN hβ P ω x₀ A_big lay (2 * d * R) z u))

end
end TothOCW
