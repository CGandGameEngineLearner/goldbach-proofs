import Mathlib
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder

/-!
# Path-Level Exact Cylinder Bijection & Discrete Multi-Time RW Factorization

Extends `TraceCylinder.lean` from total mass to arbitrary full-trajectory predicates `P`:
1. Defines `refFullPath` and `realFullPath` on all steps `0 ≤ k ≤ j a * numLayers d N`.
2. Proves `realFullPath_eq_segPermE_iterate`: on `torusWitness`, `realFullPath` equals the exact
   real torus trajectory `segPermE 0 (k % S) ((edgeTorusPerm)^[k / S] a)`.
3. Proves `edgeProb_GoodRealAt_path_eq_refMass_GoodSysAt_path`: the switch-overwrite bijection
   `Φ ↔ Ψ` preserves the entire trajectory identically, yielding exact equality for any path
   predicate `P`.
4. Proves the master path-level discrete TV inequality `abs_realPath_sub_refPath_le`.
5. Proves discrete multi-time RW factorization `sum_singleMidMass_multitime_eq_prod_rwSegMat`
   and Band L / Band R product-measure factorization `edgeExp_bandLR_factor`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

/-! ## Section 1: Full Discrete Trajectories `refFullPath` and `realFullPath` -/

/-- Full discrete trajectory of the reference system `(ωL, ωR, B)` at track `a` and step `k`. -/
def refFullPath {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    (ωL ωR : EdgeCfg d L N hd) (B : MidBits d L N r_h A₀ j)
    (a : ↥A₀) (k : ℕ) : Tor d L :=
  if hk1 : k ≤ 2 * d * r_h then
    seqWalk hL hd ωL (fwdEndSeq hd hN r_h) a.1 k hk1
  else if hk2 : j a * numLayers d N - 2 * d * r_h ≤ k then
    if hk3 : k ≤ j a * numLayers d N then
      seqWalk hL hd ωR (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1)
        (j a * numLayers d N - k) (by omega)
    else φ₀ a.1
  else
    midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a.1) (B a) (k - 2 * d * r_h) (by
      unfold midLen
      have hja1 : 1 ≤ j a := hj_pos a
      have h2S : 2 * (2 * d * r_h) ≤ j a * numLayers d N := by
        unfold numLayers
        have : 1 * (2 * d * N) ≤ j a * (2 * d * N) := Nat.mul_le_mul_right _ hja1
        nlinarith
      omega)

/-- Full discrete trajectory of the real system `ωe` at track `a` and step `k`. -/
def realFullPath {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    (ωe : EdgeCfg d L N hd) (a : ↥A₀) (k : ℕ) : Tor d L :=
  refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωe ωe (realMidBits hL hd hN r_h ωe A₀ j) a k

lemma seqWalk_agree_of_touched {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {ω₁ ω₂ : EdgeCfg d L N hd} {seq : Fin K → Fin (numLayers d N)} {x : Tor d L}
    (hagree : ∀ e ∈ seqTouchedSw hL hd ω₁ seq x, ω₂ e = ω₁ e) :
    ∀ (k : ℕ) (hk : k ≤ K),
      seqWalk hL hd ω₂ seq x k hk = seqWalk hL hd ω₁ seq x k hk := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seqWalk, seqWalk, ih (by omega), layerPermE_apply, layerPermE_apply]
    have hmem : edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ω₁ seq x k (by omega)) ∈
        seqTouchedSw hL hd ω₁ seq x :=
      Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
    rw [hagree _ hmem]

/-- `refFullPath` is preserved identically whenever `ωL` agrees on `Q_L_all`, `ωR` agrees on
`Q_R_all`, and `B` is unchanged. -/
lemma refFullPath_congr {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    {ωL₁ ωL₂ ωR₁ ωR₂ : EdgeCfg d L N hd} (B : MidBits d L N r_h A₀ j)
    (hL_ag : ∀ e ∈ Q_L_all hL hd hN r_h A₀ ωL₁, ωL₂ e = ωL₁ e)
    (hR_ag : ∀ e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR₁, ωR₂ e = ωR₁ e) :
    refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL₂ ωR₂ B =
      refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL₁ ωR₁ B := by
  have hQL := Q_L_all_agree hL hd hN r_h A₀ (fun e he => (hL_ag e he).symm)
  funext a k
  unfold refFullPath
  split_ifs with hk1 hk2 hk3
  · exact seqWalk_agree_of_touched hL hd (fun e he =>
      hL_ag e (Finset.mem_biUnion.mpr ⟨a.1, a.2, he⟩)) k hk1
  · exact seqWalk_agree_of_touched hL hd (fun e he =>
      hR_ag e (Finset.mem_biUnion.mpr ⟨a.1, a.2, he⟩)) (j a * numLayers d N - k) (by omega)
  · rfl
  · rw [← hQL.2 a.1 a.2]

private lemma realMidWalk_eq_segPermE_iterate {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hrN : r_h < N) (ωe : EdgeCfg d L N hd) (x : Tor d L) :
    ∀ m : ℕ,
      realMidWalk hL hd hN r_h ωe (uEnd hL hd hN r_h ωe x) m =
        segPermE hL hd ωe 0 ((m + 2 * d * r_h) % numLayers d N)
          (by rw [zero_add]; exact le_of_lt (Nat.mod_lt _ (numLayers_pos hd hN)))
          (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[(m + 2 * d * r_h) / numLayers d N]) x) := by
  set S := numLayers d N with hS_def
  have hSpos : 0 < S := numLayers_pos hd hN
  have hSh_lt : 2 * d * r_h < S := by
    rw [hS_def]; unfold numLayers; exact Nat.mul_lt_mul_of_pos_left hrN (by positivity)
  have hseg_congr : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N) (y : Tor d L),
      k₁ = k₂ → segPermE hL hd ωe 0 k₁ hk₁ y = segPermE hL hd ωe 0 k₂ hk₂ y := by
    rintro _ _ _ _ _ rfl; rfl
  intro m
  induction m with
  | zero =>
    rw [realMidWalk, zero_add, Nat.div_eq_of_lt hSh_lt, Function.iterate_zero_apply]
    exact (uEnd_eq_segPermE hL hd hN (le_of_lt hrN) ωe x).trans
      (hseg_congr _ _ _ _ x (Nat.mod_eq_of_lt hSh_lt).symm)
  | succ m ih =>
    rw [realMidWalk, ih]
    set q := (m + 2 * d * r_h) / S
    set rem := (m + 2 * d * r_h) % S
    have hrem_lt : rem < S := Nat.mod_lt _ hSpos
    have hml : midLayer hd hN r_h m = ⟨rem, hrem_lt⟩ := by
      apply Fin.ext
      dsimp only [midLayer, rem, hS_def]
      rw [add_comm]
    rw [hml]
    have hstep_seg : layerPermE hL hd ωe ⟨rem, hrem_lt⟩
        (segPermE hL hd ωe 0 rem (by rw [zero_add]; exact le_of_lt hrem_lt)
          (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[q]) x)) =
        segPermE hL hd ωe 0 (rem + 1) (by omega)
          (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[q]) x) := by
      have hdef : segPermE hL hd ωe 0 (rem + 1) (by omega) =
          layerPermE hL hd ωe ⟨0 + rem, by omega⟩ * segPermE hL hd ωe 0 rem (by omega) := rfl
      rw [hdef, Equiv.Perm.mul_apply]
      have hfin : (⟨rem, hrem_lt⟩ : Fin (numLayers d N)) = ⟨0 + rem, by omega⟩ :=
        Fin.ext (Nat.zero_add rem).symm
      rw [hfin]
    rw [hstep_seg]
    have hm1 : m + 1 + 2 * d * r_h = (m + 2 * d * r_h) + 1 := by omega
    by_cases hwrap : rem + 1 < S
    · have hmod1 : (m + 1 + 2 * d * r_h) % S = rem + 1 := by
        rw [hm1]
        have hdiv : m + 2 * d * r_h = S * q + rem := (Nat.div_add_mod _ S).symm
        rw [hdiv, show S * q + rem + 1 = S * q + (rem + 1) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hwrap]
      have hdiv1 : (m + 1 + 2 * d * r_h) / S = q := by
        rw [hm1]
        have hdiv : m + 2 * d * r_h = S * q + rem := (Nat.div_add_mod _ S).symm
        rw [hdiv, show S * q + rem + 1 = S * q + (rem + 1) by omega,
          Nat.mul_add_div hSpos, Nat.div_eq_of_lt hwrap, add_zero]
      rw [hdiv1]
      exact hseg_congr _ _ _ _ _ hmod1.symm
    · have hrem_eq : rem + 1 = S := by omega
      have hmod1 : (m + 1 + 2 * d * r_h) % S = 0 := by
        rw [hm1]
        have hdiv : m + 2 * d * r_h = S * q + rem := (Nat.div_add_mod _ S).symm
        rw [hdiv, show S * q + rem + 1 = S * (q + 1) by nlinarith, Nat.mul_mod_right]
      have hdiv1 : (m + 1 + 2 * d * r_h) / S = q + 1 := by
        rw [hm1]
        have hdiv : m + 2 * d * r_h = S * q + rem := (Nat.div_add_mod _ S).symm
        rw [hdiv, show S * q + rem + 1 = S * (q + 1) by nlinarith, Nat.mul_div_right _ hSpos]
      rw [hdiv1, Function.iterate_succ_apply']
      have hseg0 : ∀ y, segPermE hL hd ωe 0 0 (Nat.zero_le _) y = y := fun _ => rfl
      have hsegS : ∀ y, segPermE hL hd ωe 0 (rem + 1) (by omega) y = edgeTorusPerm hL hd ωe y := by
        intro y
        exact hseg_congr (rem + 1) S (by omega) (by rw [zero_add]) y hrem_eq
      rw [hsegS]
      exact (hseg0 _).symm.trans (hseg_congr 0 _ (Nat.zero_le _) _ _ hmod1.symm)

private lemma seqWalk_bwdEndSeq_prefix_eq_segPermE_inv {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (hrN : r_h ≤ N)
    (ωe : EdgeCfg d L N hd) (y : Tor d L) (u : ℕ) (hu : u ≤ 2 * d * r_h) :
    seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) y u hu =
      (segPermE hL hd ωe (numLayers d N - u) u (by
        have hSh : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; exact Nat.mul_le_mul_left _ hrN
        omega))⁻¹ y := by
  have hSh : 2 * d * r_h ≤ numLayers d N := by unfold numLayers; exact Nat.mul_le_mul_left _ hrN
  have hprefix : seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) y u hu =
      seqWalk hL hd ωe (fun j : Fin u => ⟨(numLayers d N - u) + u - 1 - j.val, by omega⟩) y u le_rfl := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ u),
        seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 hrN) y k (hk.trans hu) =
          seqWalk hL hd ωe (fun j : Fin u => ⟨(numLayers d N - u) + u - 1 - j.val, by omega⟩) y k hk := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [seqWalk, seqWalk, ih (by omega)]
        congr 2; apply Fin.ext
        rw [bwdEndSeq_val hd hN hr1 hrN]
        dsimp only [numLayers]; unfold numLayers at hSh; omega
    exact hgen u le_rfl
  rw [hprefix]
  exact seqWalk_bwd_eq_segPermE_inv hL hd ωe (numLayers d N - u) u (by omega) y

private lemma segPermE_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a m₁ m₂ : ℕ) (h : a + (m₁ + m₂) ≤ numLayers d N) (x : Tor d L) :
    segPermE hL hd ωe (a + m₁) m₂ (by omega) (segPermE hL hd ωe a m₁ (by omega) x) =
      segPermE hL hd ωe a (m₁ + m₂) h x := by
  induction m₂ with
  | zero => rfl
  | succ m₂ ih =>
    have h1 : segPermE hL hd ωe (a + m₁) (m₂ + 1) (by omega) (segPermE hL hd ωe a m₁ (by omega) x) =
        layerPermE hL hd ωe ⟨(a + m₁) + m₂, by omega⟩
          (segPermE hL hd ωe (a + m₁) m₂ (by omega) (segPermE hL hd ωe a m₁ (by omega) x)) := rfl
    rw [h1, ih (by omega)]
    have h2 : segPermE hL hd ωe a (m₁ + (m₂ + 1)) h x =
        layerPermE hL hd ωe ⟨a + (m₁ + m₂), by omega⟩
          (segPermE hL hd ωe a (m₁ + m₂) (by omega) x) := rfl
    rw [h2]; congr 2; apply Fin.ext; dsimp only; omega

/-- On any `ωe` matching `((edgeTorusPerm ωe)^[j a]) a.1 = φ₀ a.1`, `realFullPath` equals the
exact forward discrete torus trajectory at EVERY step `k ≤ j a * numLayers d N`. -/
theorem realFullPath_eq_segPermE_iterate {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h < N)
    (A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    (ωe : EdgeCfg d L N hd) (a : ↥A₀)
    (horb_end : ((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a]) a.1 = φ₀ a.1)
    {k : ℕ} (hk : k ≤ j a * numLayers d N) :
    realFullPath hL hd hN r_h hr1 (le_of_lt h2rh) A₀ φ₀ j hj_pos ωe a k =
      if k = j a * numLayers d N then φ₀ a.1
      else segPermE hL hd ωe 0 (k % numLayers d N)
        (by rw [zero_add]; exact le_of_lt (Nat.mod_lt k (numLayers_pos hd hN)))
        (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[k / numLayers d N]) a.1) := by
  set S := numLayers d N with hS_def
  have hSpos : 0 < S := numLayers_pos hd hN
  have h2Sh_lt : 2 * (2 * d * r_h) < S := by
    rw [hS_def]; unfold numLayers; nlinarith
  have hSh_lt : 2 * d * r_h < S := by omega
  have hja1 : 1 ≤ j a := hj_pos a
  have hseg_congr : ∀ (k₁ k₂ : ℕ) (hk₁ : 0 + k₁ ≤ numLayers d N) (hk₂ : 0 + k₂ ≤ numLayers d N) (y : Tor d L),
      k₁ = k₂ → segPermE hL hd ωe 0 k₁ hk₁ y = segPermE hL hd ωe 0 k₂ hk₂ y := by
    rintro _ _ _ _ _ rfl; rfl
  unfold realFullPath refFullPath
  by_cases hk_end : k = j a * numLayers d N
  · subst hk_end
    have hnot1 : ¬ j a * numLayers d N ≤ 2 * d * r_h := by
      have : S ≤ j a * S := Nat.le_mul_of_pos_left S (by omega)
      rw [hS_def] at this; omega
    have h2 : j a * numLayers d N - 2 * d * r_h ≤ j a * numLayers d N := Nat.sub_le _ _
    simp only [hnot1, dite_false, h2, le_rfl, dite_true, ite_true]
    have h0 : ∀ (m : ℕ) (hm : m ≤ 2 * d * r_h), m = 0 →
        seqWalk hL hd ωe (bwdEndSeq hd hN r_h hr1 (by omega)) (φ₀ a.1) m hm = φ₀ a.1 := by
      rintro _ _ rfl; rfl
    exact h0 _ _ (Nat.sub_self _)
  · have hk' : k ≤ j a * numLayers d N := by rwa [← hS_def]
    simp only [hk_end, ite_false]
    by_cases hk1 : k ≤ 2 * d * r_h
    · simp only [hk1, dite_true]
      have hkS : k < S := lt_of_le_of_lt hk1 hSh_lt
      rw [Nat.div_eq_of_lt (hS_def ▸ hkS), Function.iterate_zero_apply]
      have hseq : fwdEndSeq hd hN r_h = fun t : Fin (2 * d * r_h) =>
          ⟨0 + t.val, by unfold numLayers; have := t.isLt; nlinarith⟩ := by
        funext t; apply Fin.ext; rw [fwdEndSeq_val hd hN (by omega)]; dsimp only; omega
      rw [hseq]
      exact (seqWalk_fwd_eq_segPermE hL hd ωe 0 (2 * d * r_h) (by rw [zero_add, ← hS_def]; exact le_of_lt hSh_lt) a.1 k hk1).trans
        (hseg_congr _ _ _ _ a.1 (Nat.mod_eq_of_lt (hS_def ▸ hkS)).symm)
    · simp only [hk1, dite_false]
      by_cases hk2 : j a * numLayers d N - 2 * d * r_h ≤ k
      · simp only [hk2, hk', dite_true]
        set u := j a * numLayers d N - k
        have hu_pos : 0 < u := by omega
        have hu_le : u ≤ 2 * d * r_h := by omega
        have hu_lt_S : u < numLayers d N := lt_of_le_of_lt hu_le (hS_def ▸ hSh_lt)
        rw [seqWalk_bwdEndSeq_prefix_eq_segPermE_inv hL hd hN hr1 (by omega) ωe (φ₀ a.1) u hu_le]
        have hk_decomp : k = (j a - 1) * numLayers d N + (numLayers d N - u) := by
          have hmul : j a * numLayers d N = (j a - 1) * numLayers d N + numLayers d N := by
            cases hja : j a with
            | zero => omega
            | succ n => simp [Nat.succ_mul]
          omega
        have hk_mod : k % numLayers d N = numLayers d N - u := by
          rw [hk_decomp, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hk_div : k / numLayers d N = j a - 1 := by
          rw [hk_decomp, mul_comm, Nat.mul_add_div (hS_def ▸ hSpos), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hk_div]
        refine Eq.trans ?_ (hseg_congr (numLayers d N - u) (k % numLayers d N) (by omega) _ _ hk_mod.symm)
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        have hcomp := segPermE_add hL hd ωe 0 (numLayers d N - u) u (by omega)
          (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a - 1]) a.1)
        have hcomp' : segPermE hL hd ωe (numLayers d N - u) u (by omega)
            (segPermE hL hd ωe 0 (numLayers d N - u) (by omega)
              (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a - 1]) a.1)) =
            segPermE hL hd ωe 0 ((numLayers d N - u) + u) (by omega)
              (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a - 1]) a.1) := by
          have hcongr_start : ∀ (a₁ a₂ : ℕ) (ha₁ : a₁ + u ≤ numLayers d N) (ha₂ : a₂ + u ≤ numLayers d N),
              a₁ = a₂ → segPermE hL hd ωe a₁ u ha₁ = segPermE hL hd ωe a₂ u ha₂ := by
            rintro _ _ _ _ rfl; rfl
          rw [← hcongr_start (0 + (numLayers d N - u)) (numLayers d N - u) _ _ (Nat.zero_add _)]
          exact hcomp
        rw [hcomp']
        have hsumS : (numLayers d N - u) + u = numLayers d N := Nat.sub_add_cancel (le_of_lt hu_lt_S)
        have hseg_eq : segPermE hL hd ωe 0 ((numLayers d N - u) + u) (by omega)
            (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a - 1]) a.1) =
            edgeTorusPerm hL hd ωe (((edgeTorusPerm hL hd ωe : Tor d L → Tor d L)^[j a - 1]) a.1) :=
          hseg_congr _ _ (by omega) (by rw [zero_add]) _ hsumS
        rw [hseg_eq, ← Function.iterate_succ_apply' (edgeTorusPerm hL hd ωe : Tor d L → Tor d L) (j a - 1) a.1,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hja1, horb_end]
      · simp only [hk2, dite_false]
        rw [midWalk_realMidBits]
        have hrw := realMidWalk_eq_segPermE_iterate hL hd hN (r_h := r_h) (by omega) ωe a.1 (k - 2 * d * r_h)
        have hkadd : (k - 2 * d * r_h) + 2 * d * r_h = k := by omega
        rw [hrw]
        have hdiv_eq : (k - 2 * d * r_h + 2 * d * r_h) / numLayers d N = k / numLayers d N := by rw [hkadd]
        rw [hdiv_eq]
        exact hseg_congr _ _ _ _ _ (by rw [hkadd])

/-! ## Section 2: Path-Preserving Exact Cylinder Bijection & Master TV Bound -/

/-- Fixed-`j` exact cylinder identity for ANY path predicate `P` on full discrete trajectories. -/
theorem edgeProb_GoodRealAt_path_eq_refMass_GoodSysAt_path {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (j : ↥A₀ → ℕ) (hj_pos : ∀ a : ↥A₀, 1 ≤ j a)
    (P : (↥A₀ → ℕ → Tor d L) → Prop) :
    edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
        P (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωe)) =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
           P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0 := by
  let MidIdx := (a : ↥A₀) × Fin (midLen d N r_h (j a))
  let midSwF : EdgeCfg d L N hd → MidBits d L N r_h A₀ j → MidIdx → EdgeSw d L N hd :=
    fun ωL B p => midSw hL hd hN r_h (uEnd hL hd hN r_h ωL p.1.1) (B p.1) p.2
  let Q_M : EdgeCfg d L N hd → MidBits d L N r_h A₀ j → Finset (EdgeSw d L N hd) :=
    fun ωL B => Finset.univ.image (midSwF ωL B)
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
  let U4 : Finset (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) :=
    (Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
    ((Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
     ((Finset.univ : Finset (EdgeCfg d L N hd)) ×ˢ
      (Finset.univ : Finset (MidBits d L N r_h A₀ j))))
  have hmem_U4 : ∀ x, x ∈ U4 := fun x =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  let S_real := U4.filter (fun x =>
    GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j x.1 ∧
    P (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos x.1))
  let S_ref := U4.filter (fun y =>
    GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j y.2.1 y.2.2.1 y.2.2.2 ∧
    P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos y.2.1 y.2.2.1 y.2.2.2))
  have hLHS_eq : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
        P (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωe)) =
      ∑ x ∈ S_real, edgeMass β x.1 * edgeMass β x.2.1 * edgeMass β x.2.2.1 * midBitMass β r_h A₀ j x.2.2.2 := by
    dsimp only [S_real, U4]
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    unfold edgeProb
    apply Finset.sum_congr rfl; intro ωe _
    by_cases h : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
        P (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωe)
    · simp only [h.1, h.2, and_self, ite_true]
      have hfac : (∑ ωL' : EdgeCfg d L N hd, ∑ ωR' : EdgeCfg d L N hd, ∑ B' : MidBits d L N r_h A₀ j,
          edgeMass β ωe * edgeMass β ωL' * edgeMass β ωR' * midBitMass β r_h A₀ j B') =
          edgeMass β ωe * (∑ ωL' : EdgeCfg d L N hd, edgeMass β ωL') *
            (∑ ωR' : EdgeCfg d L N hd, edgeMass β ωR') *
            (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
        calc _ = ∑ ωL' : EdgeCfg d L N hd, ∑ ωR' : EdgeCfg d L N hd,
                (edgeMass β ωe * edgeMass β ωL' * edgeMass β ωR') *
                (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
              simp_rw [← Finset.mul_sum]
          _ = ∑ ωL' : EdgeCfg d L N hd,
                ((edgeMass β ωe * edgeMass β ωL') * (∑ ωR' : EdgeCfg d L N hd, edgeMass β ωR')) *
                (∑ B' : MidBits d L N r_h A₀ j, midBitMass β r_h A₀ j B') := by
              apply Finset.sum_congr rfl; intro ωL' _
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfac, sum_edgeMass_eq_one (L := L), sum_midBitMass_eq_one]; ring
    · simp [h]
  have hRHS_eq : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
           P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0) =
      ∑ y ∈ S_ref, edgeMass β y.2.1 * edgeMass β y.2.2.1 * midBitMass β r_h A₀ j y.2.2.2 * edgeMass β y.1 := by
    dsimp only [S_ref, U4]
    rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hfac : (∑ ω_free : EdgeCfg d L N hd, ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          ∑ B : MidBits d L N r_h A₀ j,
            if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
               P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) then
              edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B * edgeMass β ω_free
            else 0) =
        (∑ ω_free : EdgeCfg d L N hd, edgeMass β ω_free) *
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
             P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ω_free _
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωL _
      apply Finset.sum_congr rfl; intro ωR _
      apply Finset.sum_congr rfl; intro B _
      by_cases h : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
          P (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) <;> simp [h, mul_comm]
    rw [hfac, sum_edgeMass_eq_one (L := L), one_mul]
  rw [hLHS_eq, hRHS_eq]
  let Φ : (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) →
      (EdgeCfg d L N hd × EdgeCfg d L N hd × EdgeCfg d L N hd × MidBits d L N r_h A₀ j) := fun x =>
    let ωe := x.1; let ωL' := x.2.1; let ωR' := x.2.2.1; let B' := x.2.2.2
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
    let ω_free := y.1; let ωL := y.2.1; let ωR := y.2.2.1; let B := y.2.2.2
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
  have hΦ_mem : ∀ x ∈ S_real, Φ x ∈ S_ref := by
    intro x hx
    obtain ⟨hgood, hPx⟩ := (Finset.mem_filter.mp hx).2
    have hsys := (GoodRealAt_iff_GoodSysAt_self hL hd hN hr1 h2rh T₀ A₀ φ₀ hj_pos x.1).mp hgood
    have hL_ag : ∀ e ∈ Q_L_all hL hd hN r_h A₀ x.1, (Φ x).2.1 e = x.1 e := fun e he => by simp [Φ, he]
    have hR_ag : ∀ e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ x.1, (Φ x).2.2.1 e = x.1 e :=
      fun e he => by simp [Φ, he]
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (fun e he => (hL_ag e he).symm)
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (fun e he => (hR_ag e he).symm)
    refine Finset.mem_filter.mpr ⟨hmem_U4 _, ⟨?_, ?_⟩⟩
    · obtain ⟨hm, hno, hLdisj, hRdisj, hinj⟩ := hsys
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a; dsimp only [Φ]; rw [← hQL.2 a.1 a.2, ← hQR.2 a.1 a.2]; exact hm a
      · intro a m hm0 hmlt; dsimp only [Φ]; rw [← hQL.2 a.1 a.2]; exact hno a m hm0 hmlt
      · intro a t; dsimp only [Φ]; rw [← hQL.1, ← hQL.2 a.1 a.2]; exact hLdisj a t
      · intro a t; dsimp only [Φ]; rw [← hQR.1, ← hQL.2 a.1 a.2]; exact hRdisj a t
      · intro p₁ p₂ hp; dsimp only [Φ] at hp
        rw [← hQL.2 p₁.1.1 p₁.1.2, ← hQL.2 p₂.1.1 p₂.1.2] at hp
        exact hinj hp
    · have hpath : refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos (Φ x).2.1 (Φ x).2.2.1 (Φ x).2.2.2 =
          realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos x.1 :=
        refFullPath_congr hL hd hN hr1 h2rh A₀ φ₀ j hj_pos (realMidBits hL hd hN r_h x.1 A₀ j) hL_ag hR_ag
      rw [hpath]; exact hPx
  have hΨ_mem : ∀ y ∈ S_ref, Ψ y ∈ S_real := by
    intro y hy
    obtain ⟨hsys, hPy⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨hm, hno, hLdisj, hRdisj, hinj⟩ := hsys
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ y.2.1 y.2.2.1
    have hL_ag : ∀ e ∈ Q_L_all hL hd hN r_h A₀ y.2.1, (Ψ y).1 e = y.2.1 e := fun e he => by simp [Ψ, he]
    have hR_ag : ∀ e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ y.2.2.1, (Ψ y).1 e = y.2.2.1 e :=
      fun e he => by
        have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ y.2.1 := Finset.disjoint_right.mp hLR he
        simp [Ψ, hnotL, he]
    have hQL := Q_L_all_agree hL hd hN r_h A₀ (fun e he => (hL_ag e he).symm)
    have hQR := Q_R_all_agree hL hd hN r_h hr1 (by omega) A₀ φ₀ (fun e he => (hR_ag e he).symm)
    have hMid_bit : ∀ p : MidIdx, (Ψ y).1 (midSwF y.2.1 y.2.2.2 p) = y.2.2.2 p.1 p.2 := by
      intro p
      have hnotL : midSwF y.2.1 y.2.2.2 p ∉ Q_L_all hL hd hN r_h A₀ y.2.1 := hLdisj p.1 p.2
      have hnotR : midSwF y.2.1 y.2.2.2 p ∉ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ y.2.2.1 := hRdisj p.1 p.2
      have hex : ∃ q : MidIdx, midSwF y.2.1 y.2.2.2 q = midSwF y.2.1 y.2.2.2 p := ⟨p, rfl⟩
      dsimp only [Ψ]
      rw [if_neg hnotL, if_neg hnotR, dif_pos hex]
      rw [hinj (Classical.choose_spec hex)]
    have hB_eq : realMidBits hL hd hN r_h (Ψ y).1 A₀ j = y.2.2.2 :=
      hreal_mid_eq (Ψ y).1 y.2.1 y.2.2.2 (fun a ha => (hQL.2 a ha).symm) hMid_bit
    refine Finset.mem_filter.mpr ⟨hmem_U4 _, ⟨?_, ?_⟩⟩
    · rw [GoodRealAt_iff_GoodSysAt_self hL hd hN hr1 h2rh T₀ A₀ φ₀ hj_pos, hB_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a; rw [← hQL.2 a.1 a.2, ← hQR.2 a.1 a.2]; exact hm a
      · intro a m hm0 hmlt; rw [← hQL.2 a.1 a.2]; exact hno a m hm0 hmlt
      · intro a t; rw [← hQL.1, ← hQL.2 a.1 a.2]; exact hLdisj a t
      · intro a t; rw [← hQR.1, ← hQL.2 a.1 a.2]; exact hRdisj a t
      · intro p₁ p₂ hp; dsimp only at hp
        rw [← hQL.2 p₁.1.1 p₁.1.2, ← hQL.2 p₂.1.1 p₂.1.2] at hp
        exact hinj hp
    · unfold realFullPath; rw [hB_eq]
      rw [refFullPath_congr hL hd hN hr1 h2rh A₀ φ₀ j hj_pos y.2.2.2 hL_ag hR_ag]
      exact hPy
  have hΨΦ : ∀ x ∈ S_real, Ψ (Φ x) = x := by
    intro x hx
    rcases x with ⟨ωe, ωL', ωR', B'⟩
    have hgood : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := (Finset.mem_filter.mp hx).2.1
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
      dsimp only [Ψ, Φ]; rw [← hQL.1, ← hQR.1]; simp only [← hB_def]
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
    · funext e; dsimp only [Ψ, Φ]; rw [← hQL.1]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωe <;> simp [heL]
    · funext e; dsimp only [Ψ, Φ]; rw [← hQR.1]
      by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
      · have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ ωe := Finset.disjoint_right.mp hLR heR
        simp [heR, hnotL]
      · simp [heR]
    · funext a t
      change (if midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ ∈ Q_L_all hL hd hN r_h A₀ ωe then _
        else if midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe then _
        else if h : ∃ p : MidIdx, midSwF ωe B p = midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ then
          B' (Classical.choose h).1 (Classical.choose h).2
        else _) = B' a t
      have hmid_eq' := hmid_eq ⟨a, t⟩
      have hnotL : midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ ∉ Q_L_all hL hd hN r_h A₀ ωe := by
        rw [hmid_eq']; exact hLdisj a t
      have hnotR : midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ ∉ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe := by
        rw [hmid_eq']; exact hRdisj a t
      have hex : ∃ p : MidIdx, midSwF ωe B p = midSwF (Φ (ωe, ωL', ωR', B')).2.1 B ⟨a, t⟩ :=
        ⟨⟨a, t⟩, hmid_eq'.symm⟩
      rw [if_neg hnotL, if_neg hnotR, dif_pos hex]
      exact congrArg (fun p : MidIdx => B' p.1 p.2) (hinj ((Classical.choose_spec hex).trans hmid_eq'))
  have hΦΨ : ∀ y ∈ S_ref, Φ (Ψ y) = y := by
    intro y hy
    rcases y with ⟨ω_free, ωL, ωR, B⟩
    have hsys : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B := (Finset.mem_filter.mp hy).2.1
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
      dsimp only [ωe, Ψ]; simp only [hnotL, hnotR, ite_false, hex, dite_true]
      exact congrArg (fun q : MidIdx => B q.1 q.2) (hinj (Classical.choose_spec hex))
    have hB_eq : realMidBits hL hd hN r_h ωe A₀ j = B :=
      hreal_mid_eq ωe ωL B (fun a ha => (hQL.2 a ha).symm) hMid_bit
    have hmid_eq : ∀ p : MidIdx, midSwF ωe B p = midSwF ωL B p := by
      intro p; dsimp only [midSwF]; rw [← hQL.2 p.1.1 p.1.2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext e; dsimp only [Φ, Ψ]
      change (if e ∈ Q_L_all hL hd hN r_h A₀ ωe then
          (if e ∈ Q_L_all hL hd hN r_h A₀ ωL then ω_free e else ωL e)
        else if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe then
          (if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR then ω_free e else ωR e)
        else if h : ∃ p : MidIdx, midSwF ωe (realMidBits hL hd hN r_h ωe A₀ j) p = e then
          ω_free (midSwF ωL B (Classical.choose h))
        else ωe e) = ω_free e
      rw [← hQL.1, ← hQR.1, hB_eq]; simp_rw [hmid_eq]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωL
      · simp [heL]
      · by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
        · simp [heL, heR]
        · by_cases heM : ∃ p : MidIdx, midSwF ωL B p = e
          · simp only [heL, heR, ite_false, heM, dite_true]; rw [Classical.choose_spec heM]
          · simp [heL, heR, heM, ωe, Ψ]
    · funext e; dsimp only [Φ, Ψ]
      change (if e ∈ Q_L_all hL hd hN r_h A₀ ωe then ωe e else
        if e ∈ Q_L_all hL hd hN r_h A₀ ωL then ω_free e else ωL e) = ωL e
      rw [← hQL.1]
      by_cases heL : e ∈ Q_L_all hL hd hN r_h A₀ ωL <;> simp [heL, ωe, Ψ]
    · funext e; dsimp only [Φ, Ψ]
      change (if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe then ωe e else
        if e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR then ω_free e else ωR e) = ωR e
      rw [← hQR.1]
      by_cases heR : e ∈ Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωR
      · have hnotL : e ∉ Q_L_all hL hd hN r_h A₀ ωL := Finset.disjoint_right.mp hLR heR
        simp [heR, hnotL, ωe, Ψ]
      · simp [heR]
    · exact hB_eq
  have hweight : ∀ x ∈ S_real,
      edgeMass β x.1 * edgeMass β x.2.1 * edgeMass β x.2.2.1 * midBitMass β r_h A₀ j x.2.2.2 =
      edgeMass β (Φ x).2.1 * edgeMass β (Φ x).2.2.1 * midBitMass β r_h A₀ j (Φ x).2.2.2 *
        edgeMass β (Φ x).1 := by
    intro x hx
    rcases x with ⟨ωe, ωL', ωR', B'⟩
    have hgood : GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := (Finset.mem_filter.mp hx).2.1
    obtain ⟨hLdisj, hRdisj, hinj⟩ := hgood.2
    have hLR := disjoint_Q_L_Q_R hL hd hN hr1 h2rh A₀ φ₀ ωe ωe
    set QL := Q_L_all hL hd hN r_h A₀ ωe
    set QR := Q_R_all hL hd hN r_h hr1 (by omega) A₀ φ₀ ωe
    set B := realMidBits hL hd hN r_h ωe A₀ j
    set QM := Q_M ωe B
    have hmid_ext : ∀ (C : MidBits d L N r_h A₀ j),
        midBitMass β r_h A₀ j C =
          ∏ e : EdgeSw d L N hd, if h : ∃ p : MidIdx, midSwF ωe B p = e then
            bitW β N (C (Classical.choose h).1 (Classical.choose h).2) else 1 := by
      intro C
      have hmid_prod : midBitMass β r_h A₀ j C =
          ∏ e ∈ QM, if h : ∃ p : MidIdx, midSwF ωe B p = e then
            bitW β N (C (Classical.choose h).1 (Classical.choose h).2) else 1 := by
        unfold midBitMass singleMidMass
        rw [← Fintype.prod_sigma (fun p : MidIdx => bitW β N (C p.1 p.2))]
        dsimp only [QM, Q_M]
        rw [Finset.prod_image (fun p₁ _ p₂ _ h => hinj h)]
        apply Finset.prod_congr rfl; intro p _
        split_ifs with hex'
        · exact (congrArg (fun q : MidIdx => bitW β N (C q.1 q.2)) (hinj (Classical.choose_spec hex'))).symm
        · exact absurd ⟨p, rfl⟩ hex'
      rw [hmid_prod]
      refine Finset.prod_subset (Finset.subset_univ QM) ?_
      intro e _ heNot
      have hno : ¬ ∃ p : MidIdx, midSwF ωe B p = e := fun ⟨p, hp⟩ =>
        heNot (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
      simp only [hno, dite_false]
    dsimp only [Φ]
    rw [hmid_ext B', hmid_ext B]; unfold edgeMass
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
      have hnotM : ¬ ∃ p : MidIdx, midSwF ωe B p = e := fun ⟨p, hp⟩ => by
        dsimp only [midSwF] at hp; exact hLdisj p.1 p.2 (hp ▸ heL)
      simp only [heL, ite_true, hnotR, ite_false, hnotM, dite_false]; ring
    · by_cases heR : e ∈ QR
      · have hnotM : ¬ ∃ p : MidIdx, midSwF ωe B p = e := fun ⟨p, hp⟩ => by
          dsimp only [midSwF] at hp; exact hRdisj p.1 p.2 (hp ▸ heR)
        simp only [heL, ite_false, heR, ite_true, hnotM, dite_false]; ring
      · by_cases heM : ∃ p : MidIdx, midSwF ωe B p = e
        · simp only [heL, heR, ite_false, heM, dite_true]
          have hBe : B (Classical.choose heM).1 (Classical.choose heM).2 = ωe e := by
            have hspec := Classical.choose_spec heM
            calc B (Classical.choose heM).1 (Classical.choose heM).2
                = ωe (midSwF ωe B (Classical.choose heM)) := by
                  dsimp only [midSwF, midSw, B, realMidBits]; rw [midWalk_realMidBits]
              _ = ωe e := congrArg ωe hspec
          rw [hBe]; ring
        · simp only [heL, heR, ite_false, heM, dite_false]; ring
  exact Finset.sum_bij (fun x _ => Φ x) hΦ_mem
    (fun x₁ hx₁ x₂ hx₂ heq => by rw [← hΨΦ x₁ hx₁, ← hΨΦ x₂ hx₂, heq])
    (fun y hy => ⟨Ψ y, hΨ_mem y hy, hΦΨ y hy⟩)
    hweight

/-- Master path-level discrete TV inequality: for ANY path predicate `P j path`, the difference
between real discrete path probability and reference discrete path mass is bounded uniformly by
`edgeProb (torusPrescribedTrunc ∧ ¬ GoodReal) + refBadMass` (independent of `P`!). -/
theorem abs_realPath_sub_refPath_le {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β : ℝ} (hβ : 0 < β)
    {r_h : ℕ} (hr1 : 1 ≤ r_h) (h2rh : 2 * r_h ≤ N)
    (T₀ A₀ : Finset (Tor d L)) (φ₀ : Tor d L → Tor d L)
    (hφ₀T : ∀ a ∈ A₀, φ₀ a ∈ T₀) (N_ent : ℕ)
    (P : (↥A₀ → ℕ) → (↥A₀ → ℕ → Tor d L) → Prop) :
    |edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
          torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)) -
     ∑ j ∈ lapTuples A₀ N_ent,
       ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
         if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
            (∀ hj : j ∈ lapTuples A₀ N_ent,
              P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωL ωR B)) then
           edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
         else 0| ≤
    edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
      torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe ∧
        ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) +
    ∑ j ∈ lapTuples A₀ N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0 := by
  let G_real := ∑ j ∈ lapTuples A₀ N_ent,
    edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
      GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
      ∀ hj : j ∈ lapTuples A₀ N_ent,
        P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe))
  let G_ref := ∑ j ∈ lapTuples A₀ N_ent,
    ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
      if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
         (∀ hj : j ∈ lapTuples A₀ N_ent,
           P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωL ωR B)) then
        edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
      else 0
  have hG_eq : G_real = G_ref := by
    apply Finset.sum_congr rfl; intro j hj
    have hj_pos : ∀ a : ↥A₀, 1 ≤ j a := fun a => ((mem_lapTuples.mp hj).1 a).1
    have h1 := edgeProb_GoodRealAt_path_eq_refMass_GoodSysAt_path hL hd hN β hr1 h2rh T₀ A₀ φ₀ j hj_pos (P j)
    have hL1 : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
          GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
          ∀ hj' : j ∈ lapTuples A₀ N_ent,
            P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj').1 a).1) ωe)) =
        edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
          GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωe)) := by
      unfold edgeProb; apply Finset.sum_congr rfl; intro ωe _; simp [hj]
    have hR1 : (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
             (∀ hj' : j ∈ lapTuples A₀ N_ent,
               P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj').1 a).1) ωL ωR B)) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0) =
        (∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B ∧
             P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j hj_pos ωL ωR B) then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0) := by
      apply Finset.sum_congr rfl; intro ωL _
      apply Finset.sum_congr rfl; intro ωR _
      apply Finset.sum_congr rfl; intro B _; simp [hj]
    rw [hL1, hR1]; exact h1
  -- Rewrite `G_real` as a single `edgeProb` using uniqueness of `torusWitness`:
  have hGreal_eq : G_real = edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
      ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
        GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
        P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)) := by
    dsimp only [G_real]; unfold edgeProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ωe _
    by_cases h : ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
        GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
        P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)
    · simp only [h, ite_true]
      obtain ⟨j₀, hj₀, hgood₀, hP₀⟩ := h
      rw [Finset.sum_eq_single j₀]
      · simp [hgood₀, hP₀]
      · intro j _ hjne
        have hnot : ¬ GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe := fun hg =>
          hjne (torusWitness_unique hL hd T₀ A₀ φ₀ hφ₀T ωe hg.1 hgood₀.1)
        simp [hnot]
      · intro hnot; exact absurd hj₀ hnot
    · simp only [h, ite_false]
      apply Finset.sum_eq_zero; intro j hj
      have hnot : ¬ (GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
          ∀ hj' : j ∈ lapTuples A₀ N_ent,
            P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj').1 a).1) ωe)) := by
        rintro ⟨hg, hP⟩; exact h ⟨j, hj, hg, hP hj⟩
      simp [hnot]
  -- Nonnegativity and upper bound on `A_real - G_real`:
  have hreal_nn : 0 ≤ edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
          torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)) - G_real := by
    rw [hGreal_eq, sub_nonneg]
    exact edgeProb_mono hβ hN (fun ωe ⟨j, hj, hg, hP⟩ => ⟨j, hj, hg.1, hP⟩)
  have hreal_le : edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
          torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)) - G_real ≤
      edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe ∧
          ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe) := by
    rw [hGreal_eq]; unfold edgeProb; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro ωe _
    by_cases hA : ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
        torusWitness hL hd T₀ A₀ φ₀ ωe j ∧
        P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)
    · by_cases hG : ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
          GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe)
      · simp only [hA, hG, ite_true, sub_self]
        split_ifs
        · exact edgeMass_nonneg hβ hN ωe
        · exact le_rfl
      · have ⟨j, hj, hwit, hP⟩ := hA
        have htrunc : torusPrescribedTrunc hL hd T₀ A₀ φ₀ N_ent ωe := ⟨j, hj, hwit⟩
        have hnotGR : ¬ GoodReal hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ N_ent ωe := by
          rintro ⟨j', hj', hg'⟩
          have heq : j' = j := torusWitness_unique hL hd T₀ A₀ φ₀ hφ₀T ωe hg'.1 hwit
          subst heq
          exact hG ⟨j', hj, hg', hP⟩
        simp only [hA, hG, htrunc, hnotGR, not_false_eq_true, and_self, ite_true, ite_false, sub_zero, le_rfl]
    · have hnotG : ¬ ∃ j, ∃ hj : j ∈ lapTuples A₀ N_ent,
          GoodRealAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωe ∧
          P j (realFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωe) :=
        fun ⟨j, hj, hg, hP⟩ => hA ⟨j, hj, hg.1, hP⟩
      simp only [hA, hnotG, ite_false, sub_self]
      split_ifs
      · exact edgeMass_nonneg hβ hN ωe
      · exact le_rfl
  -- Nonnegativity and upper bound on `A_ref - G_ref`:
  have href_nn : 0 ≤ (∑ j ∈ lapTuples A₀ N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           (∀ hj : j ∈ lapTuples A₀ N_ent,
             P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωL ωR B)) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0) - G_ref := by
    rw [sub_nonneg]; dsimp only [G_ref]
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro ωL _
    apply Finset.sum_le_sum; intro ωR _
    apply Finset.sum_le_sum; intro B _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1.1, h1.2⟩ h2
    · exact mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
        (midBitMass_nonneg hβ hN _ _ _ _)
    · exact le_rfl
  have href_le : (∑ j ∈ lapTuples A₀ N_ent,
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           (∀ hj : j ∈ lapTuples A₀ N_ent,
             P j (refFullPath hL hd hN r_h hr1 h2rh A₀ φ₀ j (fun a => ((mem_lapTuples.mp hj).1 a).1) ωL ωR B)) then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
        else 0) - G_ref ≤
      ∑ j ∈ lapTuples A₀ N_ent,
        ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             ¬ GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B
          else 0 := by
    dsimp only [G_ref]
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro ωL _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro ωR _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro B _
    have hnn : 0 ≤ edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B :=
      mul_nonneg (mul_nonneg (edgeMass_nonneg hβ hN _) (edgeMass_nonneg hβ hN _))
        (midBitMass_nonneg hβ hN _ _ _ _)
    by_cases hG : GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B
    · simp only [hG, hG.1, true_and, not_true_eq_false, and_false, ite_false, sub_self, le_rfl]
    · by_cases hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B
      · simp only [hG, hM, true_and, false_and, ite_false, sub_zero, not_false_eq_true, ite_true]
        split_ifs
        · exact le_rfl
        · exact hnn
      · simp [hG, hM]
  exact abs_le.mpr ⟨by linarith only [hG_eq, hreal_nn, hreal_le, href_nn, href_le],
    by linarith only [hG_eq, hreal_nn, hreal_le, href_nn, href_le]⟩

/-! ## Section 3: Discrete Multi-Time RW Factorization & Band L/R Product Factorization -/

/-- Shifted middle walk starting at step offset `s₀` (layer `midLayer r_h s₀`). -/
def shiftedMidWalk {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h s₀ : ℕ) (u : Tor d L) (b : Fin K → Bool) : ∀ t : ℕ, t ≤ K → Tor d L
  | 0, _ => u
  | t + 1, ht =>
    let x := shiftedMidWalk hL hd hN r_h s₀ u b t (by omega)
    if b ⟨t, by omega⟩ then mate (layerM hd (midLayer hd hN r_h (s₀ + t))) x else x

lemma shiftedMidWalk_zero {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (r_h : ℕ) (u : Tor d L) (b : Fin K → Bool) (t : ℕ) (ht : t ≤ K) :
    shiftedMidWalk hL hd hN r_h 0 u b t ht = midWalk hL hd hN r_h u b t ht := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [shiftedMidWalk, midWalk, ih (by omega), zero_add]

lemma sum_singleMidMass_shifted_eq_rwSegMat {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ) (r_h s₀ : ℕ) (u v : Tor d L) (K : ℕ) :
    ∑ b : Fin K → Bool,
        (if shiftedMidWalk hL hd hN r_h s₀ u b K le_rfl = v then singleMidMass β N b else 0) =
      rwSegMat (L := L) hd β (midLayer hd hN r_h s₀) K v u := by
  induction K generalizing v with
  | zero =>
    have huniq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext (fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single Fin.elim0 (fun b _ hb => absurd (huniq b) hb) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [shiftedMidWalk, singleMidMass, Finset.univ_eq_empty, Finset.prod_empty, rwSegMat, Matrix.one_apply]
    by_cases h : u = v <;> simp [h, eq_comm]
  | succ K ih =>
    let eFin : (Fin (K + 1) → Bool) ≃ (Fin K → Bool) × Bool :=
      { toFun := fun b => (fun t => b t.castSucc, b (Fin.last K))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun b => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by ext i <;> simp }
    rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type]
    have hwalk_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool) (t : ℕ) (ht : t ≤ K),
        shiftedMidWalk hL hd hN r_h s₀ u (Fin.snoc b₀ lastB) t (by omega) =
          shiftedMidWalk hL hd hN r_h s₀ u b₀ t ht := by
      intro b₀ lastB t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        simp only [shiftedMidWalk, iht (by omega)]
        have hbit : Fin.snoc (α := fun _ => Bool) b₀ lastB ⟨t, by omega⟩ = b₀ ⟨t, by omega⟩ := by
          have : (⟨t, by omega⟩ : Fin (K + 1)) = (⟨t, by omega⟩ : Fin K).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        rw [hbit]
    have hmass_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool),
        singleMidMass β N (Fin.snoc b₀ lastB) = singleMidMass β N b₀ * bitW β N lastB := by
      intro b₀ lastB; unfold singleMidMass; rw [Fin.prod_univ_castSucc]; simp
    have hstep_snoc : ∀ (b₀ : Fin K → Bool) (lastB : Bool),
        shiftedMidWalk hL hd hN r_h s₀ u (Fin.snoc b₀ lastB) (K + 1) le_rfl =
          if lastB then mate (layerM hd (midLayer hd hN r_h (s₀ + K)))
              (shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl)
          else shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl := by
      intro b₀ lastB
      simp only [shiftedMidWalk, hwalk_snoc b₀ lastB K le_rfl]
      have hlast : (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K := rfl
      rw [hlast, Fin.snoc_last]
    have hinner : ∀ b₀ : Fin K → Bool,
        ∑ lastB : Bool,
          (if shiftedMidWalk hL hd hN r_h s₀ u (eFin.symm (b₀, lastB)) (K + 1) le_rfl = v then
            singleMidMass β N (eFin.symm (b₀, lastB)) else 0) =
          singleMidMass β N b₀ *
            rwLayerMat (L := L) hd β (midLayer hd hN r_h (s₀ + K)) v
              (shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl) := by
      intro b₀
      change ∑ lastB : Bool,
          (if shiftedMidWalk hL hd hN r_h s₀ u (Fin.snoc b₀ lastB) (K + 1) le_rfl = v then
            singleMidMass β N (Fin.snoc b₀ lastB) else 0) = _
      simp_rw [hstep_snoc b₀, hmass_snoc b₀]
      rw [Fintype.sum_bool]
      set w := shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl
      set sK := midLayer hd hN r_h (s₀ + K)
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
    have hcyc : cycLayer (midLayer hd hN r_h s₀) K = midLayer hd hN r_h (s₀ + K) := by
      apply Fin.ext; dsimp only [cycLayer, midLayer]
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [rwSegMat, Matrix.mul_apply, hcyc]
    have hgroup : ∑ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (midLayer hd hN r_h (s₀ + K)) v
            (shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl) =
        ∑ w : Tor d L, rwLayerMat (L := L) hd β (midLayer hd hN r_h (s₀ + K)) v w *
          ∑ b₀ : Fin K → Bool, if shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl = w then
            singleMidMass β N b₀ else 0 := by
      have hrew : ∀ b₀ : Fin K → Bool,
          singleMidMass β N b₀ * rwLayerMat (L := L) hd β (midLayer hd hN r_h (s₀ + K)) v
            (shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl) =
          ∑ w : Tor d L, rwLayerMat (L := L) hd β (midLayer hd hN r_h (s₀ + K)) v w *
            if shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl = w then singleMidMass β N b₀ else 0 := by
        intro b₀
        rw [Finset.sum_eq_single (shiftedMidWalk hL hd hN r_h s₀ u b₀ K le_rfl)
          (fun w _ hw => by simp [hw.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [mul_comm]
      simp_rw [hrew]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _; rw [← Finset.mul_sum]
    rw [hgroup]
    apply Finset.sum_congr rfl; intro w _; rw [ih w]

/-- Multi-time discrete RW factorization for `midWalk`: for monotone step indices
`0 = m 0 ≤ m 1 ≤ ... ≤ m K = M`, summing `singleMidMass` over bit sequences hitting `w t`
at step `m t` gives `∏ t, rwSegMat (midLayer (m t)) (m (t+1) - m t) (w (t+1)) (w t)`. -/
theorem sum_singleMidMass_multitime_eq_prod_rwSegMat {d L N K : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ) (r_h : ℕ)
    (m : Fin (K + 1) → ℕ) (hm0 : m 0 = 0) (hm_mono : Monotone m)
    (w : Fin (K + 1) → Tor d L) :
    ∑ b : Fin (m (Fin.last K)) → Bool,
        (if ∀ t : Fin K, midWalk hL hd hN r_h (w 0) b (m t.succ)
            (hm_mono (Fin.le_last t.succ)) = w t.succ then
          singleMidMass β N b else 0) =
      ∏ t : Fin K, rwSegMat (L := L) hd β (midLayer hd hN r_h (m t.castSucc))
        (m t.succ - m t.castSucc) (w t.succ) (w t.castSucc) := by
  induction K with
  | zero =>
    have hlast : m (Fin.last 0) = 0 := hm0
    have hno : ∀ i : Fin (m (Fin.last 0)), False := fun i =>
      Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hlast)
    let b₀ : Fin (m (Fin.last 0)) → Bool := fun i => (hno i).elim
    have huniq : ∀ b : Fin (m (Fin.last 0)) → Bool, b = b₀ := fun b =>
      funext fun i => (hno i).elim
    have hcard : Fintype.card (Fin (m (Fin.last 0))) = 0 := by rw [Fintype.card_fin, hlast]
    have hempty : (Finset.univ : Finset (Fin (m (Fin.last 0)))) = ∅ :=
      Finset.card_eq_zero.mp (by simpa using hcard)
    rw [Finset.sum_eq_single b₀ (fun b _ hne => absurd (huniq b) hne) (fun h => absurd (Finset.mem_univ _) h)]
    simp [singleMidMass, hempty]
  | succ K ih =>
    let m' : Fin (K + 1) → ℕ := fun i => m i.castSucc
    let w' : Fin (K + 1) → Tor d L := fun i => w i.castSucc
    have hm'0 : m' 0 = 0 := hm0
    have hm'_mono : Monotone m' := fun a b hab => hm_mono (Fin.castSucc_le_castSucc_iff.mpr hab)
    set M₁ := m (Fin.last K).castSucc
    set M₂ := m (Fin.last (K + 1))
    have hM12 : M₁ ≤ M₂ := hm_mono (Fin.le_last _)
    set Δ := M₂ - M₁
    have hMsum : M₁ + Δ = M₂ := Nat.add_sub_cancel' hM12
    let eSplit : (Fin M₂ → Bool) ≃ (Fin M₁ → Bool) × (Fin Δ → Bool) :=
      { toFun := fun b => (fun i => b ⟨i.val, lt_of_lt_of_le i.isLt hM12⟩,
                           fun j => b ⟨M₁ + j.val, by omega⟩)
        invFun := fun p => fun i =>
          if hi : i.val < M₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - M₁, by omega⟩
        left_inv := fun b => by
          funext i; by_cases hi : i.val < M₁
          · simp only [hi, dite_true]
          · simp only [hi, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p => by
          apply Prod.ext
          · funext i; simp only [i.isLt, dite_true]
          · funext j
            have hnot : ¬ M₁ + j.val < M₁ := by omega
            simp only [hnot, dite_false]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
    have hmass_split : ∀ (b₁ : Fin M₁ → Bool) (b₂ : Fin Δ → Bool),
        singleMidMass β N (eSplit.symm (b₁, b₂)) = singleMidMass β N b₁ * singleMidMass β N b₂ := by
      intro b₁ b₂
      unfold singleMidMass
      let f : ℕ → ℝ := fun k => if hk : k < M₂ then bitW β N (eSplit.symm (b₁, b₂) ⟨k, hk⟩) else 1
      have h1 : ∏ i : Fin M₂, bitW β N (eSplit.symm (b₁, b₂) i) = ∏ k ∈ Finset.range M₂, f k := by
        rw [← Fin.prod_univ_eq_prod_range f M₂]
        apply Finset.prod_congr rfl; intro i _; simp [f, i.isLt]
      rw [h1, ← hMsum, Finset.prod_range_add]
      congr 1
      · let f₁ : ℕ → ℝ := fun k => if hk : k < M₁ then bitW β N (b₁ ⟨k, hk⟩) else 1
        have hf₁ : ∏ i : Fin M₁, bitW β N (b₁ i) = ∏ k ∈ Finset.range M₁, f₁ k := by
          rw [← Fin.prod_univ_eq_prod_range f₁ M₁]
          apply Finset.prod_congr rfl; intro i _; simp [f₁, i.isLt]
        rw [hf₁]
        apply Finset.prod_congr rfl; intro k hk
        have hk1 : k < M₁ := Finset.mem_range.mp hk
        have hk2 : k < M₂ := lt_of_lt_of_le hk1 hM12
        simp [f, f₁, hk1, hk2, eSplit]
      · let f₂ : ℕ → ℝ := fun k => if hk : k < Δ then bitW β N (b₂ ⟨k, hk⟩) else 1
        have hf₂ : ∏ i : Fin Δ, bitW β N (b₂ i) = ∏ k ∈ Finset.range Δ, f₂ k := by
          rw [← Fin.prod_univ_eq_prod_range f₂ Δ]
          apply Finset.prod_congr rfl; intro i _; simp [f₂, i.isLt]
        rw [hf₂]
        apply Finset.prod_congr rfl; intro k hk
        have hkΔ : k < Δ := Finset.mem_range.mp hk
        have hk2 : M₁ + k < M₂ := by omega
        have hnot : ¬ M₁ + k < M₁ := by omega
        simp [f, f₂, hkΔ, hk2, hnot, eSplit]
    have hwalk_pref : ∀ (b₁ : Fin M₁ → Bool) (b₂ : Fin Δ → Bool) (k : ℕ) (hk : k ≤ M₁),
        midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k (hk.trans hM12) =
          midWalk hL hd hN r_h (w 0) b₁ k hk := by
      intro b₁ b₂ k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [midWalk, ihk (by omega)]
        have hklt : k < M₁ := by omega
        simp [eSplit, hklt]
    have hwalk_suff : ∀ (b₁ : Fin M₁ → Bool) (b₂ : Fin Δ → Bool) (k : ℕ) (hk : k ≤ Δ),
        midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (M₁ + k) (by omega) =
          shiftedMidWalk hL hd hN r_h M₁ (midWalk hL hd hN r_h (w 0) b₁ M₁ le_rfl) b₂ k hk := by
      intro b₁ b₂ k hk
      induction k with
      | zero =>
        simp only [Nat.add_zero, shiftedMidWalk]
        exact hwalk_pref b₁ b₂ M₁ le_rfl
      | succ k ihk =>
        have hrec : midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (M₁ + k) (by omega) =
            shiftedMidWalk hL hd hN r_h M₁ (midWalk hL hd hN r_h (w 0) b₁ M₁ le_rfl) b₂ k (by omega) :=
          ihk (by omega)
        have hnot : ¬ M₁ + k < M₁ := by omega
        have hbit : eSplit.symm (b₁, b₂) ⟨M₁ + k, by omega⟩ = b₂ ⟨k, by omega⟩ := by
          change (if hi : M₁ + k < M₁ then b₁ ⟨M₁ + k, hi⟩ else b₂ ⟨M₁ + k - M₁, by omega⟩) = b₂ ⟨k, by omega⟩
          rw [dif_neg hnot]
          congr 1; apply Fin.ext; dsimp only; omega
        change midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) ((M₁ + k) + 1) (by omega) = _
        rw [midWalk, shiftedMidWalk, hrec, hbit]
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hcond : ∀ (b₁ : Fin M₁ → Bool) (b₂ : Fin Δ → Bool),
        (∀ t : Fin (K + 1), midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m t.succ)
            (hm_mono (Fin.le_last t.succ)) = w t.succ) ↔
        ((∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
            (hm'_mono (Fin.le_last t.succ)) = w' t.succ) ∧
         shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1))) := by
      intro b₁ b₂
      constructor
      · intro h
        have h1 : ∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
            (hm'_mono (Fin.le_last t.succ)) = w' t.succ := by
          intro t
          have ht := h t.castSucc
          have hle : m' t.succ ≤ M₁ := hm'_mono (Fin.le_last t.succ)
          have hpf := hwalk_pref b₁ b₂ (m' t.succ) hle
          have hsc : t.castSucc.succ = t.succ.castSucc := (Fin.succ_castSucc t).symm
          have hmc : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ M₂) (hk₂ : k₂ ≤ M₂), k₁ = k₂ →
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k₁ hk₁ =
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k₂ hk₂ := by
            rintro k₁ _ hk₁ hk₂ rfl; rfl
          have h1' : midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m' t.succ) (hle.trans hM12) =
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m t.castSucc.succ) (hm_mono (Fin.le_last _)) :=
            hmc _ _ _ _ (congrArg m hsc.symm)
          have hw0 : w' 0 = w 0 := rfl
          rw [hw0, ← hpf, h1', ht, hsc]
        refine ⟨h1, ?_⟩
        have hlast_eq : midWalk hL hd hN r_h (w 0) b₁ M₁ le_rfl = w (Fin.last K).castSucc := by
          cases K with
          | zero =>
            have hM10 : M₁ = 0 := hm0
            have : ∀ k (hk : k ≤ M₁), k = 0 → midWalk hL hd hN r_h (w 0) b₁ k hk = w 0 := by
              intro k hk hk0; subst hk0; rfl
            exact this M₁ le_rfl hM10
          | succ K' =>
            have htl := h1 (Fin.last K')
            simpa [m', w', M₁, Fin.succ_last] using htl
        have h2 := h (Fin.last K)
        have hsf := hwalk_suff b₁ b₂ Δ le_rfl
        rw [hlast_eq] at hsf
        have hsucc : (Fin.last K).succ = Fin.last (K + 1) := Fin.succ_last K
        have haddM : M₁ + Δ = m (Fin.last K).succ := by rw [hsucc]; exact hMsum
        have hsf' : midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m (Fin.last K).succ)
            (hm_mono (Fin.le_last _)) =
            shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl := by
          have : ∀ (k' : ℕ) (hk' : k' ≤ M₂), k' = M₁ + Δ →
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k' hk' =
              shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl := by
            rintro _ _ rfl; exact hsf
          exact this _ _ haddM.symm
        rw [← hsf', h2, hsucc]
      · rintro ⟨h1, h2⟩ t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · have hlast_eq : midWalk hL hd hN r_h (w 0) b₁ M₁ le_rfl = w (Fin.last K).castSucc := by
            cases K with
            | zero =>
              have hM10 : M₁ = 0 := hm0
              have : ∀ k (hk : k ≤ M₁), k = 0 → midWalk hL hd hN r_h (w 0) b₁ k hk = w 0 := by
                intro k hk hk0; subst hk0; rfl
              exact this M₁ le_rfl hM10
            | succ K' =>
              have htl := h1 (Fin.last K')
              simpa [m', w', M₁, Fin.succ_last] using htl
          have hsf := hwalk_suff b₁ b₂ Δ le_rfl
          rw [hlast_eq] at hsf
          have hsucc : (Fin.last K).succ = Fin.last (K + 1) := Fin.succ_last K
          rw [hsucc]
          have hsf' : midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m (Fin.last (K + 1)))
              (hm_mono (Fin.le_last _)) =
              shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl := by
            have : ∀ (k' : ℕ) (hk' : k' ≤ M₂), k' = M₁ + Δ →
                midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k' hk' =
                shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl := by
              rintro _ _ rfl; exact hsf
            exact this _ _ hMsum.symm
          rw [hsf', h2]
        · have hle : m' t'.succ ≤ M₁ := hm'_mono (Fin.le_last t'.succ)
          have hpf := hwalk_pref b₁ b₂ (m' t'.succ) hle
          have ht' := h1 t'
          have hsc : t'.castSucc.succ = t'.succ.castSucc := (Fin.succ_castSucc t').symm
          have hmc : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ M₂) (hk₂ : k₂ ≤ M₂), k₁ = k₂ →
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k₁ hk₁ =
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) k₂ hk₂ := by
            rintro k₁ _ hk₁ hk₂ rfl; rfl
          have h1' : midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m t'.castSucc.succ) (hm_mono (Fin.le_last _)) =
              midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m' t'.succ) (hle.trans hM12) :=
            hmc _ _ _ _ (congrArg m hsc)
          have hw0 : w 0 = w' 0 := rfl
          rw [h1', hpf, hw0, ht', hsc]
    have hstep_sum : ∀ b₁ : Fin M₁ → Bool,
        (∑ b₂ : Fin Δ → Bool,
          if ∀ t : Fin (K + 1), midWalk hL hd hN r_h (w 0) (eSplit.symm (b₁, b₂)) (m t.succ)
              (hm_mono (Fin.le_last t.succ)) = w t.succ then
            singleMidMass β N (eSplit.symm (b₁, b₂)) else 0) =
        (if ∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
            (hm'_mono (Fin.le_last t.succ)) = w' t.succ then singleMidMass β N b₁ else 0) *
        rwSegMat (L := L) hd β (midLayer hd hN r_h M₁) Δ (w (Fin.last (K + 1))) (w (Fin.last K).castSucc) := by
      intro b₁
      simp_rw [hcond b₁, hmass_split b₁]
      by_cases h1 : ∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
          (hm'_mono (Fin.le_last t.succ)) = w' t.succ
      · have hcond' : ∀ b₂ : Fin Δ → Bool,
            ((∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
              (hm'_mono (Fin.le_last t.succ)) = w' t.succ) ∧
              shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1))) ↔
            shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1)) :=
          fun _ => and_iff_right h1
        simp_rw [hcond', if_pos h1]
        have hpull : (∑ b₂ : Fin Δ → Bool,
            if shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1)) then
              singleMidMass β N b₁ * singleMidMass β N b₂ else 0) =
            singleMidMass β N b₁ * ∑ b₂ : Fin Δ → Bool,
              if shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1)) then
                singleMidMass β N b₂ else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₂ _; split_ifs <;> ring
        rw [hpull, sum_singleMidMass_shifted_eq_rwSegMat]
      · have hcond' : ∀ b₂ : Fin Δ → Bool,
            ¬ ((∀ t : Fin K, midWalk hL hd hN r_h (w' 0) b₁ (m' t.succ)
              (hm'_mono (Fin.le_last t.succ)) = w' t.succ) ∧
              shiftedMidWalk hL hd hN r_h M₁ (w (Fin.last K).castSucc) b₂ Δ le_rfl = w (Fin.last (K + 1))) :=
          fun _ h => h1 h.1
        simp_rw [if_neg (hcond' _), if_neg h1, Finset.sum_const_zero, zero_mul]
    simp_rw [hstep_sum, ← Finset.sum_mul]
    rw [ih m' hm'0 hm'_mono w', Fin.prod_univ_castSucc]
    congr 1

/-- Product-measure factorization of Band L (`round < r_h`) and Band R (`N - r_h ≤ round`)
under `edgeMass β` whenever `2 * r_h ≤ N`. -/
theorem edgeExp_bandLR_factor {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ)
    {r_h : ℕ} (h2rh : 2 * r_h ≤ N)
    (F : EdgeCfg d L N hd → EdgeCfg d L N hd → ℝ)
    (hFL : ∀ ω₁ ω₂ ωR, (∀ e : EdgeSw d L N hd, roundOf e.1.1 < r_h → ω₁ e = ω₂ e) →
      F ω₁ ωR = F ω₂ ωR)
    (hFR : ∀ ωL ω₁ ω₂, (∀ e : EdgeSw d L N hd, N - r_h ≤ roundOf e.1.1 → ω₁ e = ω₂ e) →
      F ωL ω₁ = F ωL ω₂) :
    ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * F ωe ωe =
      ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
        edgeMass β ωL * edgeMass β ωR * F ωL ωR := by
  let SL : EdgeSw d L N hd → Prop := fun e => roundOf e.1.1 < r_h
  let SR : EdgeSw d L N hd → Prop := fun e => N - r_h ≤ roundOf e.1.1
  have hdisj : ∀ e : EdgeSw d L N hd, ¬ (SL e ∧ SR e) := by
    intro e ⟨h1, h2⟩; dsimp only [SL, SR] at h1 h2; omega
  let Φ : EdgeCfg d L N hd × EdgeCfg d L N hd → EdgeCfg d L N hd × EdgeCfg d L N hd := fun p =>
    (fun e => if SR e then p.2 e else p.1 e,
     fun e => if SR e then p.1 e else p.2 e)
  have hΦ_invol : ∀ p, Φ (Φ p) = p := by
    intro ⟨ω₁, ω₂⟩; apply Prod.ext <;> funext e <;> by_cases h : SR e <;> simp [Φ, h]
  have hΦ_mass : ∀ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
      edgeMass β (Φ p).1 * edgeMass β (Φ p).2 = edgeMass β p.1 * edgeMass β p.2 := by
    intro ⟨ω₁, ω₂⟩; unfold edgeMass
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    by_cases h : SR e <;> simp [Φ, h, mul_comm]
  have hΦ_F : ∀ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
      F (Φ p).1 (Φ p).1 = F p.1 p.2 := by
    intro ⟨ω₁, ω₂⟩
    have h1 : F (Φ (ω₁, ω₂)).1 (Φ (ω₁, ω₂)).1 = F ω₁ (Φ (ω₁, ω₂)).1 :=
      hFL _ _ _ (fun e heL => by
        have hnotR : ¬ SR e := fun heR => hdisj e ⟨heL, heR⟩
        simp [Φ, hnotR])
    have h2 : F ω₁ (Φ (ω₁, ω₂)).1 = F ω₁ ω₂ :=
      hFR _ _ _ (fun e heR => by
        have hSR : SR e := heR
        simp only [Φ, hSR, ite_true])
    exact h1.trans h2
  calc ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * F ωe ωe
      = ∑ ωe : EdgeCfg d L N hd, (edgeMass β ωe * F ωe ωe) *
          (∑ ω₂ : EdgeCfg d L N hd, edgeMass β ω₂) := by
        simp_rw [sum_edgeMass_eq_one (L := L), mul_one]
    _ = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd, edgeMass β p.1 * edgeMass β p.2 * F p.1 p.1 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro ω₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω₂ _; ring
    _ = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd,
          edgeMass β (Φ p).1 * edgeMass β (Φ p).2 * F (Φ p).1 (Φ p).1 := by
        refine (Finset.sum_bij (fun p _ => Φ p)
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ h => by rw [← hΦ_invol p₁, ← hΦ_invol p₂, h])
          (fun q _ => ⟨Φ q, Finset.mem_univ _, hΦ_invol q⟩)
          (fun _ _ => rfl)).symm
    _ = ∑ p : EdgeCfg d L N hd × EdgeCfg d L N hd, edgeMass β p.1 * edgeMass β p.2 * F p.1 p.2 := by
        apply Finset.sum_congr rfl; intro p _; rw [hΦ_mass, hΦ_F]
    _ = ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd,
          edgeMass β ωL * edgeMass β ωR * F ωL ωR := Fintype.sum_prod_type _

end
end TothJBE
