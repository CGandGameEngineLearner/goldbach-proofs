import Mathlib
import Conjectures.EdgePublic.TothKilledPropagation
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat

open scoped BigOperators Matrix Classical

namespace TothOCW
noncomputable section

/-! ## Section 5: Merged-switch confined exit bound (`TothKilledPropagation` part 1) -/

/-- Merged single-layer transition using `ω'` on open pairs of `ω`, and `ω` on used pairs. -/
def mergedStep {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (s : Fin (numLayers d N)) (z : Tor d L) :
    Tor d L :=
  if z ∉ blockedAtLayer hL hd hN P s ω ∧ mate (layerM hd s) z ∉ blockedAtLayer hL hd hN P s ω then
    layerPerm hL hd ω' s z
  else
    layerPerm hL hd ω s z

/-- Merged trajectory starting from `x` at layer `s_start`. -/
def extSegBoxSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => extLayerBox hL hd hN β P ω x₀ A (lay k) * extSegBoxSeq hL hd hN β P ω x₀ A lay k

lemma extSegBox_eq_seq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) (K : ℕ) :
    extSegBox hL hd hN β P ω x₀ A s_start K =
      extSegBoxSeq hL hd hN β P ω x₀ A (cycLayer s_start) K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    change extLayerBox hL hd hN β P ω x₀ A (cycLayer s_start k) * extSegBox hL hd hN β P ω x₀ A s_start k =
      extLayerBox hL hd hN β P ω x₀ A (cycLayer s_start k) * extSegBoxSeq hL hd hN β P ω x₀ A (cycLayer s_start) k
    rw [ih]

lemma extSegBox_transpose_eq_seq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) (K : ℕ) :
    (extSegBox hL hd hN β P ω x₀ A s_start K)ᵀ =
      extSegBoxSeq hL hd hN β P ω x₀ A (fun k => cycLayer s_start (K - 1 - k)) K := by
  have hgen : ∀ m ≤ K,
      extSegBoxSeq hL hd hN β P ω x₀ A (fun k => cycLayer s_start (K - 1 - k)) m =
        (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (K - m)) m)ᵀ := by
    intro m
    induction m with
    | zero => intro _; simp [extSegBoxSeq, extSegBox]
    | succ m ih =>
      intro hm
      change extLayerBox hL hd hN β P ω x₀ A (cycLayer s_start (K - 1 - m)) *
          extSegBoxSeq hL hd hN β P ω x₀ A (fun k => cycLayer s_start (K - 1 - k)) m = _
      rw [ih (by omega), ← extLayerBox_symm hL hd hN β P ω x₀ A (cycLayer s_start (K - 1 - m)),
        ← Matrix.transpose_mul]
      congr 1
      have h1 : K - 1 - m = K - (m + 1) := by omega
      have h2 : cycLayer (cycLayer s_start (K - (m + 1))) 1 = cycLayer s_start (K - m) := by
        apply Fin.ext
        simp only [cycLayer, Nat.mod_add_mod]
        congr 1; omega
      have h3 : extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (K - (m + 1))) (1 + m) =
          extSegBox hL hd hN β P ω x₀ A (cycLayer (cycLayer s_start (K - (m + 1))) 1) m *
          extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (K - (m + 1))) 1 :=
        extSegBox_add hL hd hN β P ω x₀ A (cycLayer s_start (K - (m + 1))) 1 m
      have hone : extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (K - (m + 1))) 1 =
          extLayerBox hL hd hN β P ω x₀ A (cycLayer s_start (K - (m + 1))) := by
        simp [extSegBox, cycLayer_zero]
      rw [h2, hone] at h3
      rw [h1, ← h3, Nat.add_comm]
  simpa [cycLayer_zero] using (hgen K le_rfl).symm

/-- Merged trajectory along a general layer schedule `lay`. -/
def mergedWalkSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (lay : ℕ → Fin (numLayers d N))
    (x : Tor d L) : ℕ → Tor d L
  | 0 => x
  | k + 1 => mergedStep hL hd hN P ω ω' (lay k) (mergedWalkSeq hL hd hN P ω ω' lay x k)

/-- Merged trajectory starting from `x` at layer `s_start`. -/
def mergedWalk {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (s_start : Fin (numLayers d N))
    (x : Tor d L) : ℕ → Tor d L :=
  mergedWalkSeq hL hd hN P ω ω' (cycLayer s_start) x

/-- Event that `mergedWalk` remains in `boxT x₀ A` for all steps `0 ≤ k ≤ K`. -/
def staysInBoxSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (x : Tor d L) (K : ℕ) : Prop :=
  ∀ k ≤ K, mergedWalkSeq hL hd hN P ω ω' lay x k ∈ boxT x₀ A

/-- Event that `mergedWalk` remains in `boxT x₀ A` for all steps `0 ≤ k ≤ K`. -/
def staysInBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (ω ω' : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) (x : Tor d L) (K : ℕ) : Prop :=
  staysInBoxSeq hL hd hN P ω ω' x₀ A (cycLayer s_start) x K

/-- Exit mass of `extSegBoxSeq` from `boxT x₀ A` in `K` layers starting at `x`. -/
def exitMassSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (K : ℕ) (x : Tor d L) : ℝ :=
  1 - ∑ y ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay K y x

/-- Exit mass of the `extSegMat` kernel from `boxT x₀ A` in `K` layers starting at `x`. -/
def exitMass {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) : ℝ :=
  1 - ∑ y ∈ boxT x₀ A, extSegBox hL hd hN β P ω x₀ A s_start K y x

/-- Backward exit mass of `(extSegBox)ᵀ` from `boxT x₀ A` in `K` layers starting at `x`. -/
def exitMassBwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) : ℝ :=
  1 - ∑ y ∈ boxT x₀ A, (extSegBox hL hd hN β P ω x₀ A s_start K)ᵀ y x

lemma exitMassBwd_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s_start : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) :
    0 ≤ exitMassBwd hL hd hN β P ω x₀ A s_start K x := by
  unfold exitMassBwd
  have h1 : ∑ y ∈ boxT x₀ A, (extSegBox hL hd hN β P ω x₀ A s_start K)ᵀ y x ≤
      ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s_start K x y :=
    Finset.sum_le_univ_sum_of_nonneg (fun y => extSegBox_nonneg hL hd hN hβ P ω x₀ A s_start K x y)
  linarith [extSegBox_row_sum_le hL hd hN hβ P ω x₀ A s_start K x]

lemma exitMass_nonneg {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s_start : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) :
    0 ≤ exitMass hL hd hN β P ω x₀ A s_start K x := by
  unfold exitMass
  have h1 : ∑ y ∈ boxT x₀ A, extSegBox hL hd hN β P ω x₀ A s_start K y x ≤
      ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s_start K y x :=
    Finset.sum_le_univ_sum_of_nonneg (fun y => extSegBox_nonneg hL hd hN hβ P ω x₀ A s_start K y x)
  linarith [extSegBox_col_sum_le hL hd hN hβ P ω x₀ A s_start K x]

private lemma cycLayer_inj_of_lt {d N : ℕ} (s : Fin (numLayers d N)) {a b : ℕ}
    (ha : a < numLayers d N) (hb : b < numLayers d N) (h : cycLayer s a = cycLayer s b) : a = b := by
  have hval := congrArg Fin.val h
  simp only [cycLayer] at hval
  have hs := s.isLt
  have hma : (s.val + a) % numLayers d N =
      if s.val + a < numLayers d N then s.val + a else s.val + a - numLayers d N := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s.val + a = numLayers d N + (s.val + a - numLayers d N) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmb : (s.val + b) % numLayers d N =
      if s.val + b < numLayers d N then s.val + b else s.val + b - numLayers d N := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : s.val + b = numLayers d N + (s.val + b - numLayers d N) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hma, hmb] at hval
  split_ifs at hval <;> omega

/-- Exact representation of `extSegBox` as `ω'`-probability of `mergedWalk` (for `K ≤ numLayers d N`). -/
lemma extSegBoxSeq_eq_cfgProb_mergedWalkSeq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (_hβ : 0 < β) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) {K : ℕ} (hlay : ∀ a b, a < K → b < K → lay a = lay b → a = b)
    (x y : Tor d L) (hx : x ∈ boxT x₀ A) (hy : y ∈ boxT x₀ A) :
    extSegBoxSeq hL hd hN β P ω x₀ A lay K y x =
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
        staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧
        mergedWalkSeq hL hd hN P ω ω' lay x K = y) := by
  induction K generalizing y with
  | zero =>
    have hsum1 : ∑ ω' : SwCfg d L N hd, cfgMass β q ω' = 1 := by
      unfold cfgMass
      rw [← Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
        if b then swProb β q j else 1 - swProb β q j)]
      exact Finset.prod_eq_one (fun j _ => by simp)
    unfold extSegBoxSeq cfgProb staysInBoxSeq mergedWalkSeq
    by_cases hxy : y = x
    · subst hxy
      simp only [Matrix.one_apply_eq]
      rw [← hsum1]
      apply Finset.sum_congr rfl; intro ω' _
      have hst : staysInBoxSeq hL hd hN P ω ω' x₀ A lay y 0 := by
        intro k hk; rw [Nat.le_zero.mp hk]; exact hx
      simp [staysInBoxSeq] at hst
      simp [hx]
    · simp only [Matrix.one_apply_ne hxy]
      symm; apply Finset.sum_eq_zero; intro ω' _
      simp [Ne.symm hxy]
  | succ K ih =>
    have hsplit_z : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
        staysInBoxSeq hL hd hN P ω ω' x₀ A lay x (K + 1) ∧
        mergedWalkSeq hL hd hN P ω ω' lay x (K + 1) = y) =
        ∑ z ∈ boxT x₀ A, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
          staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧
          mergedWalkSeq hL hd hN P ω ω' lay x K = z ∧
          mergedStep hL hd hN P ω ω' (lay K) z = y) := by
      unfold cfgProb
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω' _
      by_cases hstK : staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K
      · set z₀ := mergedWalkSeq hL hd hN P ω ω' lay x K
        have hz₀_in : z₀ ∈ boxT x₀ A := hstK K le_rfl
        rw [Finset.sum_eq_single z₀]
        · have hiff : (staysInBoxSeq hL hd hN P ω ω' x₀ A lay x (K + 1) ∧
              mergedWalkSeq hL hd hN P ω ω' lay x (K + 1) = y) ↔
              (staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧ z₀ = z₀ ∧
              mergedStep hL hd hN P ω ω' (lay K) z₀ = y) := by
            constructor
            · rintro ⟨hst1, hlast⟩
              exact ⟨hstK, rfl, hlast⟩
            · rintro ⟨_, _, hlast⟩
              refine ⟨?_, hlast⟩
              intro k hk
              by_cases hkK : k ≤ K
              · exact hstK k hkK
              · have : k = K + 1 := by omega
                subst this; change mergedStep hL hd hN P ω ω' (lay K) z₀ ∈ boxT x₀ A
                rw [hlast]; exact hy
          exact ite_eq_ite_of_iff hiff (fun _ => rfl) (fun _ => rfl)
        · intro z _ hne; simp [z₀, Ne.symm hne]
        · intro h; exact absurd hz₀_in h
      · have hnot1 : ¬ staysInBoxSeq hL hd hN P ω ω' x₀ A lay x (K + 1) :=
          fun h => hstK (fun k hk => h k (by omega))
        simp [hnot1, hstK]
    rw [hsplit_z]
    change (extLayerBox hL hd hN β P ω x₀ A (lay K) *
      extSegBoxSeq hL hd hN β P ω x₀ A lay K) y x = _
    rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := boxT x₀ A) (Finset.subset_univ _)]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [ih (fun a b ha hb h => hlay a b (by omega) (by omega) h) z hz]
      set sK := lay K
      set jz : SwIdx d L N hd := Sum.inl (edgeSwOf hL hd sK z)
      -- `mergedWalk ... k` for `k ≤ K` does NOT depend on bit `jz` (since `sK ≠ lay k` for `k < K`)!
      have hwalk_indep : ∀ (ω₁ ω₂ : SwCfg d L N hd),
          (∀ j, j ≠ jz → ω₁ j = ω₂ j) →
          ∀ k ≤ K, mergedWalkSeq hL hd hN P ω ω₁ lay x k = mergedWalkSeq hL hd hN P ω ω₂ lay x k := by
        intro ω₁ ω₂ hagree k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          change mergedStep hL hd hN P ω ω₁ (lay k) _ =
            mergedStep hL hd hN P ω ω₂ (lay k) _
          rw [ihk (by omega)]
          unfold mergedStep
          split_ifs
          · unfold layerPerm
            have hne_lay : lay k ≠ sK := by
              intro heq
              have := hlay k K (by omega) (by omega) heq
              omega
            have hne_sw : (Sum.inl (edgeSwOf hL hd (lay k)
                (mergedWalkSeq hL hd hN P ω ω₂ lay x k)) : SwIdx d L N hd) ≠ jz := by
              intro h; injection h with h'
              have hlay1 : (edgeSwOf hL hd (lay k)
                  (mergedWalkSeq hL hd hN P ω ω₂ lay x k)).1.1 = sK := by
                rw [h']; unfold edgeSwOf; split_ifs <;> rfl
              have hlay2 : (edgeSwOf hL hd (lay k)
                  (mergedWalkSeq hL hd hN P ω ω₂ lay x k)).1.1 = lay k := by
                unfold edgeSwOf; split_ifs <;> rfl
              exact hne_lay (hlay2.symm.trans hlay1)
            dsimp only [Equiv.coe_fn_mk]
            rw [hagree _ hne_sw]
          · rfl
      -- Factor `cfgProb` over bit `jz` via `Finset.sum_filter_add_sum_filter_not` + `Function.update`:
      let E_K : SwCfg d L N hd → Prop := fun ω' =>
        staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧
        mergedWalkSeq hL hd hN P ω ω' lay x K = z
      let massRest : SwCfg d L N hd → ℝ := fun ω' =>
        ∏ j ∈ Finset.univ.erase jz, if ω' j then swProb β q j else 1 - swProb β q j
      have hfac_mass : ∀ ω' : SwCfg d L N hd,
          cfgMass β q ω' = (if ω' jz then pEdge β N else 1 - pEdge β N) * massRest ω' := by
        intro ω'
        unfold cfgMass massRest
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jz)]
        simp [swProb, jz]
      have hE_upd : ∀ ω' : SwCfg d L N hd, ∀ b : Bool, E_K (Function.update ω' jz b) ↔ E_K ω' := by
        intro ω' b
        have hag : ∀ j, j ≠ jz → Function.update ω' jz b j = ω' j := fun j hj => Function.update_of_ne hj _ _
        have hw := hwalk_indep _ _ hag
        simp only [E_K, staysInBoxSeq]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun k hk => ?_, ?_⟩
        · rw [← hw k hk]; exact h1 k hk
        · rw [← hw K le_rfl]; exact h2
        · rw [hw k hk]; exact h1 k hk
        · rw [hw K le_rfl]; exact h2
      have hrest_upd : ∀ ω' : SwCfg d L N hd, ∀ b : Bool,
          massRest (Function.update ω' jz b) = massRest ω' := by
        intro ω' b
        unfold massRest
        apply Finset.prod_congr rfl; intro j hj
        have hne : j ≠ jz := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hne]
      let S_false : Finset (SwCfg d L N hd) := Finset.univ.filter (fun ω' => ω' jz = false)
      let S_true : Finset (SwCfg d L N hd) := Finset.univ.filter (fun ω' => ω' jz = true)
      have hsplit_sum : ∀ f : SwCfg d L N hd → ℝ,
          ∑ ω' : SwCfg d L N hd, f ω' = (∑ ω' ∈ S_true, f ω') + ∑ ω' ∈ S_false, f ω' := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω' : SwCfg d L N hd => ω' jz = true)]
        refine congrArg ((∑ ω' ∈ S_true, f ω') + ·) (Finset.sum_congr ?_ (fun _ _ => rfl))
        ext ω'; simp [S_false]
      let M_rest : ℝ := ∑ ω' ∈ S_false, if E_K ω' then massRest ω' else 0
      have hT_eq : ∑ ω' ∈ S_true, (if E_K ω' then massRest ω' else 0) = M_rest := by
        refine Finset.sum_nbij (fun ω' => Function.update ω' jz false) ?_ ?_ ?_ ?_
        · intro ω' _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro a ha b hb hab
          have ha' : a jz = true := (Finset.mem_filter.mp ha).2
          have hb' : b jz = true := (Finset.mem_filter.mp hb).2
          funext j
          by_cases hj : j = jz
          · subst hj; rw [ha', hb']
          · have h1 := congrFun hab j
            dsimp only at h1
            rwa [Function.update_of_ne hj, Function.update_of_ne hj] at h1
        · intro ω' hω'
          have hbf : ω' jz = false := (Finset.mem_filter.mp hω').2
          refine ⟨Function.update ω' jz true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
          funext j
          by_cases hj : j = jz
          · subst hj; simp [hbf]
          · simp [Function.update_of_ne hj]
        · intro ω' _
          rw [hrest_upd ω' false]
          exact ite_eq_ite_of_iff (hE_upd ω' false).symm (fun _ => rfl) (fun _ => rfl)
      have hprob_K : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
          staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧
          mergedWalkSeq hL hd hN P ω ω' lay x K = z) = M_rest := by
        unfold cfgProb
        rw [hsplit_sum]
        have hT : (∑ ω' ∈ S_true, if E_K ω' then cfgMass β q ω' else 0) = pEdge β N * M_rest := by
          rw [← hT_eq, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω' hω'
          have ht : ω' jz = true := (Finset.mem_filter.mp hω').2
          rw [hfac_mass ω', ht]; simp only [ite_true, mul_ite, mul_zero]
        have hF : (∑ ω' ∈ S_false, if E_K ω' then cfgMass β q ω' else 0) = (1 - pEdge β N) * M_rest := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω' hω'
          have hf : ω' jz = false := (Finset.mem_filter.mp hω').2
          rw [hfac_mass ω', hf]; simp only [Bool.false_eq_true, ite_false, mul_ite, mul_zero]
        trans ((∑ ω' ∈ S_true, if E_K ω' then cfgMass β q ω' else 0) +
          ∑ ω' ∈ S_false, if E_K ω' then cfgMass β q ω' else 0)
        · refine congrArg₂ (· + ·) ?_ ?_ <;>
            (apply Finset.sum_congr rfl; intro ω' _; exact ite_eq_ite_of_iff Iff.rfl (fun _ => rfl) (fun _ => rfl))
        rw [hT, hF]; ring
      have hprob_K1 : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
          staysInBoxSeq hL hd hN P ω ω' x₀ A lay x K ∧
          mergedWalkSeq hL hd hN P ω ω' lay x K = z ∧
          mergedStep hL hd hN P ω ω' sK z = y) =
          extLayerMat hL hd hN β P ω sK y z * M_rest := by
        unfold cfgProb
        rw [hsplit_sum]
        have hstep_val : ∀ (ω' : SwCfg d L N hd),
            mergedStep hL hd hN P ω ω' sK z =
              if z ∉ blockedAtLayer hL hd hN P sK ω ∧
                  mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω then
                if ω' jz then mate (layerM hd sK) z else z
              else layerPerm hL hd ω sK z := by
          intro ω'; unfold mergedStep layerPerm; rfl
        let E_K1 : SwCfg d L N hd → Prop := fun ω' => E_K ω' ∧ mergedStep hL hd hN P ω ω' sK z = y
        have hT : (∑ ω' ∈ S_true, if E_K1 ω' then cfgMass β q ω' else 0) =
            (if (if z ∉ blockedAtLayer hL hd hN P sK ω ∧
                  mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω then
                mate (layerM hd sK) z else layerPerm hL hd ω sK z) = y then pEdge β N else 0) * M_rest := by
          rw [← hT_eq, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω' hω'
          have ht : ω' jz = true := (Finset.mem_filter.mp hω').2
          simp only [E_K1, hstep_val ω', hfac_mass ω', ht, ite_true]
          by_cases hcond : (if z ∉ blockedAtLayer hL hd hN P sK ω ∧
              mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω then
              mate (layerM hd sK) z else layerPerm hL hd ω sK z) = y
          · simp only [hcond, ite_true, and_true, mul_ite, mul_zero]
          · simp [hcond]
        have hF : (∑ ω' ∈ S_false, if E_K1 ω' then cfgMass β q ω' else 0) =
            (if (if z ∉ blockedAtLayer hL hd hN P sK ω ∧
                  mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω then
                z else layerPerm hL hd ω sK z) = y then 1 - pEdge β N else 0) * M_rest := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω' hω'
          have hf : ω' jz = false := (Finset.mem_filter.mp hω').2
          simp only [E_K1, hstep_val ω', hfac_mass ω', hf, Bool.false_eq_true, ite_false]
          by_cases hcond : (if z ∉ blockedAtLayer hL hd hN P sK ω ∧
              mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω then
              z else layerPerm hL hd ω sK z) = y
          · simp only [hcond, ite_true, and_true, mul_ite, mul_zero]
          · simp [hcond]
        trans ((∑ ω' ∈ S_true, if E_K1 ω' then cfgMass β q ω' else 0) +
          ∑ ω' ∈ S_false, if E_K1 ω' then cfgMass β q ω' else 0)
        · refine congrArg₂ (· + ·) ?_ ?_ <;>
            (apply Finset.sum_congr rfl; intro ω' _;
              exact ite_eq_ite_of_iff (by simp only [E_K1, E_K, and_assoc]) (fun _ => rfl) (fun _ => rfl))
        rw [hT, hF, ← add_mul]
        congr 1
        unfold extLayerMat
        by_cases ho : z ∉ blockedAtLayer hL hd hN P sK ω ∧
            mate (layerM hd sK) z ∉ blockedAtLayer hL hd hN P sK ω
        · have hne : z ≠ mate (layerM hd sK) z := (mate_ne hL (layerM hd sK) z).symm
          by_cases hyz : y = z
          · subst hyz; simp [ho, hne.symm]
          · by_cases hym : y = mate (layerM hd sK) z
            · subst hym; simp [ho, hne, hne.symm]
            · simp [ho, hyz, hym, Ne.symm hyz, Ne.symm hym]
        · by_cases hlp : y = layerPerm hL hd ω sK z
          · subst hlp; simp [ho]
          · simp [ho, hlp, Ne.symm hlp]
      rw [hprob_K, hprob_K1]
      unfold extLayerBox
      simp [hy, hz]
    · intro z _ hz
      unfold extLayerBox; simp [hz]

/-- Deterministic path position after jumping at the sorted list of layers `ks`. -/
private def walkPosSeq {d L N : ℕ} (hd : 0 < d) (lay : ℕ → Fin (numLayers d N))
    (x : Tor d L) (ks : List ℕ) : Tor d L :=
  ks.foldl (fun z k => mate (layerM hd (lay k)) z) x

/-- Single-period confined exit bound via `TothKilledPropagation` part 1. -/
theorem cfgExp_exitMassSeq_one_period {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A : ℝ}, C_prop * β ≤ A →
        ∀ (lay : ℕ → Fin (numLayers d N)) {R : ℕ}, R ≤ N →
        (∀ a b, a < 2 * d * R → b < 2 * d * R → lay a = lay b → a = b) →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMassSeq hL (by omega) hN β P ω x₀ A lay (2 * d * R) (redT x₀)) ≤
          Real.exp (-c_prop * β) := by
  have hd : 0 < d := by omega
  obtain ⟨⟨C_prop, c_prop, hCp1, hcp0, hProp⟩, _⟩ := Conjectures.EdgePublic.TothKilledPropagation d hd3
  refine ⟨C_prop, c_prop, hCp1, hcp0, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 P x₀ A hA lay R hR hlay
  have hβpos : 0 < β := by linarith
  have hA0 : 0 ≤ A := by nlinarith
  set K := 2 * d * R
  have hK_le : K ≤ numLayers d N := by unfold K numLayers; exact Nat.mul_le_mul_left (2 * d) hR
  have hx_in : redT (L := L) x₀ ∈ boxT x₀ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; exact hA0⟩
  -- Express `exitMass` as `cfgProb (¬ staysInBox)`:
  have hexit_eq : ∀ ω : SwCfg d L N hd,
      exitMassSeq hL hd hN β P ω x₀ A lay K (redT x₀) =
        cfgProb (L := L) (N := N) (hd := hd) β q
          (fun ω' => ¬ staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K) := by
    intro ω
    unfold exitMassSeq
    have hsum_stay : ∑ y ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay K y (redT x₀) =
        cfgProb (L := L) (N := N) (hd := hd) β q
          (fun ω' => staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K) := by
      have h1 : ∑ y ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay K y (redT x₀) =
          ∑ y ∈ boxT x₀ A, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
            staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K ∧
            mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) K = y) :=
        Finset.sum_congr rfl (fun y hy =>
          extSegBoxSeq_eq_cfgProb_mergedWalkSeq hL hd hN hβpos hq0 hq1 P ω x₀ A lay hlay (redT x₀) y hx_in hy)
      rw [h1]
      unfold cfgProb
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ω' _
      by_cases hst : staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K
      · have hmem : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) K ∈ boxT x₀ A := hst K le_rfl
        rw [Finset.sum_eq_single (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) K)]
        · simp [hst]
        · intro y _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hmem h
      · simp [hst]
    rw [hsum_stay]
    have hsum1 : ∑ ω' : SwCfg d L N hd, cfgMass β q ω' = 1 := by
      unfold cfgMass
      rw [← Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
        if b then swProb β q j else 1 - swProb β q j)]
      exact Finset.prod_eq_one (fun j _ => by simp)
    unfold cfgProb
    rw [← hsum1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ω' _
    by_cases hst : staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K <;> simp [hst]
  set j : ℕ := Nat.floor A + 1
  have hj_ge : C_prop * β ≤ (j : ℝ) := by
    have : A < (j : ℝ) := by exact_mod_cast Nat.lt_floor_add_one A
    linarith
  -- Given `S ⊆ Fin K` of card `j`, define the `j` deterministic switches along `S.sort (· ≤ ·)`:
  let switchesOf : Finset (Fin K) → Finset (SwIdx d L N hd) := fun S =>
    let ls := (S.sort (· ≤ ·)).map Fin.val
    (Finset.range ls.length).image (fun i =>
      let k := ls.getD i 0
      let z := walkPosSeq hd lay (redT x₀) (ls.take i)
      Sum.inl (edgeSwOf hL hd (lay k) z))
  -- Any exiting pair `(ω, ω')` activates all `j` switches of some `S ∈ powersetCard j univ`:
  have hexit_to_S : ∀ ω ω' : SwCfg d L N hd,
      ¬ staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K →
      ∃ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
        ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true := by
    intro ω ω' hnot
    simp only [staysInBoxSeq, not_forall] at hnot
    obtain ⟨k_exit, hk_le, hk_out⟩ := hnot
    have hgtA : A < rhoT (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k_exit) (redT x₀) :=
      lt_of_not_ge (fun h => hk_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    let J_all : Finset (Fin K) := Finset.univ.filter (fun t : Fin K =>
      mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (t.val + 1) ≠
      mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) t.val)
    -- `rhoT (walk k) (redT x₀) ≤ #{t < k | walk (t+1) ≠ walk t}` by induction on `k`:
    have hdist_le : ∀ k ≤ K,
        rhoT (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k) (redT x₀) ≤
          ((J_all.filter (fun t : Fin K => t.val < k)).card : ℝ) := by
      intro k hk
      induction k with
      | zero => simp [mergedWalkSeq, rhoT_self]
      | succ k ih =>
        let tk : Fin K := ⟨k, by omega⟩
        have hstep_d : rhoT (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (k + 1))
            (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k) ≤
            if tk ∈ J_all then (1 : ℝ) else 0 := by
          by_cases hjm : tk ∈ J_all
          · simp only [hjm, ite_true]
            change rhoT (mergedStep hL hd hN P ω ω' (lay k) _) _ ≤ 1
            unfold mergedStep
            split_ifs <;> rcases layerPerm_eq_self_or_mate hL hd _ (lay k) _ with heq | heq <;>
              rw [heq]
            · rw [rhoT_self]; norm_num
            · exact rhoT_mate_le_one _ _
            · rw [rhoT_self]; norm_num
            · exact rhoT_mate_le_one _ _
          · simp only [hjm, ite_false]
            have heq : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (k + 1) =
                mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k := by
              by_contra hne
              exact hjm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [heq, rhoT_self]
        have hfilt_eq : J_all.filter (fun t : Fin K => t.val < k + 1) =
            if tk ∈ J_all then insert tk (J_all.filter (fun t : Fin K => t.val < k))
            else J_all.filter (fun t : Fin K => t.val < k) := by
          ext t
          by_cases hteq : t = tk
          · subst hteq; by_cases hjm : tk ∈ J_all <;> simp [hjm, tk]
          · have hne_val : t.val ≠ k := fun h => hteq (Fin.ext h)
            by_cases hjm : tk ∈ J_all <;> simp [hjm, hteq] <;> omega
        have hcard_step : ((J_all.filter (fun t : Fin K => t.val < k + 1)).card : ℝ) =
            ((J_all.filter (fun t : Fin K => t.val < k)).card : ℝ) + (if tk ∈ J_all then 1 else 0) := by
          rw [hfilt_eq]
          by_cases hjm : tk ∈ J_all
          · have hnot_in : tk ∉ J_all.filter (fun t : Fin K => t.val < k) := by simp [tk]
            simp [hjm, Finset.card_insert_of_notMem hnot_in]
          · simp [hjm]
        have htri := rhoT_tri (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (k + 1))
          (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k) (redT x₀)
        linarith [ih (by omega)]
    have hJ_card : j ≤ J_all.card := by
      have h1 := lt_of_lt_of_le hgtA (hdist_le k_exit hk_le)
      have h2 : (J_all.filter (fun t : Fin K => t.val < k_exit)).card ≤ J_all.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : A < (J_all.card : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast h2)
      have h4 : Nat.floor A < J_all.card := by
        by_contra hle; push Not at hle
        have : (J_all.card : ℝ) ≤ (Nat.floor A : ℝ) := by exact_mod_cast hle
        linarith [Nat.floor_le hA0]
      omega
    -- Take `S` = the first `j` elements of `J_all.sort (· ≤ ·)`:
    let lJ := J_all.sort (· ≤ ·)
    have hlJ_len : lJ.length = J_all.card := J_all.length_sort (· ≤ ·)
    let lS := lJ.take j
    have hlS_len : lS.length = j := by simp [lS, hlJ_len, hJ_card]
    have hlS_nd : lS.Nodup := (J_all.sort_nodup (· ≤ ·)).take
    have hlS_sorted : lS.Pairwise (· < ·) := by
      have hle_pw : lJ.Pairwise (· ≤ ·) := J_all.pairwise_sort (· ≤ ·)
      have hnd : lJ.Nodup := J_all.sort_nodup (· ≤ ·)
      have hlt_pw : lJ.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem] at hle_pw ⊢
        rw [List.nodup_iff_injective_getElem] at hnd
        intro a b ha hb hab
        exact lt_of_le_of_ne (hle_pw a b ha hb hab) (fun heq => by
          have := congrArg Fin.val (hnd (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)
          dsimp only at this; omega)
      exact hlt_pw.take
    let S : Finset (Fin K) := lS.toFinset
    have hS_card : S.card = j := by rw [List.toFinset_card_of_nodup hlS_nd, hlS_len]
    have hS_sort : S.sort (· ≤ ·) = lS := by
      have hperm : (S.sort (· ≤ ·)).Perm lS := by
        rw [List.perm_ext_iff_of_nodup (S.sort_nodup _) hlS_nd]
        intro a; simp [S, Finset.mem_sort]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (S.pairwise_sort (· ≤ ·)) (hlS_sorted.imp (fun h => h.le))
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
    -- Key invariant: `mergedWalk` at every `t_i = lS[i]` equals `walkPos (lS.map val |>.take i)`!
    have hwalk_at_jumps : ∀ (i : ℕ) (hi : i < j),
        mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (lS[i]'(by omega)).val =
          walkPosSeq hd lay (redT x₀) ((lS.map Fin.val).take i) := by
      intro i
      induction i with
      | zero =>
        intro hi
        -- No jump occurs before `lS[0]`:
        have hno_before : ∀ k ≤ (lS[0]'(by omega)).val,
            mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k = redT x₀ := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hprev := ihk (by omega)
            by_contra hne
            have hne' : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (k + 1) ≠
                mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k := by
              rwa [hprev]
            have hmemJ : (⟨k, by omega⟩ : Fin K) ∈ J_all :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
            have hmem_lJ : (⟨k, by omega⟩ : Fin K) ∈ lJ := (J_all.mem_sort (· ≤ ·)).mpr hmemJ
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_lJ
            have h0_eq : lS[0]'(by omega) = lJ[0]'(by omega) := by simp [lS]
            have hle_pw : lJ.Pairwise (· ≤ ·) := J_all.pairwise_sort (· ≤ ·)
            rw [List.pairwise_iff_getElem] at hle_pw
            by_cases h0 : idx = 0
            · subst h0; rw [← h0_eq] at hidx_eq
              have := congrArg Fin.val hidx_eq; dsimp only at this; omega
            · have hlt := hle_pw 0 idx (by omega) hidx_lt (by omega)
              rw [← h0_eq, hidx_eq] at hlt
              have : (lS[0]'(by omega)).val ≤ k := hlt
              omega
        simpa [walkPosSeq] using hno_before _ le_rfl
      | succ i ih =>
        intro hi
        set t0 := lS[i]'(by omega)
        set t1 := lS[i + 1]'(by omega)
        have ht_lt : t0 < t1 := by
          have := (List.pairwise_iff_getElem.mp hlS_sorted) i (i + 1) (by omega) (by omega) (by omega)
          exact this
        -- At `t0`, the walk jumps to `mate (layerM (lay t0)) (walk t0)`:
        have hmem_t0 : t0 ∈ J_all := by
          have : t0 ∈ lJ := List.mem_of_mem_take (List.getElem_mem (by omega : i < lS.length))
          exact (J_all.mem_sort (· ≤ ·)).mp this
        have hne_t0 : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (t0.val + 1) ≠
            mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) t0.val := (Finset.mem_filter.mp hmem_t0).2
        have hjump_t0 : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (t0.val + 1) =
            mate (layerM hd (lay t0.val))
              (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) t0.val) := by
          change mergedStep hL hd hN P ω ω' (lay t0.val) _ = _
          unfold mergedStep
          split_ifs with ho
          · rcases layerPerm_eq_self_or_mate hL hd ω' (lay t0.val)
                (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) t0.val) with heq | heq
            · exfalso; apply hne_t0; change mergedStep hL hd hN P ω ω' (lay t0.val) _ = _
              unfold mergedStep; simp [ho, heq]
            · exact heq
          · rcases layerPerm_eq_self_or_mate hL hd ω (lay t0.val)
                (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) t0.val) with heq | heq
            · exfalso; apply hne_t0; change mergedStep hL hd hN P ω ω' (lay t0.val) _ = _
              unfold mergedStep; simp [ho, heq]
            · exact heq
        -- No jump occurs strictly between `t0` and `t1`:
        have hno_between : ∀ k, t0.val + 1 ≤ k → k ≤ t1.val →
            mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k =
              mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (t0.val + 1) := by
          intro k hk1 hk2
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases hk_eq : k + 1 = t0.val + 1
            · rw [hk_eq]
            · have hprev := ihk (by omega) (by omega)
              by_contra hne
              have hne' : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (k + 1) ≠
                  mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) k := by
                rwa [hprev]
              have hmemJ : (⟨k, by omega⟩ : Fin K) ∈ J_all :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
              have hmem_lJ : (⟨k, by omega⟩ : Fin K) ∈ lJ := (J_all.mem_sort (· ≤ ·)).mpr hmemJ
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_lJ
              have hpw := List.pairwise_iff_getElem.mp (J_all.pairwise_sort (· ≤ ·))
              have ht0_eq : t0 = lJ[i]'(by omega) := by simp [t0, lS]
              have ht1_eq : t1 = lJ[i + 1]'(by omega) := by simp [t1, lS]
              have hlt1 : i < idx := by
                by_contra hle; push Not at hle
                rcases eq_or_lt_of_le hle with rfl | hlt'
                · rw [← ht0_eq] at hidx_eq
                  have := congrArg Fin.val hidx_eq; dsimp only at this; omega
                · have := hpw idx i (by simpa [lJ] using hidx_lt) (by change i < lJ.length; omega) hlt'
                  have h1 : (J_all.sort (· ≤ ·))[idx]'(by simpa [lJ] using hidx_lt) = lJ[idx]'hidx_lt := rfl
                  have h2 : (J_all.sort (· ≤ ·))[i]'(by change i < lJ.length; omega) = lJ[i]'(by omega) := rfl
                  rw [h1, h2, hidx_eq, ← ht0_eq] at this
                  have : k ≤ t0.val := this; omega
              have hlt2 : idx < i + 1 := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with rfl | hgt'
                · rw [← ht1_eq] at hidx_eq
                  have := congrArg Fin.val hidx_eq; dsimp only at this; omega
                · have := hpw (i + 1) idx (by change i + 1 < lJ.length; omega) (by simpa [lJ] using hidx_lt) hgt'
                  have h1 : (J_all.sort (· ≤ ·))[idx]'(by simpa [lJ] using hidx_lt) = lJ[idx]'hidx_lt := rfl
                  have h2 : (J_all.sort (· ≤ ·))[i + 1]'(by change i + 1 < lJ.length; omega) = lJ[i + 1]'(by omega) := rfl
                  rw [h1, h2, ← ht1_eq, hidx_eq] at this
                  have : t1.val ≤ k := this; omega
              omega
        rw [hno_between t1.val (by omega) le_rfl, hjump_t0, ih (by omega)]
        have htake : (lS.map Fin.val).take (i + 1) = (lS.map Fin.val).take i ++ [t0.val] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlS_len]; omega)]
          simp [t0]
        unfold walkPosSeq
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro e he
    simp only [switchesOf, hS_sort, Finset.mem_image, Finset.mem_range, List.length_map, hlS_len] at he
    obtain ⟨i, hi, rfl⟩ := he
    set ti := lS[i]'(by omega)
    have hgetD : (lS.map Fin.val).getD i 0 = ti.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlS_len]; omega)]
      simp [ti]
    rw [hgetD, ← hwalk_at_jumps i hi]
    have hmem_ti : ti ∈ J_all := by
      have : ti ∈ lJ := List.mem_of_mem_take (List.getElem_mem (by omega : i < lS.length))
      exact (J_all.mem_sort (· ≤ ·)).mp this
    have hne_ti : mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) (ti.val + 1) ≠
        mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) ti.val := (Finset.mem_filter.mp hmem_ti).2
    by_contra hboth
    push Not at hboth
    have hbf1 : ω (Sum.inl (edgeSwOf hL hd (lay ti.val)
        (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) ti.val))) = false :=
      Bool.eq_false_iff.mpr hboth.1
    have hbf2 : ω' (Sum.inl (edgeSwOf hL hd (lay ti.val)
        (mergedWalkSeq hL hd hN P ω ω' lay (redT x₀) ti.val))) = false :=
      Bool.eq_false_iff.mpr hboth.2
    apply hne_ti
    change mergedStep hL hd hN P ω ω' (lay ti.val) _ = _
    unfold mergedStep layerPerm
    split_ifs <;> simp [hbf1, hbf2]
  -- For every `S` of card `j`, `switchesOf S` has card `j` (distinct layers since `K ≤ numLayers d N`):
  have hsw_card : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
      (switchesOf S).card = j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hlen : ((S.sort (· ≤ ·)).map Fin.val).length = j := by
      rw [List.length_map, S.length_sort, hScard]
    unfold switchesOf
    dsimp only
    rw [hlen, Finset.card_image_of_injOn]
    · exact Finset.card_range j
    · intro a ha b hb heq
      have ha' : a < j := Finset.mem_range.mp ha
      have hb' : b < j := Finset.mem_range.mp hb
      have heq' : edgeSwOf hL hd (lay (((S.sort (· ≤ ·)).map Fin.val).getD a 0)) _ =
          edgeSwOf hL hd (lay (((S.sort (· ≤ ·)).map Fin.val).getD b 0)) _ :=
        Sum.inl.inj heq
      have hlay' : lay (((S.sort (· ≤ ·)).map Fin.val).getD a 0) =
          lay (((S.sort (· ≤ ·)).map Fin.val).getD b 0) := by
        have h1 : ∀ (s' : Fin (numLayers d N)) (z' : Tor d L), (edgeSwOf hL hd s' z').1.1 = s' := by
          intro s' z'; unfold edgeSwOf; split_ifs <;> rfl
        have h2 := congrArg (fun es : EdgeSw d L N hd => es.1.1) heq'
        rwa [h1, h1] at h2
      have hga : ((S.sort (· ≤ ·)).map Fin.val).getD a 0 = ((S.sort (· ≤ ·))[a]'(by rw [S.length_sort, hScard]; omega)).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
      have hgb : ((S.sort (· ≤ ·)).map Fin.val).getD b 0 = ((S.sort (· ≤ ·))[b]'(by rw [S.length_sort, hScard]; omega)).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
      rw [hga, hgb] at hlay'
      have hval_eq : ((S.sort (· ≤ ·))[a]'(by rw [S.length_sort, hScard]; omega)).val =
          ((S.sort (· ≤ ·))[b]'(by rw [S.length_sort, hScard]; omega)).val :=
        hlay _ _ (Fin.isLt _) (Fin.isLt _) hlay'
      have hnd := List.nodup_iff_injective_getElem.mp (S.sort_nodup (· ≤ ·))
      have hfin := hnd (a₁ := ⟨a, by rw [S.length_sort, hScard]; omega⟩)
        (a₂ := ⟨b, by rw [S.length_sort, hScard]; omega⟩) (Fin.ext hval_eq)
      exact congrArg Fin.val hfin
  -- Independent product probability for `E_set` of `j` distinct edge switches:
  have hprod_prob : ∀ E_set : Finset (SwIdx d L N hd),
      (∀ e ∈ E_set, ∃ es : EdgeSw d L N hd, e = Sum.inl es) →
      (∑ ω : SwCfg d L N hd, cfgMass β q ω * ∑ ω' : SwCfg d L N hd,
        if ∀ e ∈ E_set, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0) =
      (1 - (1 - pEdge β N) ^ 2) ^ E_set.card := by
    intro E_set hEdge
    have hinner : ∀ ω : SwCfg d L N hd,
        (∑ ω' : SwCfg d L N hd,
          if ∀ e ∈ E_set, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0) =
        ∏ e : SwIdx d L N hd,
          if e ∈ E_set → ω e = true then (1 : ℝ) else swProb β q e := by
      intro ω
      have hpt : ∀ ω' : SwCfg d L N hd,
          (if ∀ e ∈ E_set, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0) =
          ∏ e : SwIdx d L N hd,
            ((if e ∈ E_set → ω e = true ∨ ω' e = true then (1 : ℝ) else 0) *
             (if ω' e then swProb β q e else 1 - swProb β q e)) := by
        intro ω'
        rw [Finset.prod_mul_distrib]
        have hind : (∏ e : SwIdx d L N hd,
            if e ∈ E_set → ω e = true ∨ ω' e = true then (1 : ℝ) else 0) =
            if ∀ e ∈ E_set, ω e = true ∨ ω' e = true then 1 else 0 := by
          by_cases hall : ∀ e ∈ E_set, ω e = true ∨ ω' e = true
          · rw [ite_eq_left hall]
            exact Finset.prod_eq_one (fun e _ => ite_eq_left (fun he => hall e he))
          · rw [ite_eq_right hall]
            push Not at hall
            obtain ⟨e₀, he₀, h1, h2⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀, h1, h2])
        rw [hind]; unfold cfgMass; split_ifs <;> ring
      simp_rw [hpt]
      trans (∏ e : SwIdx d L N hd, ∑ b : Bool,
        (if e ∈ E_set → ω e = true ∨ b = true then (1 : ℝ) else 0) *
        (if b then swProb β q e else 1 - swProb β q e))
      · exact (Fintype.prod_sum (fun (e : SwIdx d L N hd) (b : Bool) =>
          (if e ∈ E_set → ω e = true ∨ b = true then (1 : ℝ) else 0) *
          (if b then swProb β q e else 1 - swProb β q e))).symm
      apply Finset.prod_congr rfl; intro e _
      rw [Fintype.sum_bool]
      by_cases hcond : e ∈ E_set → ω e = true
      · rw [ite_eq_left hcond, ite_eq_left (fun he => Or.inl (hcond he)),
          ite_eq_left (fun he => Or.inl (hcond he))]
        simp
      · rw [ite_eq_right hcond]
        push Not at hcond
        simp [hcond.1, hcond.2]
    simp_rw [hinner]
    have houter : ∀ ω : SwCfg d L N hd,
        cfgMass β q ω * (∏ e : SwIdx d L N hd,
          if e ∈ E_set → ω e = true then (1 : ℝ) else swProb β q e) =
        ∏ e : SwIdx d L N hd,
          (if ω e then swProb β q e else 1 - swProb β q e) *
          (if e ∈ E_set → ω e = true then (1 : ℝ) else swProb β q e) := by
      intro ω; unfold cfgMass; rw [← Finset.prod_mul_distrib]
    simp_rw [houter]
    trans (∏ e : SwIdx d L N hd, ∑ b : Bool,
      (if b then swProb β q e else 1 - swProb β q e) *
      (if e ∈ E_set → b = true then (1 : ℝ) else swProb β q e))
    · exact (Fintype.prod_sum (fun (e : SwIdx d L N hd) (b : Bool) =>
        (if b then swProb β q e else 1 - swProb β q e) *
        (if e ∈ E_set → b = true then (1 : ℝ) else swProb β q e))).symm
    rw [← Finset.prod_subset (s₁ := E_set) (Finset.subset_univ _)]
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl; intro e he
      obtain ⟨es, rfl⟩ := hEdge e he
      rw [Fintype.sum_bool]; simp [he, swProb]; ring
    · intro e _ he
      rw [Fintype.sum_bool]; simp [he]
  -- Union bound over `S ∈ powersetCard j univ` and invoke `hProp`:
  have h1m2 : 1 - (1 - pEdge β N) ^ 2 ≤ 2 * β / (N : ℝ) := by
    unfold pEdge
    have h1 : (1 - (1 - Real.exp (-β / (N : ℝ)))) ^ 2 = Real.exp (-(2 * β / (N : ℝ))) := by
      have : 1 - (1 - Real.exp (-β / (N : ℝ))) = Real.exp (-β / (N : ℝ)) := by ring
      rw [this, sq, ← Real.exp_add]
      congr 1; ring
    rw [h1]
    linarith [Real.add_one_le_exp (-(2 * β / (N : ℝ)))]
  have h1m2_nn : 0 ≤ 1 - (1 - pEdge β N) ^ 2 := by
    have hp0 := (pEdge_pos hβpos hN).le
    have hp1 := pEdge_lt_one (β := β) (N := N)
    nlinarith
  have hunion : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMassSeq hL hd hN β P ω x₀ A lay K (redT x₀)) ≤
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
        (1 - (1 - pEdge β N) ^ 2) ^ j := by
    unfold cfgExp
    simp_rw [hexit_eq, cfgProb]
    have hswap : (∑ ω : SwCfg d L N hd, cfgMass β q ω *
          ∑ ω' : SwCfg d L N hd, ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
            (if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0)) =
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
          ∑ ω : SwCfg d L N hd, cfgMass β q ω * ∑ ω' : SwCfg d L N hd,
            if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0 := by
      have h1 : ∀ ω : SwCfg d L N hd,
          cfgMass β q ω * (∑ ω' : SwCfg d L N hd, ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
            (if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0)) =
          ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
            cfgMass β q ω * ∑ ω' : SwCfg d L N hd,
              if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0 := by
        intro ω; rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [h1]
      exact Finset.sum_comm
    have heval : (∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
          ∑ ω : SwCfg d L N hd, cfgMass β q ω * ∑ ω' : SwCfg d L N hd,
            if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0) =
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin K)),
          (1 - (1 - pEdge β N) ^ 2) ^ j := by
      apply Finset.sum_congr rfl; intro S hS
      rw [hprod_prob (switchesOf S) (fun e he => by
        simp only [switchesOf, Finset.mem_image] at he
        obtain ⟨_, _, rfl⟩ := he; exact ⟨_, rfl⟩), hsw_card S hS]
    refine le_trans ?_ (hswap.trans heval).le
    apply Finset.sum_le_sum; intro ω _
    apply mul_le_mul_of_nonneg_left _ (cfgMass_nonneg hβpos hN hq0 hq1 ω)
    apply Finset.sum_le_sum; intro ω' _
    have hm' := cfgMass_nonneg hβpos hN hq0 hq1 ω'
    by_cases hnot : ¬ staysInBoxSeq hL hd hN P ω ω' x₀ A lay (redT x₀) K
    · simp only [hnot]
      obtain ⟨S₀, hS₀, hall⟩ := hexit_to_S ω ω' hnot
      have heq0 : cfgMass β q ω' =
          (if ∀ e ∈ switchesOf S₀, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0) :=
        (ite_eq_left hall).symm
      exact heq0.le.trans (Finset.single_le_sum (f := fun S =>
        if ∀ e ∈ switchesOf S, ω e = true ∨ ω' e = true then cfgMass β q ω' else 0)
        (fun _ _ => by split_ifs <;> linarith) hS₀)
    · simp only [hnot, ite_false]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> linarith)
  have hchoose_le : (Nat.choose K j : ℝ) ≤ (K : ℝ) ^ j / (Nat.factorial j : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
    have hnat : Nat.choose K j * Nat.factorial j ≤ K ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K j
    exact_mod_cast hnat
  calc cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => exitMassSeq hL hd hN β P ω x₀ A lay K (redT x₀))
      ≤ ((Finset.powersetCard j (Finset.univ : Finset (Fin K))).card : ℝ) *
          (1 - (1 - pEdge β N) ^ 2) ^ j := by simpa using hunion
    _ = (Nat.choose K j : ℝ) * (1 - (1 - pEdge β N) ^ 2) ^ j := by simp
    _ ≤ ((K : ℝ) ^ j / (Nat.factorial j : ℝ)) * (2 * β / (N : ℝ)) ^ j :=
        mul_le_mul hchoose_le (pow_le_pow_left₀ h1m2_nn h1m2 j) (pow_nonneg h1m2_nn j) (by positivity)
    _ = ((K : ℝ) * (2 * β / (N : ℝ))) ^ j / (Nat.factorial j : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow]
    _ ≤ (4 * (d : ℝ) * β) ^ j / (Nat.factorial j : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply pow_le_pow_left₀ (by positivity)
        have hK_le' : (K : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := by exact_mod_cast hK_le
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        calc (K : ℝ) * (2 * β / (N : ℝ))
            ≤ (2 * (d : ℝ) * (N : ℝ)) * (2 * β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hK_le' (by positivity)
          _ = 4 * (d : ℝ) * β := by field_simp; ring
    _ ≤ Real.exp (-c_prop * β) := hProp β hβ j hj_ge


lemma extSegBox_eq_cfgProb_mergedWalk {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s_start : Fin (numLayers d N)) {K : ℕ} (hK : K ≤ numLayers d N)
    (x y : Tor d L) (hx : x ∈ boxT x₀ A) (hy : y ∈ boxT x₀ A) :
    extSegBox hL hd hN β P ω x₀ A s_start K y x =
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω' =>
        staysInBox hL hd hN P ω ω' x₀ A s_start x K ∧
        mergedWalk hL hd hN P ω ω' s_start x K = y) := by
  rw [extSegBox_eq_seq]
  exact extSegBoxSeq_eq_cfgProb_mergedWalkSeq hL hd hN hβ hq0 hq1 P ω x₀ A (cycLayer s_start)
    (fun a b ha hb h => cycLayer_inj_of_lt s_start (lt_of_lt_of_le ha hK) (lt_of_lt_of_le hb hK) h)
    x y hx hy

/-- Single-period forward confined exit bound via `TothKilledPropagation` part 1. -/
theorem cfgExp_exitMass_one_period {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A : ℝ}, C_prop * β ≤ A →
        ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, R ≤ N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMass hL (by omega) hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
          Real.exp (-c_prop * β) := by
  obtain ⟨C_prop, c_prop, hCp1, hcp0, hSeq⟩ := cfgExp_exitMassSeq_one_period hd3
  refine ⟨C_prop, c_prop, hCp1, hcp0, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 P x₀ A hA s_start R hR
  have hd : 0 < d := by omega
  have hK_le : 2 * d * R ≤ numLayers d N := by unfold numLayers; exact Nat.mul_le_mul_left (2 * d) hR
  have heq : (fun ω : SwCfg d L N hd => exitMass hL hd hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) =
      (fun ω : SwCfg d L N hd => exitMassSeq hL hd hN β P ω x₀ A (cycLayer s_start) (2 * d * R) (redT x₀)) := by
    funext ω; unfold exitMass exitMassSeq; simp_rw [extSegBox_eq_seq]
  rw [heq]
  exact hSeq hL hN hβ hq0 hq1 P x₀ hA (cycLayer s_start) hR
    (fun a b ha hb h => cycLayer_inj_of_lt s_start (lt_of_lt_of_le ha hK_le) (lt_of_lt_of_le hb hK_le) h)

/-- Single-period backward confined exit bound via `TothKilledPropagation` part 1. -/
theorem cfgExp_exitMassBwd_one_period {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A : ℝ}, C_prop * β ≤ A →
        ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, R ≤ N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMassBwd hL (by omega) hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
          Real.exp (-c_prop * β) := by
  obtain ⟨C_prop, c_prop, hCp1, hcp0, hSeq⟩ := cfgExp_exitMassSeq_one_period hd3
  refine ⟨C_prop, c_prop, hCp1, hcp0, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 P x₀ A hA s_start R hR
  have hd : 0 < d := by omega
  have hK_le : 2 * d * R ≤ numLayers d N := by unfold numLayers; exact Nat.mul_le_mul_left (2 * d) hR
  have heq : (fun ω : SwCfg d L N hd => exitMassBwd hL hd hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) =
      (fun ω : SwCfg d L N hd => exitMassSeq hL hd hN β P ω x₀ A (fun k => cycLayer s_start (2 * d * R - 1 - k)) (2 * d * R) (redT x₀)) := by
    funext ω; unfold exitMassBwd exitMassSeq; simp_rw [extSegBox_transpose_eq_seq]
  rw [heq]
  refine hSeq hL hN hβ hq0 hq1 P x₀ hA (fun k => cycLayer s_start (2 * d * R - 1 - k)) hR ?_
  intro a b ha hb h
  have h1 := cycLayer_inj_of_lt s_start (by omega) (by omega) h
  omega

/-- Multi-period confined exit bound: over `R ≤ n * N` rounds with box radius `A = n * A₁`,
the expected exit mass is at most `n * (2 * ⌊A⌋ + 1)^d * exp(-c_prop * β)`. -/
theorem cfgExp_exitMass_multi_period {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A₁ : ℝ}, C_prop * β ≤ A₁ →
        ∀ (s_start : Fin (numLayers d N)) (n : ℕ) {R : ℕ}, R ≤ n * N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMass hL (by omega) hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
          (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β) := by
  have hd : 0 < d := by omega
  obtain ⟨C_prop, c_prop, hCp1, hcp0, hOne⟩ := cfgExp_exitMass_one_period hd3
  refine ⟨C_prop, c_prop, hCp1, hcp0, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 P x₀ A₁ hA₁ s_start n
  have hβpos : 0 < β := by linarith
  have hA₁_pos : 0 < A₁ := by nlinarith
  -- Deterministic subadditivity of `exitMass` across `n` periods of radius `A₁`:
  have hsub : ∀ (m : ℕ) (R : ℕ) (hRm : R ≤ m * N) (ω : SwCfg d L N hd),
      exitMass hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R) (redT x₀) ≤
        ∑ t ∈ Finset.range m, ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
          exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * (t * N)))
            (2 * d * min N (R - t * N)) z := by
    intro m
    induction m with
    | zero =>
      intro R hR0 ω
      have hR : R = 0 := by omega
      subst hR
      simp only [Nat.cast_zero, zero_mul, Nat.mul_zero, Finset.range_zero, Finset.sum_empty]
      unfold exitMass extSegBox
      have hx0 : redT (L := L) x₀ ∈ boxT x₀ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]⟩
      rw [Finset.sum_eq_single (redT x₀)]
      · simp
      · intro y _ hne; simp [Matrix.one_apply_ne hne]
      · intro h; exact absurd hx0 h
    | succ m ih =>
      intro R hRm ω
      let R₁ := min R (m * N)
      let R₂ := R - R₁
      have hR_sum : R = R₁ + R₂ := by omega
      have hR1_le : R₁ ≤ m * N := Nat.min_le_right _ _
      have hR2_le : R₂ ≤ N := by
        have : (m + 1) * N = m * N + N := by ring
        omega
      -- Monotonicity of `extSegBox` in radius `A`:
      have hbox_mono : ∀ (r₁ r₂ : ℝ) (hr : r₁ ≤ r₂) (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L),
          extSegBox hL hd hN β P ω x₀ r₁ s k y x ≤ extSegBox hL hd hN β P ω x₀ r₂ s k y x := by
        intro r₁ r₂ hr s k
        induction k with
        | zero => intro y x; simp [extSegBox]
        | succ k ihk =>
          intro y x
          change (extLayerBox hL hd hN β P ω x₀ r₁ (cycLayer s k) * extSegBox hL hd hN β P ω x₀ r₁ s k) y x ≤
            (extLayerBox hL hd hN β P ω x₀ r₂ (cycLayer s k) * extSegBox hL hd hN β P ω x₀ r₂ s k) y x
          rw [Matrix.mul_apply, Matrix.mul_apply]
          apply Finset.sum_le_sum; intro z _
          apply mul_le_mul _ (ihk z x) (extSegBox_nonneg hL hd hN hβpos P ω x₀ r₁ s k z x)
            (extLayerBox_nonneg hL hd hN hβpos P ω x₀ r₂ _ y z)
          unfold extLayerBox
          by_cases h1 : y ∈ boxT x₀ r₁ ∧ z ∈ boxT x₀ r₁
          · have h2 : y ∈ boxT x₀ r₂ ∧ z ∈ boxT x₀ r₂ :=
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.1).2.trans hr⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.2).2.trans hr⟩⟩
            simp [h1, h2]
          · simp only [h1, ite_false]; split_ifs
            · exact extLayerMat_nonneg hL hd hN hβpos P ω _ y z
            · exact le_rfl
      -- Also for `z ∈ boxT x₀ (m * A₁)`, `boxT (liftT x₀ z) A₁ ⊆ boxT x₀ ((m+1) * A₁)`:
      have hbox_sub : ∀ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
          ∀ w ∈ boxT (L := L) (liftT x₀ z) A₁, w ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁) := by
        intro z hz w hw
        have hz' : rhoT z (redT (L := L) x₀) ≤ (m : ℝ) * A₁ := (Finset.mem_filter.mp hz).2
        have hw' : rhoT w z ≤ A₁ := by
          have h : rhoT w (redT (L := L) (liftT x₀ z)) ≤ A₁ := (Finset.mem_filter.mp hw).2
          simpa [redT_liftT (L := L) x₀ z] using h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have htri := rhoT_tri w z (redT (L := L) x₀)
        push_cast; linarith
      have hseg_sub : ∀ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), ∀ (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L),
          extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s k y x ≤
            extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s k y x := by
        intro z hz s k
        induction k with
        | zero => intro y x; simp [extSegBox]
        | succ k ihk =>
          intro y x
          change (extLayerBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s k) *
              extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s k) y x ≤
            (extLayerBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s k) *
              extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s k) y x
          rw [Matrix.mul_apply, Matrix.mul_apply]
          apply Finset.sum_le_sum; intro w _
          apply mul_le_mul _ (ihk w x) (extSegBox_nonneg hL hd hN hβpos P ω (liftT x₀ z) A₁ s k w x)
            (extLayerBox_nonneg hL hd hN hβpos P ω x₀ _ _ y w)
          unfold extLayerBox
          by_cases h1 : y ∈ boxT (liftT x₀ z) A₁ ∧ w ∈ boxT (liftT x₀ z) A₁
          · have h2 : y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁) ∧ w ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁) :=
              ⟨hbox_sub z hz y h1.1, hbox_sub z hz w h1.2⟩
            simp only [h1, h2, le_rfl]
          · simp only [h1, ite_false]; split_ifs
            · exact extLayerMat_nonneg hL hd hN hβpos P ω _ y w
            · exact le_rfl
      -- Split `extSegBox` of `2*d*R` at `2*d*R₁`:
      have hstay_ge : ∑ y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
          extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_start (2 * d * R) y (redT x₀) ≥
          ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
            extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) *
            ∑ y ∈ boxT (liftT x₀ z) A₁,
              extSegBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z := by
        have hmul : 2 * d * R = 2 * d * R₁ + 2 * d * R₂ := by rw [hR_sum, mul_add]
        rw [hmul, extSegBox_add]
        calc ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
              extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) *
              ∑ y ∈ boxT (liftT x₀ z) A₁,
                extSegBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z
            ≤ ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
              extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) *
              ∑ y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z := by
              apply Finset.sum_le_sum; intro z hz
              apply mul_le_mul
                (hbox_mono _ _ (by push_cast; linarith) _ _ _ _)
                ?_
                (Finset.sum_nonneg (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _))
                (extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
              calc ∑ y ∈ boxT (liftT x₀ z) A₁,
                    extSegBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z
                  ≤ ∑ y ∈ boxT (liftT x₀ z) A₁,
                    extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z :=
                    Finset.sum_le_sum (fun y _ => hseg_sub z hz _ _ y z)
                _ ≤ ∑ y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                    extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => hbox_sub z hz y hy)
                      (fun y _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
          _ ≤ ∑ z : Tor d L,
              extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) *
              ∑ y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z :=
              Finset.sum_le_univ_sum_of_nonneg (fun z => mul_nonneg
                (extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
                (Finset.sum_nonneg (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)))
          _ = ∑ y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
              (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) *
               extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_start (2 * d * R₁)) y (redT x₀) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              rw [Matrix.mul_apply]
              apply Finset.sum_congr rfl; intro z _; ring
      -- Turn `hstay_ge` into an upper bound on `exitMass`:
      have hexit_split : exitMass hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_start (2 * d * R) (redT x₀) ≤
          exitMass hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) (redT x₀) +
          ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) z := by
        unfold exitMass at *
        have hstep1 : ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
            extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) *
            (1 - ∑ y ∈ boxT (liftT x₀ z) A₁,
              extSegBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z) ≤
            ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
              (1 - ∑ y ∈ boxT (liftT x₀ z) A₁,
                extSegBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) y z) := by
          apply Finset.sum_le_sum; intro z _
          have hp_le1 : extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) z (redT x₀) ≤ 1 := by
            calc _ ≤ ∑ w : Tor d L, extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) w (redT x₀) :=
                  Finset.single_le_sum (f := fun w => extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) w (redT x₀))
                    (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _) (Finset.mem_univ z)
              _ ≤ 1 := extSegBox_col_sum_le hL hd hN hβpos P ω _ _ _ _ _
          have he_nn := exitMass_nonneg hL hd hN hβpos P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) z
          unfold exitMass at he_nn
          nlinarith
        simp_rw [mul_sub, mul_one] at hstep1
        rw [Finset.sum_sub_distrib] at hstep1
        linarith
      rw [Finset.sum_range_succ]
      have hpart1 : exitMass hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_start (2 * d * R₁) (redT x₀) ≤
          ∑ t ∈ Finset.range m, ∑ z ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * (t * N)))
              (2 * d * min N (R - t * N)) z := by
        refine (ih R₁ hR1_le ω).trans ?_
        apply Finset.sum_le_sum; intro t ht
        have ht_lt : t < m := Finset.mem_range.mp ht
        have hmin_eq : min N (R₁ - t * N) = min N (R - t * N) := by
          have : t * N + N ≤ m * N := by nlinarith
          omega
        rw [hmin_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hz).2.trans (by push_cast; linarith)⟩)
          (fun z _ _ => exitMass_nonneg hL hd hN hβpos P ω _ _ _ _ _)
      have hpart2 : ∑ z ∈ boxT x₀ ((m : ℝ) * A₁),
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) z ≤
          ∑ z ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁),
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * (m * N)))
              (2 * d * min N (R - m * N)) z := by
        by_cases hRm_le : R ≤ m * N
        · have hR2_0 : R₂ = 0 := by omega
          have hzero : ∀ z ∈ boxT x₀ ((m : ℝ) * A₁),
              exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) z = 0 := by
            intro z _
            rw [hR2_0, Nat.mul_zero]
            unfold exitMass extSegBox
            have hz_in : z ∈ boxT (liftT x₀ z) A₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [redT_liftT, rhoT_self]; exact hA₁_pos.le⟩
            rw [Finset.sum_eq_single z]
            · simp
            · intro y _ hne; simp [Matrix.one_apply_ne hne]
            · intro h; exact absurd hz_in h
          rw [Finset.sum_eq_zero hzero]
          exact Finset.sum_nonneg (fun z _ => exitMass_nonneg hL hd hN hβpos P ω _ _ _ _ _)
        · have hR1_eq : R₁ = m * N := by omega
          have hR2_eq : R₂ = min N (R - m * N) := by omega
          rw [hR1_eq, hR2_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hz).2.trans (by push_cast; linarith)⟩)
            (fun z _ _ => exitMass_nonneg hL hd hN hβpos P ω _ _ _ _ _)
      linarith
  -- Take `cfgExp` of `hsub`:
  intro R hR
  calc cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => exitMass hL hd hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀))
      ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          ∑ t ∈ Finset.range n, ∑ z ∈ boxT x₀ ((n : ℝ) * A₁),
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * (t * N)))
              (2 * d * min N (R - t * N)) z) := by
        unfold cfgExp
        exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hsub n R hR ω)
          (cfgMass_nonneg hβpos hN hq0 hq1 ω))
    _ = ∑ t ∈ Finset.range n, ∑ z ∈ boxT x₀ ((n : ℝ) * A₁),
          cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            exitMass hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s_start (2 * d * (t * N)))
              (2 * d * min N (R - t * N)) (redT (liftT x₀ z))) := by
        unfold cfgExp
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        apply Finset.sum_congr rfl; intro ω _
        rw [redT_liftT]
    _ ≤ ∑ t ∈ Finset.range n, ∑ z ∈ boxT x₀ ((n : ℝ) * A₁), Real.exp (-c_prop * β) := by
        apply Finset.sum_le_sum; intro t _
        apply Finset.sum_le_sum; intro z _
        exact hOne hL hN hβ hq0 hq1 P (liftT x₀ z) hA₁ _ (Nat.min_le_left _ _)
    _ = (n : ℝ) * ((boxT (L := L) x₀ ((n : ℝ) * A₁)).card : ℝ) * Real.exp (-c_prop * β) := by
        simp [mul_assoc]
    _ ≤ (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact_mod_cast boxT_card_le x₀ (by positivity)

/-- Multi-period backward confined exit bound: over `R ≤ n * N` rounds with box radius `A = n * A₁`,
the expected backward exit mass is at most `n * (2 * ⌊A⌋ + 1)^d * exp(-c_prop * β)`. -/
theorem cfgExp_exitMassBwd_multi_period {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A₁ : ℝ}, C_prop * β ≤ A₁ →
        ∀ (s_start : Fin (numLayers d N)) (n : ℕ) {R : ℕ}, R ≤ n * N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMassBwd hL (by omega) hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
          (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β) := by
  have hd : 0 < d := by omega
  obtain ⟨C_prop, c_prop, hCp1, hcp0, hOneBwd⟩ := cfgExp_exitMassBwd_one_period hd3
  refine ⟨C_prop, c_prop, hCp1, hcp0, ?_⟩
  intro L N _ hL hN β q hβ hq0 hq1 P x₀ A₁ hA₁ s_start n
  have hβpos : 0 < β := by linarith
  have hA₁_pos : 0 < A₁ := by nlinarith
  have hbox_mono : ∀ (ω : SwCfg d L N hd) (r₁ r₂ : ℝ), r₁ ≤ r₂ →
      ∀ (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L),
      extSegBox hL hd hN β P ω x₀ r₁ s k y x ≤ extSegBox hL hd hN β P ω x₀ r₂ s k y x := by
    intro ω r₁ r₂ hr s k
    induction k with
    | zero => intro y x; simp [extSegBox]
    | succ k ihk =>
      intro y x
      change (extLayerBox hL hd hN β P ω x₀ r₁ (cycLayer s k) * extSegBox hL hd hN β P ω x₀ r₁ s k) y x ≤
        (extLayerBox hL hd hN β P ω x₀ r₂ (cycLayer s k) * extSegBox hL hd hN β P ω x₀ r₂ s k) y x
      rw [Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_le_sum; intro z _
      apply mul_le_mul _ (ihk z x) (extSegBox_nonneg hL hd hN hβpos P ω x₀ r₁ s k z x)
        (extLayerBox_nonneg hL hd hN hβpos P ω x₀ r₂ _ y z)
      unfold extLayerBox
      by_cases h1 : y ∈ boxT x₀ r₁ ∧ z ∈ boxT x₀ r₁
      · have h2 : y ∈ boxT x₀ r₂ ∧ z ∈ boxT x₀ r₂ :=
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.1).2.trans hr⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.2).2.trans hr⟩⟩
        simp [h1, h2]
      · simp only [h1, ite_false]; split_ifs
        · exact extLayerMat_nonneg hL hd hN hβpos P ω _ y z
        · exact le_rfl
  have hind : ∀ (m : ℕ) (s_cur : Fin (numLayers d N)) (R : ℕ), R ≤ m * N →
      cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => exitMassBwd hL hd hN β P ω x₀ ((m : ℝ) * A₁) s_cur (2 * d * R) (redT x₀)) ≤
      (m : ℝ) * ((boxT (L := L) x₀ ((m : ℝ) * A₁)).card : ℝ) * Real.exp (-c_prop * β) := by
    intro m
    induction m with
    | zero =>
      intro s_cur R hR
      have hR0 : R = 0 := by omega
      subst hR0
      have hzero : ∀ ω : SwCfg d L N hd,
          exitMassBwd hL hd hN β P ω x₀ ((0 : ℕ) * A₁) s_cur (2 * d * 0) (redT x₀) = 0 := by
        intro ω; unfold exitMassBwd extSegBox
        have hmem : redT (L := L) x₀ ∈ boxT (L := L) x₀ ((0 : ℕ) * A₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rhoT_self]⟩
        rw [Finset.sum_eq_single (redT x₀)]
        · simp
        · intro y _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
        · intro h; exact absurd hmem h
      unfold cfgExp
      simp_rw [hzero]
      simp
    | succ m ih =>
      intro s_cur R hRm
      let R₁ : ℕ := min R (m * N)
      let R₂ : ℕ := R - R₁
      have hR_sum : R = R₂ + R₁ := by omega
      have hR1_le : R₁ ≤ m * N := Nat.min_le_right _ _
      have hmulN : (m + 1) * N = m * N + N := by ring
      have hR2_le : R₂ ≤ N := by omega
      have hbox_sub : ∀ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
          ∀ w ∈ boxT (L := L) (liftT x₀ z) A₁, w ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁) := by
        intro z hz w hw
        have hz' : rhoT z (redT (L := L) x₀) ≤ (m : ℝ) * A₁ := (Finset.mem_filter.mp hz).2
        have hw' : rhoT w z ≤ A₁ := by
          have h : rhoT w (redT (L := L) (liftT x₀ z)) ≤ A₁ := (Finset.mem_filter.mp hw).2
          simpa [redT_liftT (L := L) x₀ z] using h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have htri := rhoT_tri w z (redT (L := L) x₀)
        push_cast; linarith
      have hstep_pt : ∀ ω : SwCfg d L N hd,
          exitMassBwd hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R) (redT x₀) ≤
          exitMassBwd hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀) +
          ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
            exitMassBwd hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) z := by
        intro ω
        have hseg_sub : ∀ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), ∀ (s : Fin (numLayers d N)) (k : ℕ) (y x : Tor d L),
            extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s k y x ≤
              extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s k y x := by
          intro z hz s k
          induction k with
          | zero => intro y x; simp [extSegBox]
          | succ k ihk =>
            intro y x
            change (extLayerBox hL hd hN β P ω (liftT x₀ z) A₁ (cycLayer s k) *
                extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s k) y x ≤
              (extLayerBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s k) *
                extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s k) y x
            rw [Matrix.mul_apply, Matrix.mul_apply]
            apply Finset.sum_le_sum; intro w _
            apply mul_le_mul _ (ihk w x) (extSegBox_nonneg hL hd hN hβpos P ω (liftT x₀ z) A₁ s k w x)
              (extLayerBox_nonneg hL hd hN hβpos P ω x₀ _ _ y w)
            unfold extLayerBox
            by_cases h1 : y ∈ boxT (liftT x₀ z) A₁ ∧ w ∈ boxT (liftT x₀ z) A₁
            · have h2 : y ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁) ∧ w ∈ boxT x₀ (((m + 1 : ℕ) : ℝ) * A₁) :=
                ⟨hbox_sub z hz y h1.1, hbox_sub z hz w h1.2⟩
              simp only [h1, h2, le_rfl]
            · simp only [h1, ite_false]; split_ifs
              · exact extLayerMat_nonneg hL hd hN hβpos P ω _ y w
              · exact le_rfl
        have hstay_ge : ∑ y ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁),
            (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R))ᵀ y (redT x₀) ≥
            ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
              (extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) *
              ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
                (extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂))ᵀ y z := by
          have hmul : 2 * d * R = 2 * d * R₂ + 2 * d * R₁ := by rw [hR_sum, mul_add]
          rw [hmul, extSegBox_add, Matrix.transpose_mul]
          calc ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
                (extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) *
                ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
                  (extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂))ᵀ y z
              ≤ ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
                (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) *
                ∑ y ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                  (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R₂))ᵀ y z := by
                apply Finset.sum_le_sum; intro z hz
                apply mul_le_mul
                  (hbox_mono ω _ _ (by push_cast; linarith) _ _ _ _)
                  ?_
                  (Finset.sum_nonneg (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _))
                  (extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
                calc ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
                      (extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂))ᵀ y z
                    ≤ ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
                      (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R₂))ᵀ y z :=
                      Finset.sum_le_sum (fun y _ => hseg_sub z hz _ _ z y)
                  _ ≤ ∑ y ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                      (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R₂))ᵀ y z :=
                      Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => hbox_sub z hz y hy)
                        (fun y _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
            _ ≤ ∑ z : Tor d L,
                (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) *
                ∑ y ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                  (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R₂))ᵀ y z :=
                Finset.sum_le_univ_sum_of_nonneg (fun z => mul_nonneg
                  (extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)
                  (Finset.sum_nonneg (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _)))
            _ = ∑ y ∈ boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁),
                ((extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R₂))ᵀ *
                 (extSegBox hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ) y (redT x₀) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro y _
                rw [Matrix.mul_apply]
                apply Finset.sum_congr rfl; intro z _; ring
        unfold exitMassBwd at *
        have hstep1 : ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
            (extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) *
            (1 - ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
              (extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂))ᵀ y z) ≤
            ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
              (1 - ∑ y ∈ boxT (L := L) (liftT x₀ z) A₁,
                (extSegBox hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂))ᵀ y z) := by
          apply Finset.sum_le_sum; intro z _
          have hp_le1 : (extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁))ᵀ z (redT x₀) ≤ 1 := by
            calc _ ≤ ∑ w : Tor d L, extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀) w :=
                  Finset.single_le_sum (f := fun w => extSegBox hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀) w)
                    (fun _ _ => extSegBox_nonneg hL hd hN hβpos P ω _ _ _ _ _ _) (Finset.mem_univ z)
              _ ≤ 1 := extSegBox_row_sum_le hL hd hN hβpos P ω _ _ _ _ _
          have he_nn := exitMassBwd_nonneg hL hd hN hβpos P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) z
          unfold exitMassBwd at he_nn
          nlinarith
        simp_rw [mul_sub, mul_one] at hstep1
        rw [Finset.sum_sub_distrib] at hstep1
        linarith
      have hcard_le : ((boxT (L := L) x₀ ((m : ℝ) * A₁)).card : ℝ) ≤
          ((boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun z hz => by
          have hz' : rhoT z (redT (L := L) x₀) ≤ (m : ℝ) * A₁ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.trans (by push_cast; linarith)⟩)
      calc cfgExp (L := L) (N := N) (hd := hd) β q
            (fun ω => exitMassBwd hL hd hN β P ω x₀ (((m + 1 : ℕ) : ℝ) * A₁) s_cur (2 * d * R) (redT x₀))
          ≤ cfgExp (L := L) (N := N) (hd := hd) β q
              (fun ω => exitMassBwd hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀)) +
            ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), cfgExp (L := L) (N := N) (hd := hd) β q
              (fun ω => exitMassBwd hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) (redT (liftT x₀ z))) := by
            unfold cfgExp
            have hsum_swap : (∑ ω : SwCfg d L N hd, cfgMass β q ω *
                (exitMassBwd hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀) +
                 ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁),
                   exitMassBwd hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) z)) =
                (∑ ω : SwCfg d L N hd, cfgMass β q ω *
                  exitMassBwd hL hd hN β P ω x₀ ((m : ℝ) * A₁) (cycLayer s_cur (2 * d * R₂)) (2 * d * R₁) (redT x₀)) +
                ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), ∑ ω : SwCfg d L N hd, cfgMass β q ω *
                  exitMassBwd hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) (redT (liftT x₀ z)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro z _
              apply Finset.sum_congr rfl; intro ω _
              rw [redT_liftT]
            rw [← hsum_swap]
            exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hstep_pt ω)
              (cfgMass_nonneg hβpos hN hq0 hq1 ω))
        _ ≤ (m : ℝ) * ((boxT (L := L) x₀ ((m : ℝ) * A₁)).card : ℝ) * Real.exp (-c_prop * β) +
            ∑ _z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), Real.exp (-c_prop * β) := by
            have h1 := ih (cycLayer s_cur (2 * d * R₂)) R₁ hR1_le
            have h2 : ∑ z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), cfgExp (L := L) (N := N) (hd := hd) β q
                (fun ω => exitMassBwd hL hd hN β P ω (liftT x₀ z) A₁ s_cur (2 * d * R₂) (redT (liftT x₀ z))) ≤
                ∑ _z ∈ boxT (L := L) x₀ ((m : ℝ) * A₁), Real.exp (-c_prop * β) :=
              Finset.sum_le_sum (fun z _ => hOneBwd hL hN hβ hq0 hq1 P (liftT x₀ z) hA₁ s_cur hR2_le)
            linarith
        _ = ((m : ℝ) + 1) * ((boxT (L := L) x₀ ((m : ℝ) * A₁)).card : ℝ) * Real.exp (-c_prop * β) := by
            simp; ring
        _ ≤ (((m + 1 : ℕ) : ℝ)) * ((boxT (L := L) x₀ (((m + 1 : ℕ) : ℝ) * A₁)).card : ℝ) * Real.exp (-c_prop * β) := by
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            have hcard_le' : ((boxT (L := L) x₀ ((m : ℝ) * A₁)).card : ℝ) ≤
                ((boxT (L := L) x₀ (((m : ℝ) + 1) * A₁)).card : ℝ) := by simpa [hcast] using hcard_le
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hcard_le' (by positivity)
  intro R hR
  refine (hind n s_start R hR).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact_mod_cast boxT_card_le x₀ (by positivity)

/-- Combined forward + backward confined exit package with shared `(C_prop, c_prop)`. -/
theorem cfgExp_exitMass_package {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (C_prop c_prop : ℝ), 1 ≤ C_prop ∧ 0 < c_prop ∧
      (∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A : ℝ}, C_prop * β ≤ A →
        ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, R ≤ N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMass hL (by omega) hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
          Real.exp (-c_prop * β) ∧
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMassBwd hL (by omega) hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
          Real.exp (-c_prop * β)) ∧
      (∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
        ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A₁ : ℝ}, C_prop * β ≤ A₁ →
        ∀ (s_start : Fin (numLayers d N)) (n : ℕ) {R : ℕ}, R ≤ n * N →
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMass hL (by omega) hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
          (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β) ∧
        cfgExp (L := L) (N := N) (hd := by omega) β q
          (fun ω => exitMassBwd hL (by omega) hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
          (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1f⟩ := cfgExp_exitMass_one_period hd3
  obtain ⟨C₂, c₂, hC₂, hc₂, h1b⟩ := cfgExp_exitMassBwd_one_period hd3
  obtain ⟨C₃, c₃, hC₃, hc₃, hmf⟩ := cfgExp_exitMass_multi_period hd3
  obtain ⟨C₄, c₄, hC₄, hc₄, hmb⟩ := cfgExp_exitMassBwd_multi_period hd3
  let C_prop := max (max C₁ C₂) (max C₃ C₄)
  let c_prop := min (min c₁ c₂) (min c₃ c₄)
  refine ⟨C_prop, c_prop, le_trans hC₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), ?_, ?_⟩
  · intro L N _ hL hN β q hβ hq0 hq1 P x₀ A hA s_start R hR
    have hβ0 : 0 ≤ β := by linarith
    refine ⟨(h1f hL hN hβ hq0 hq1 P x₀ ((mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hβ0).trans hA) s_start hR).trans
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂, min_le_left (min c₁ c₂) (min c₃ c₄)])),
      (h1b hL hN hβ hq0 hq1 P x₀ ((mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hβ0).trans hA) s_start hR).trans
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂, min_le_left (min c₁ c₂) (min c₃ c₄)]))⟩
  · intro L N _ hL hN β q hβ hq0 hq1 P x₀ A₁ hA₁ s_start n R hR
    have hβ0 : 0 ≤ β := by linarith
    refine ⟨(hmf hL hN hβ hq0 hq1 P x₀ ((mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hβ0).trans hA₁) s_start n hR).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₃ c₄, min_le_right (min c₁ c₂) (min c₃ c₄)])) (by positivity)),
      (hmb hL hN hβ hq0 hq1 P x₀ ((mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hβ0).trans hA₁) s_start n hR).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₃ c₄, min_le_right (min c₁ c₂) (min c₃ c₄)])) (by positivity))⟩

end
end TothOCW
