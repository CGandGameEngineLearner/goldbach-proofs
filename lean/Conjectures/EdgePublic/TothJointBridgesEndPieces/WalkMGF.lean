import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.LayeredNetwork
import Conjectures.EdgePublic.TothJointBridgesEndPieces.DiscreteHeat
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RWApproxCoupling

/-!
# Single-Particle Switch-Peeling MGF, Sub-Gaussian Displacement, and First Moment

Proves conditional-independence switch peeling (`edgeExp_peel_single`) for the product Bernoulli
measure `edgeMass β`, and derives for any injective layer sequence (including both forward and
backward contiguous round segments):
- `edgeExp_seqJumps`: exact expected jump count `K * pEdge β N`.
- `edgeExp_exp_seqJumps` & `edgeProb_seqJumps_ge_le`: exact jump-count MGF and Chernoff tail.
- `edgeExp_exp_roundDisp_le`: 1D round-by-round Sub-Gaussian MGF bound
  `E[exp(λ * D_i)] ≤ exp(2*M*p*λ^2 + 8*M*p^2*|λ|)` for `|λ| ≤ 1`.
- `edgeProb_roundDisp_ge_le`: Sub-Gaussian displacement tail `≤ 2 * e * exp(-R^2 / (8*t))`.
- `edgeExp_roundDisp_radius_le`: Euclidean displacement 1st moment `E[radius D] ≤ 36 * d * √t`.
-/

namespace TothJBE

open scoped Classical

noncomputable section

/-! ## Section 1: Edge-Only Permutations, Sequential Walks, and Lifted Displacements -/

/-- Single-layer permutation driven purely by an `EdgeCfg` (all soft pins off). -/
def layerPermE {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (s : Fin (numLayers d N)) : Equiv.Perm (Tor d L) :=
  layerPerm hL hd (mkSwCfg ωe (fun _ => false)) s

/-- Segment permutation driven purely by an `EdgeCfg`. -/
def segPermE {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a k : ℕ) (hk : a + k ≤ numLayers d N) : Equiv.Perm (Tor d L) :=
  segPerm hL hd (mkSwCfg ωe (fun _ => false)) a k hk

lemma layerPermE_apply {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPermE hL hd ωe s x =
      if ωe (edgeSwOf hL hd s x) then mate (layerM hd s) x else x := by
  rfl

lemma layerPermE_invol {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPermE hL hd ωe s (layerPermE hL hd ωe s x) = x := by
  simp only [layerPermE_apply]
  by_cases h : ωe (edgeSwOf hL hd s x) = true
  · simp [h, edgeSwOf_mate hL hd, mate_invol hL]
  · simp [h]

lemma layerPermE_symm {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (s : Fin (numLayers d N)) :
    (layerPermE hL hd ωe s)⁻¹ = layerPermE hL hd ωe s :=
  Equiv.ext (fun x => (Equiv.Perm.inv_eq_iff_eq.mpr (layerPermE_invol hL hd ωe s x).symm).symm)

/-- Expectation under `edgeMass β`. -/
def edgeExp {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (F : EdgeCfg d L N hd → ℝ) : ℝ :=
  ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe * F ωe

lemma edgeExp_add {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) (F G : EdgeCfg d L N hd → ℝ) :
    edgeExp β (fun ωe => F ωe + G ωe) = edgeExp β F + edgeExp β G := by
  unfold edgeExp; simp_rw [mul_add, Finset.sum_add_distrib]

lemma edgeExp_mul_left {d L N : ℕ} [NeZero L] {hd : 0 < d} (β c : ℝ) (F : EdgeCfg d L N hd → ℝ) :
    edgeExp β (fun ωe => c * F ωe) = c * edgeExp β F := by
  unfold edgeExp; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

lemma edgeExp_mono {d L N : ℕ} [NeZero L] {hd : 0 < d} {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    {F G : EdgeCfg d L N hd → ℝ} (hle : ∀ ωe, F ωe ≤ G ωe) :
    edgeExp β F ≤ edgeExp β G :=
  Finset.sum_le_sum (fun ωe _ => mul_le_mul_of_nonneg_left (hle ωe) (edgeMass_nonneg hβ hN ωe))

lemma edgeExp_sum_finset {d L N : ℕ} [NeZero L] {hd : 0 < d} {ι : Type*} (β : ℝ)
    (S : Finset ι) (F : ι → EdgeCfg d L N hd → ℝ) :
    edgeExp β (fun ωe => ∑ i ∈ S, F i ωe) = ∑ i ∈ S, edgeExp β (F i) := by
  unfold edgeExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-- Single-step lifted `ℤ^d` displacement of a particle at `u` crossing layer `s` with switch bit `b`. -/
def stepDispZ {d L N : ℕ} (hd : 0 < d) (s : Fin (numLayers d N)) (u : Tor d L) (b : Bool) : Fin d → ℤ :=
  if b then
    if isAnchor (layerM hd s) u then Pi.single (mdir (layerM hd s)) (1 : ℤ)
    else Pi.single (mdir (layerM hd s)) (-1 : ℤ)
  else 0

lemma redT_add_stepDispZ {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (s : Fin (numLayers d N)) (u : Tor d L) :
    u + redT (L := L) (stepDispZ hd s u (ωe (edgeSwOf hL hd s u))) = layerPermE hL hd ωe s u := by
  rw [layerPermE_apply]
  unfold stepDispZ
  cases hb : ωe (edgeSwOf hL hd s u)
  · simp only [Bool.false_eq_true, ite_false]; funext i; simp [redT]
  · simp only [ite_true]
    unfold mate
    cases ha : isAnchor (layerM hd s) u
    · simp only [Bool.false_eq_true, ite_false]
      funext i; by_cases hi : i = mdir (layerM hd s)
      · subst hi; simp [redT, prevT, Pi.single_eq_same, sub_eq_add_neg]
      · simp [redT, prevT, hi]
    · simp only [ite_true]
      funext i; by_cases hi : i = mdir (layerM hd s)
      · subst hi; simp [redT, stepT, Pi.single_eq_same]
      · simp [redT, stepT, hi]

/-- Particle trajectory along an arbitrary layer sequence `seq : Fin K → Fin (numLayers d N)`. -/
def seqWalk {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L) :
    (k : ℕ) → k ≤ K → Tor d L
  | 0, _ => x
  | k + 1, hk => layerPermE hL hd ωe (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))

/-- Cumulative jump count along `seq`. -/
def seqJumps {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L) :
    (k : ℕ) → k ≤ K → ℕ
  | 0, _ => 0
  | k + 1, hk =>
    seqJumps hL hd ωe seq x k (by omega) +
      if ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))) then 1 else 0

/-- Cumulative lifted `ℤ^d` displacement along `seq`. -/
def seqDisp {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L) :
    (k : ℕ) → k ≤ K → (Fin d → ℤ)
  | 0, _ => 0
  | k + 1, hk =>
    seqDisp hL hd ωe seq x k (by omega) +
      stepDispZ hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))
        (ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))))

lemma seqWalk_eq_add_redT_seqDisp {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    seqWalk hL hd ωe seq x k hk = x + redT (L := L) (seqDisp hL hd ωe seq x k hk) := by
  induction k with
  | zero => funext i; simp [seqWalk, seqDisp, redT]
  | succ k ih =>
    simp only [seqWalk, seqDisp]
    rw [← redT_add_stepDispZ hL hd ωe (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)),
        ih (by omega)]
    funext i; simp only [Pi.add_apply, redT, Int.cast_add]; ring

lemma seqDisp_natAbs_le_seqJumps {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) (i : Fin d) :
    (seqDisp hL hd ωe seq x k hk i).natAbs ≤ seqJumps hL hd ωe seq x k hk := by
  induction k with
  | zero => simp [seqDisp, seqJumps]
  | succ k ih =>
    simp only [seqDisp, seqJumps, Pi.add_apply]
    have hstep : (stepDispZ hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))
        (ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))) i).natAbs ≤
        if ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))) then 1 else 0 := by
      unfold stepDispZ
      cases ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))
      · simp
      · simp only [ite_true]
        split_ifs
        · by_cases hi : i = mdir (layerM hd (seq ⟨k, by omega⟩))
          · subst hi; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hi]
        · by_cases hi : i = mdir (layerM hd (seq ⟨k, by omega⟩))
          · subst hi; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hi]
    have htri := Int.natAbs_add_le (seqDisp hL hd ωe seq x k (by omega) i)
      (stepDispZ hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))
        (ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))) i)
    exact htri.trans (Nat.add_le_add (ih (by omega)) hstep)

lemma seqJumps_mono {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (seq : Fin K → Fin (numLayers d N)) (x : Tor d L)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ K) :
    seqJumps hL hd ωe seq x k₁ (h12.trans hk₂) ≤ seqJumps hL hd ωe seq x k₂ hk₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; exact le_rfl
    · have hle : k₁ ≤ k₂ := by omega
      exact (ih hle (by omega)).trans (Nat.le_add_right _ _)

lemma seqWalk_fwd_eq_segPermE {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a K : ℕ) (hK : a + K ≤ numLayers d N) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    seqWalk hL hd ωe (fun j : Fin K => ⟨a + j.val, by omega⟩) x k hk =
      segPermE hL hd ωe a k (by omega) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seqWalk, segPermE, segPerm, Equiv.Perm.mul_apply]
    rw [ih (by omega)]; rfl

lemma seqWalk_bwd_eq_segPermE_inv {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ωe : EdgeCfg d L N hd) (a K : ℕ) (hK : a + K ≤ numLayers d N) (x : Tor d L) :
    seqWalk hL hd ωe (fun j : Fin K => ⟨a + K - 1 - j.val, by omega⟩) x K le_rfl =
      (segPermE hL hd ωe a K hK)⁻¹ x := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ K) (y : Tor d L),
      seqWalk hL hd ωe (fun j : Fin m => ⟨a + m - 1 - j.val, by omega⟩) y m le_rfl =
        (segPermE hL hd ωe a m (by omega))⁻¹ y := by
    intro m hm
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      have hseg_inv : (segPermE hL hd ωe a (m + 1) (by omega))⁻¹ y =
          (segPermE hL hd ωe a m (by omega))⁻¹ (layerPermE hL hd ωe ⟨a + m, by omega⟩ y) := by
        change ((layerPermE hL hd ωe ⟨a + m, by omega⟩ * segPermE hL hd ωe a m (by omega))⁻¹) y = _
        rw [mul_inv_rev, Equiv.Perm.mul_apply, layerPermE_symm]
      rw [hseg_inv, ← ih (by omega)]
      -- Compare `seqWalk` of length `m + 1` to 1st step followed by `seqWalk` of length `m`:
      have hshift : ∀ (k : ℕ) (hk : k ≤ m),
          seqWalk hL hd ωe (fun j : Fin (m + 1) => ⟨a + (m + 1) - 1 - j.val, by omega⟩) y (k + 1) (by omega) =
            seqWalk hL hd ωe (fun j : Fin m => ⟨a + m - 1 - j.val, by omega⟩)
              (layerPermE hL hd ωe ⟨a + m, by omega⟩ y) k hk := by
        intro k hk
        induction k with
        | zero =>
          simp only [seqWalk]; congr 1
        | succ k ihk =>
          rw [seqWalk, ihk (by omega), seqWalk]
          congr 2; apply Fin.ext; dsimp only; omega
      exact hshift m le_rfl
  exact hgen K le_rfl x

/-! ## Section 2: Conditional-Independence Switch Peeling for `edgeMass` -/

/-- Exact total mass of `edgeMass` is `1`. -/
lemma sum_edgeMass_eq_one {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ) :
    ∑ ωe : EdgeCfg d L N hd, edgeMass β ωe = 1 := by
  unfold edgeMass
  rw [← Fintype.prod_sum (fun (_ : EdgeSw d L N hd) (b : Bool) => if b then pEdge β N else 1 - pEdge β N)]
  apply Finset.prod_eq_one; intro _ _; rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring

lemma edgeExp_const {d L N : ℕ} [NeZero L] {hd : 0 < d} (β c : ℝ) :
    edgeExp (d := d) (L := L) (N := N) (hd := hd) β (fun _ => c) = c := by
  unfold edgeExp; rw [← Finset.sum_mul, sum_edgeMass_eq_one, one_mul]

/-- Conditional-independence peeling of a single switch `eOf ωe ∉ S` determined by switches in `S`. -/
theorem edgeExp_peel_single {d L N : ℕ} [NeZero L] {hd : 0 < d} (β : ℝ)
    (S : Finset (EdgeSw d L N hd))
    (F : EdgeCfg d L N hd → ℝ)
    (eOf : EdgeCfg d L N hd → EdgeSw d L N hd)
    (g : EdgeCfg d L N hd → Bool → ℝ)
    (hF : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → F ω₁ = F ω₂)
    (heOf : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → eOf ω₁ = eOf ω₂)
    (heNot : ∀ ωe, eOf ωe ∉ S)
    (hg : ∀ ω₁ ω₂ b, (∀ e ∈ S, ω₁ e = ω₂ e) → g ω₁ b = g ω₂ b) :
    edgeExp β (fun ωe => F ωe * g ωe (ωe (eOf ωe))) =
      edgeExp β (fun ωe => F ωe * ((1 - pEdge β N) * g ωe false + pEdge β N * g ωe true)) := by
  let Sc : Finset (EdgeSw d L N hd) := Finset.univ \ S
  let w : Bool → ℝ := fun b => if b then pEdge β N else 1 - pEdge β N
  let eSplit : EdgeCfg d L N hd ≃ (↥S → Bool) × (↥Sc → Bool) :=
    { toFun := fun ω => (fun e => ω e.1, fun e => ω e.1)
      invFun := fun p e =>
        if h : e ∈ S then p.1 ⟨e, h⟩
        else p.2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun ω => by funext e; by_cases h : e ∈ S <;> simp [h]
      right_inv := fun p => by
        ext e
        · simp [e.2]
        · simp [(Finset.mem_sdiff.mp e.2).2] }
  have hmass_split : ∀ (ω₁ : ↥S → Bool) (ω₂ : ↥Sc → Bool),
      edgeMass β (eSplit.symm (ω₁, ω₂)) =
        (∏ e : ↥S, w (ω₁ e)) * (∏ e : ↥Sc, w (ω₂ e)) := by
    intro ω₁ ω₂
    unfold edgeMass
    have hunion : Finset.univ = S ∪ Sc := by
      ext e; simp [Sc]
    have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
    rw [hunion, Finset.prod_union hdisj, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sc]
    congr 1
    · apply Finset.prod_congr rfl; intro e _; simp [eSplit, e.2, w]
    · apply Finset.prod_congr rfl; intro e _; simp [eSplit, (Finset.mem_sdiff.mp e.2).2, w]
  have hsum_Sc : ∀ (T : Finset (EdgeSw d L N hd)),
      ∑ ω : ↥T → Bool, (∏ e : ↥T, w (ω e)) = 1 := by
    intro T
    rw [← Fintype.prod_sum (fun (_ : ↥T) (b : Bool) => w b)]
    apply Finset.prod_eq_one; intro _ _; rw [Fintype.sum_bool]
    dsimp only [w]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  unfold edgeExp
  rw [← Equiv.sum_comp eSplit.symm, ← Equiv.sum_comp eSplit.symm,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ω₁ _
  let ωbase : EdgeCfg d L N hd := eSplit.symm (ω₁, fun _ => false)
  have hagree : ∀ (ω₂ : ↥Sc → Bool) (e : EdgeSw d L N hd), e ∈ S →
      eSplit.symm (ω₁, ω₂) e = ωbase e := fun ω₂ e he => by simp [ωbase, eSplit, he]
  let eStar : ↥Sc := ⟨eOf ωbase, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heNot ωbase⟩⟩
  let Rest : Finset (EdgeSw d L N hd) := Sc.erase eStar.1
  let eBit : (↥Sc → Bool) ≃ Bool × (↥Rest → Bool) :=
    { toFun := fun ω₂ => (ω₂ eStar, fun e => ω₂ ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
      invFun := fun p e =>
        if h : e = eStar then p.1
        else p.2 ⟨e.1, Finset.mem_erase.mpr ⟨fun heq => h (Subtype.ext heq), e.2⟩⟩
      left_inv := fun ω₂ => by funext e; by_cases h : e = eStar <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i e
          have hne : (⟨e.1, Finset.mem_of_mem_erase e.2⟩ : ↥Sc) ≠ eStar :=
            fun h => (Finset.mem_erase.mp e.2).1 (congrArg Subtype.val h)
          simp [hne] }
  have hmass_Sc : ∀ (b : Bool) (ω₃ : ↥Rest → Bool),
      (∏ e : ↥Sc, w (eBit.symm (b, ω₃) e)) = w b * (∏ e : ↥Rest, w (ω₃ e)) := by
    intro b ω₃
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ eStar)]
    congr 1
    · simp [eBit]
    · refine Finset.prod_bij (fun (e : ↥Sc) he => ⟨e.1, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by cases a; cases b; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
        (fun r _ => ⟨⟨r.1, Finset.mem_of_mem_erase r.2⟩,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp r.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
        (fun e he => by
          have hne : e ≠ eStar := (Finset.mem_erase.mp he).1
          simp [eBit, hne])
  -- LHS inner sum over `ω₂`:
  have hLHS : ∑ ω₂ : ↥Sc → Bool,
      edgeMass β (eSplit.symm (ω₁, ω₂)) * (F (eSplit.symm (ω₁, ω₂)) *
        g (eSplit.symm (ω₁, ω₂)) (eSplit.symm (ω₁, ω₂) (eOf (eSplit.symm (ω₁, ω₂))))) =
      (∏ e : ↥S, w (ω₁ e)) * (F ωbase * ((1 - pEdge β N) * g ωbase false + pEdge β N * g ωbase true)) := by
    have hrew : ∀ ω₂ : ↥Sc → Bool,
        edgeMass β (eSplit.symm (ω₁, ω₂)) * (F (eSplit.symm (ω₁, ω₂)) *
          g (eSplit.symm (ω₁, ω₂)) (eSplit.symm (ω₁, ω₂) (eOf (eSplit.symm (ω₁, ω₂))))) =
        ((∏ e : ↥S, w (ω₁ e)) * F ωbase) * ((∏ e : ↥Sc, w (ω₂ e)) * g ωbase (ω₂ eStar)) := by
      intro ω₂
      rw [hmass_split, hF _ ωbase (hagree ω₂), heOf _ ωbase (hagree ω₂)]
      have hbit : eSplit.symm (ω₁, ω₂) (eOf ωbase) = ω₂ eStar := by
        simp [eSplit, eStar, heNot ωbase]
      rw [hbit, hg _ ωbase _ (hagree ω₂)]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [← Equiv.sum_comp eBit.symm, Fintype.sum_prod_type]
    have hbit_eval : ∀ (b : Bool) (ω₃ : ↥Rest → Bool),
        (∏ e : ↥Sc, w (eBit.symm (b, ω₃) e)) * g ωbase (eBit.symm (b, ω₃) eStar) =
        (w b * g ωbase b) * (∏ e : ↥Rest, w (ω₃ e)) := by
      intro b ω₃; rw [hmass_Sc]; simp [eBit]; ring
    simp_rw [hbit_eval, ← Finset.mul_sum, hsum_Sc Rest, mul_one, Fintype.sum_bool]
    dsimp only [w]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
  -- RHS inner sum over `ω₂`:
  have hRHS : ∑ ω₂ : ↥Sc → Bool,
      edgeMass β (eSplit.symm (ω₁, ω₂)) * (F (eSplit.symm (ω₁, ω₂)) *
        ((1 - pEdge β N) * g (eSplit.symm (ω₁, ω₂)) false + pEdge β N * g (eSplit.symm (ω₁, ω₂)) true)) =
      (∏ e : ↥S, w (ω₁ e)) * (F ωbase * ((1 - pEdge β N) * g ωbase false + pEdge β N * g ωbase true)) := by
    have hrew : ∀ ω₂ : ↥Sc → Bool,
        edgeMass β (eSplit.symm (ω₁, ω₂)) * (F (eSplit.symm (ω₁, ω₂)) *
          ((1 - pEdge β N) * g (eSplit.symm (ω₁, ω₂)) false + pEdge β N * g (eSplit.symm (ω₁, ω₂)) true)) =
        ((∏ e : ↥S, w (ω₁ e)) * (F ωbase * ((1 - pEdge β N) * g ωbase false + pEdge β N * g ωbase true))) *
          (∏ e : ↥Sc, w (ω₂ e)) := by
      intro ω₂
      rw [hmass_split, hF _ ωbase (hagree ω₂), hg _ ωbase false (hagree ω₂), hg _ ωbase true (hagree ω₂)]
      ring
    simp_rw [hrew, ← Finset.mul_sum, hsum_Sc Sc, mul_one]
  rw [hLHS, hRHS]

/-! ## Section 3: Exact Jump Mean, Jump MGF, and Chernoff Bound -/

/-- Set of edge switches belonging to the first `k` layers of `seq`. -/
def seqSwSet {d L N K : ℕ} [NeZero L] (hd : 0 < d)
    (seq : Fin K → Fin (numLayers d N)) (k : ℕ) : Finset (EdgeSw d L N hd) :=
  Finset.univ.filter (fun e => ∃ j : Fin K, j.val < k ∧ e.1.1 = seq j)

lemma seqWalk_depends_on_seqSwSet {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (seq : Fin K → Fin (numLayers d N)) (x : Tor d L) (k : ℕ) (hk : k ≤ K)
    {ω₁ ω₂ : EdgeCfg d L N hd} (hag : ∀ e ∈ seqSwSet hd seq k, ω₁ e = ω₂ e) :
    seqWalk hL hd ω₁ seq x k hk = seqWalk hL hd ω₂ seq x k hk ∧
    seqJumps hL hd ω₁ seq x k hk = seqJumps hL hd ω₂ seq x k hk ∧
    seqDisp hL hd ω₁ seq x k hk = seqDisp hL hd ω₂ seq x k hk := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hprev : ∀ e ∈ seqSwSet hd seq k, ω₁ e = ω₂ e := fun e he => by
      apply hag e
      simp only [seqSwSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      obtain ⟨j, hjk, hje⟩ := he
      exact ⟨j, by omega, hje⟩
    obtain ⟨hw, hj, hdsp⟩ := ih (by omega) hprev
    have he_mem : edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ω₁ seq x k (by omega)) ∈
        seqSwSet hd seq (k + 1) := by
      simp only [seqSwSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨k, by omega⟩, by dsimp only; omega, ?_⟩
      unfold edgeSwOf; split_ifs <;> rfl
    have hbit : ω₁ (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ω₁ seq x k (by omega))) =
        ω₂ (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ω₂ seq x k (by omega))) := by
      rw [← hw]; exact hag _ he_mem
    refine ⟨?_, ?_, ?_⟩
    · rw [seqWalk, seqWalk, layerPermE_apply, layerPermE_apply, hbit, hw]
    · rw [seqJumps, seqJumps, hj, hbit]
    · rw [seqDisp, seqDisp, hdsp, hbit, hw]

lemma edgeSwOf_notMem_seqSwSet {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq)
    {k : ℕ} (hk : k < K) (u : Tor d L) :
    edgeSwOf hL hd (seq ⟨k, hk⟩) u ∉ seqSwSet hd seq k := by
  simp only [seqSwSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro j hjk hlay
  have heq_lay : (edgeSwOf hL hd (seq ⟨k, hk⟩) u).1.1 = seq ⟨k, hk⟩ := by
    unfold edgeSwOf; split_ifs <;> rfl
  rw [heq_lay] at hlay
  have hval := congrArg Fin.val (hinj hlay)
  dsimp only at hval
  omega

/-- Exact expected jump count along any injective layer sequence `seq`. -/
theorem edgeExp_seqJumps {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (β : ℝ)
    {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    edgeExp β (fun ωe => (seqJumps hL hd ωe seq x k hk : ℝ)) = (k : ℝ) * pEdge β N := by
  induction k with
  | zero => simp [seqJumps, edgeExp]
  | succ k ih =>
    have hsplit : (fun ωe => (seqJumps hL hd ωe seq x (k + 1) hk : ℝ)) =
        fun ωe => (seqJumps hL hd ωe seq x k (by omega) : ℝ) +
          (1 : ℝ) * (if ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))) then 1 else 0) := by
      funext ωe; simp only [seqJumps, Nat.cast_add, one_mul]; split_ifs <;> simp
    rw [hsplit, edgeExp_add, ih (by omega)]
    have hpeel := edgeExp_peel_single β (seqSwSet hd seq k)
      (fun _ => (1 : ℝ))
      (fun ωe => edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))
      (fun _ b => if b then (1 : ℝ) else 0)
      (fun _ _ _ => rfl)
      (fun _ _ hag => by rw [(seqWalk_depends_on_seqSwSet hL hd seq x k (by omega) hag).1])
      (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
      (fun _ _ _ _ => rfl)
    rw [hpeel]
    have hconst : (fun _ : EdgeCfg d L N hd => (1 : ℝ) * ((1 - pEdge β N) * (if false then (1 : ℝ) else 0) +
        pEdge β N * (if true then (1 : ℝ) else 0))) = fun _ => pEdge β N := by
      funext _; simp
    rw [hconst, edgeExp_const]; push_cast; ring

/-- Exact exponential MGF of total jumps along any injective layer sequence `seq`. -/
theorem edgeExp_exp_seqJumps {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (β lam : ℝ)
    {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) :
    edgeExp β (fun ωe => Real.exp (lam * (seqJumps hL hd ωe seq x k hk : ℝ))) =
      (1 - pEdge β N + pEdge β N * Real.exp lam) ^ k := by
  induction k with
  | zero =>
    simp only [seqJumps, Nat.cast_zero, mul_zero, Real.exp_zero, pow_zero]
    exact edgeExp_const β 1
  | succ k ih =>
    have hsplit : (fun ωe => Real.exp (lam * (seqJumps hL hd ωe seq x (k + 1) hk : ℝ))) =
        fun ωe => Real.exp (lam * (seqJumps hL hd ωe seq x k (by omega) : ℝ)) *
          (if ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega))) then Real.exp lam else 1) := by
      funext ωe; simp only [seqJumps, Nat.cast_add]
      cases ωe (edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))
      · simp
      · simp only [ite_true, Nat.cast_one, mul_add, mul_one, Real.exp_add]
    rw [hsplit]
    have hpeel := edgeExp_peel_single β (seqSwSet hd seq k)
      (fun ωe => Real.exp (lam * (seqJumps hL hd ωe seq x k (by omega) : ℝ)))
      (fun ωe => edgeSwOf hL hd (seq ⟨k, by omega⟩) (seqWalk hL hd ωe seq x k (by omega)))
      (fun _ b => if b then Real.exp lam else 1)
      (fun _ _ hag => by rw [(seqWalk_depends_on_seqSwSet hL hd seq x k (by omega) hag).2.1])
      (fun _ _ hag => by rw [(seqWalk_depends_on_seqSwSet hL hd seq x k (by omega) hag).1])
      (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
      (fun _ _ _ _ => rfl)
    rw [hpeel]
    have hfact : (fun ωe : EdgeCfg d L N hd =>
        Real.exp (lam * (seqJumps hL hd ωe seq x k (by omega) : ℝ)) *
          ((1 - pEdge β N) * (if false then Real.exp lam else 1) +
           pEdge β N * (if true then Real.exp lam else 1))) =
        fun ωe => (1 - pEdge β N + pEdge β N * Real.exp lam) *
          Real.exp (lam * (seqJumps hL hd ωe seq x k (by omega) : ℝ)) := by
      funext ωe; simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]; ring
    rw [hfact, edgeExp_mul_left, ih (by omega), pow_succ']

/-- Chernoff tail bound on total jumps along an injective layer sequence `seq`. -/
theorem edgeProb_seqJumps_ge_le {d L N K : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    {β : ℝ} (hβ : 0 < β) (hN : 0 < N)
    {seq : Fin K → Fin (numLayers d N)} (hinj : Function.Injective seq) (x : Tor d L)
    (k : ℕ) (hk : k ≤ K) {lam R : ℝ} (hlam : 0 ≤ lam) :
    edgeProb β (fun ωe => R ≤ (seqJumps hL hd ωe seq x k hk : ℝ)) ≤
      Real.exp (-lam * R + (k : ℝ) * pEdge β N * (Real.exp lam - 1)) := by
  have hmarkov : Real.exp (lam * R) * edgeProb β (fun ωe => R ≤ (seqJumps hL hd ωe seq x k hk : ℝ)) ≤
      edgeExp β (fun ωe => Real.exp (lam * (seqJumps hL hd ωe seq x k hk : ℝ))) := by
    unfold edgeProb edgeExp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro ωe _
    by_cases h : R ≤ (seqJumps hL hd ωe seq x k hk : ℝ)
    · simp only [h, ite_true]
      rw [mul_comm (Real.exp (lam * R))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam))
        (edgeMass_nonneg hβ hN ωe)
    · simp only [h, ite_false, mul_zero]
      exact mul_nonneg (edgeMass_nonneg hβ hN ωe) (Real.exp_pos _).le
  rw [edgeExp_exp_seqJumps hL hd β lam hinj x k hk] at hmarkov
  have hbase : 1 - pEdge β N + pEdge β N * Real.exp lam ≤ Real.exp (pEdge β N * (Real.exp lam - 1)) := by
    have h1 := Real.add_one_le_exp (pEdge β N * (Real.exp lam - 1))
    linarith
  have hbase_nn : 0 ≤ 1 - pEdge β N + pEdge β N * Real.exp lam := by
    have := sub_nonneg.mpr (pEdge_lt_one (β := β) (N := N)).le
    have := (pEdge_pos hβ hN).le
    positivity
  have hpow : (1 - pEdge β N + pEdge β N * Real.exp lam) ^ k ≤
      Real.exp ((k : ℝ) * pEdge β N * (Real.exp lam - 1)) := by
    calc (1 - pEdge β N + pEdge β N * Real.exp lam) ^ k
        ≤ (Real.exp (pEdge β N * (Real.exp lam - 1))) ^ k := pow_le_pow_left₀ hbase_nn hbase k
      _ = Real.exp ((k : ℝ) * pEdge β N * (Real.exp lam - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hmul := (hmarkov.trans hpow)
  have hinv := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-lam * R)).le
  rw [← mul_assoc, ← Real.exp_add, show -lam * R + lam * R = 0 by ring, Real.exp_zero, one_mul,
      ← Real.exp_add] at hinv
  exact hinv

/-! ## Section 4: Sub-Gaussian Round-Displacement MGF and First Moment -/

private lemma exp_le_quad_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 3) hx (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac3] at hb
  have hle := (abs_le.mp hb).2
  have hcube : |x| ^ 3 ≤ x ^ 2 := by
    have h1 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [h1, sq_abs]
    calc |x| * x ^ 2 ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      _ = x ^ 2 := one_mul _
  have hcoef : ((Nat.succ 3 : ℕ) : ℝ) / (6 * 3) = 2 / 9 := by norm_num
  rw [hcoef] at hle
  linarith [sq_nonneg x]

private lemma one_round_1D_mgf_le {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam : |lam| ≤ 1) (sgn : Bool) :
    (1 - p) ^ 2 + p * (1 - p) * (Real.exp lam + Real.exp (-lam)) +
      p ^ 2 * Real.exp (if sgn then 2 * lam else -2 * lam) ≤
      Real.exp (2 * p * lam ^ 2 + 8 * p ^ 2 * |lam|) := by
  have hcosh : Real.exp lam + Real.exp (-lam) ≤ 2 + 2 * lam ^ 2 := by
    have h1 := exp_le_quad_of_abs_le_one hlam
    have h2 := exp_le_quad_of_abs_le_one (by rwa [abs_neg] : |-lam| ≤ 1)
    linarith [show (-lam) ^ 2 = lam ^ 2 by ring]
  have hexp2 : Real.exp (if sgn then 2 * lam else -2 * lam) ≤ 1 + 8 * |lam| := by
    have hle_abs : (if sgn then 2 * lam else -2 * lam) ≤ 2 * |lam| := by
      cases sgn <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · linarith [neg_le_abs lam]
      · linarith [le_abs_self lam]
    have h1 : Real.exp (if sgn then 2 * lam else -2 * lam) ≤ Real.exp (2 * |lam|) :=
      Real.exp_le_exp.mpr hle_abs
    have h2 : Real.exp (2 * |lam|) = (Real.exp |lam|) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp |lam| ≤ 1 + 2 * |lam| := by
      have habs : |(|lam|)| ≤ 1 := by rwa [abs_abs]
      have ha := exp_le_quad_of_abs_le_one habs
      have hsq : |lam| ^ 2 ≤ |lam| := by nlinarith [abs_nonneg lam]
      linarith
    have h4 : (Real.exp |lam|) ^ 2 ≤ (1 + 2 * |lam|) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h3 2
    have h5 : (1 + 2 * |lam|) ^ 2 ≤ 1 + 8 * |lam| := by nlinarith [abs_nonneg lam]
    linarith
  have hpoly : (1 - p) ^ 2 + p * (1 - p) * (Real.exp lam + Real.exp (-lam)) +
      p ^ 2 * Real.exp (if sgn then 2 * lam else -2 * lam) ≤
      1 + 2 * p * lam ^ 2 + 8 * p ^ 2 * |lam| := by
    have hterm1 : p * (1 - p) * (Real.exp lam + Real.exp (-lam)) ≤ p * (1 - p) * (2 + 2 * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hcosh (mul_nonneg hp0 (sub_nonneg.mpr hp1))
    have hterm2 : p ^ 2 * Real.exp (if sgn then 2 * lam else -2 * lam) ≤ p ^ 2 * (1 + 8 * |lam|) :=
      mul_le_mul_of_nonneg_left hexp2 (sq_nonneg p)
    have hdrop : p * (1 - p) * (2 * lam ^ 2) ≤ 2 * p * lam ^ 2 := by
      nlinarith [sq_nonneg lam, hp0, hp1]
    nlinarith [hterm1, hterm2, hdrop]
  exact hpoly.trans (by linarith [Real.add_one_le_exp (2 * p * lam ^ 2 + 8 * p ^ 2 * |lam|)])

/-- Forward layer sequence of `M` full rounds starting from a round-aligned layer `s₀`. -/
def fwdRoundSeq {d N : ℕ} (s₀ : Fin (numLayers d N)) (M : ℕ) : Fin (2 * d * M) → Fin (numLayers d N) :=
  fun j => cycLayer s₀ j.val

/-- Backward (time-reversed) layer sequence of `M` full rounds ending at `s₀ + 2*d*M - 1`. -/
def bwdRoundSeq {d N : ℕ} (s₀ : Fin (numLayers d N)) (M : ℕ) : Fin (2 * d * M) → Fin (numLayers d N) :=
  fun j => cycLayer s₀ (2 * d * M - 1 - j.val)

lemma fwdRoundSeq_injective {d N : ℕ} {s₀ : Fin (numLayers d N)} {M : ℕ} (hMN : M ≤ N) :
    Function.Injective (fwdRoundSeq s₀ M) := by
  intro a b h
  have hval := congrArg Fin.val h
  dsimp only [fwdRoundSeq, cycLayer] at hval
  have hlen : 2 * d * M ≤ numLayers d N := by unfold numLayers; nlinarith
  have hmod : (s₀.val + a.val) % numLayers d N = (s₀.val + b.val) % numLayers d N := hval
  have ha : a.val < numLayers d N := lt_of_lt_of_le a.isLt hlen
  have hb : b.val < numLayers d N := lt_of_lt_of_le b.isLt hlen
  have hs : s₀.val < numLayers d N := s₀.isLt
  by_cases h1 : s₀.val + a.val < numLayers d N <;> by_cases h2 : s₀.val + b.val < numLayers d N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact Fin.ext (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod
    exact Fin.ext (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact Fin.ext (by omega)

lemma bwdRoundSeq_injective {d N : ℕ} {s₀ : Fin (numLayers d N)} {M : ℕ} (hMN : M ≤ N) :
    Function.Injective (bwdRoundSeq s₀ M) := by
  intro a b h
  have h1 := fwdRoundSeq_injective (s₀ := s₀) (M := M) hMN
    (a₁ := ⟨2 * d * M - 1 - a.val, by omega⟩)
    (a₂ := ⟨2 * d * M - 1 - b.val, by omega⟩) h
  have hval := congrArg Fin.val h1
  dsimp only at hval
  exact Fin.ext (by omega)

/-- Sub-Gaussian MGF bound for a single coordinate of `seqDisp` over `M ≤ N` rounds
(works identically for both `fwdRoundSeq` and `bwdRoundSeq`). -/
theorem edgeExp_exp_roundDisp_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (hMN : M ≤ N) (fwd : Bool) (x : Tor d L) (i : Fin d) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
    edgeExp β (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ))) ≤
      Real.exp (2 * (M : ℝ) * pEdge β N * lam ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |lam|) := by
  intro seq
  have hinj : Function.Injective seq := by
    dsimp only [seq]; cases fwd
    · exact bwdRoundSeq_injective hMN
    · exact fwdRoundSeq_injective hMN
  have hmod_cyc : ∀ k : ℕ, (cycLayer s₀ k).val % (2 * d) = k % (2 * d) := by
    intro k; dsimp only [cycLayer]
    have h2d_dvd : (2 * d) ∣ numLayers d N := ⟨N, by unfold numLayers; ring⟩
    rw [Nat.mod_mod_of_dvd _ h2d_dvd, Nat.add_mod, hs₀, zero_add, Nat.mod_mod]
  -- Index within each round `0 .. 2*d-1` where coordinate `i` moves:
  let off : ℕ := if fwd then 2 * i.val else 2 * (d - 1 - i.val)
  have hoff_lt : off + 1 < 2 * d := by dsimp only [off]; cases fwd <;> simp <;> omega
  have hpair_info : ∀ (r : ℕ) (hr : r < M),
      mdir (layerM hd (seq ⟨2 * d * r + off, by nlinarith⟩)) = i ∧
      mdir (layerM hd (seq ⟨2 * d * r + off + 1, by nlinarith⟩)) = i ∧
      mpar (layerM hd (seq ⟨2 * d * r + off + 1, by nlinarith⟩)) =
        1 - mpar (layerM hd (seq ⟨2 * d * r + off, by nlinarith⟩)) ∧
      ∀ (j : ℕ) (hj : j < 2 * d), j ≠ off → j ≠ off + 1 →
        mdir (layerM hd (seq ⟨2 * d * r + j, by nlinarith⟩)) ≠ i := by
    intro r hr
    have hrM : 2 * d * r + 2 * d ≤ 2 * d * M := by nlinarith
    have hseq_mod : ∀ (j : ℕ) (hj : j < 2 * d),
        (seq ⟨2 * d * r + j, by omega⟩).val % (2 * d) =
          if fwd then j else 2 * d - 1 - j := by
      intro j hj; dsimp only [seq]; cases fwd
      · simp only [Bool.false_eq_true, ite_false, bwdRoundSeq]
        rw [hmod_cyc]
        have hM1 : 2 * d * (M - 1 - r) + 2 * d * r + 2 * d = 2 * d * M := by
          have hsum : (M - 1 - r) + r + 1 = M := by omega
          calc 2 * d * (M - 1 - r) + 2 * d * r + 2 * d = 2 * d * ((M - 1 - r) + r + 1) := by ring
            _ = 2 * d * M := by rw [hsum]
        have hrew : 2 * d * M - 1 - (2 * d * r + j) = 2 * d * (M - 1 - r) + (2 * d - 1 - j) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · simp only [ite_true, fwdRoundSeq]
        rw [hmod_cyc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Fin.ext; simp only [mdir, layerM, hseq_mod off (by omega)]
      dsimp only [off]; cases fwd <;> simp; omega
    · apply Fin.ext; simp only [mdir, layerM, show 2 * d * r + off + 1 = 2 * d * r + (off + 1) by omega,
        hseq_mod (off + 1) (by omega)]
      dsimp only [off]; cases fwd <;> simp <;> omega
    · simp only [mpar, layerM, show 2 * d * r + off + 1 = 2 * d * r + (off + 1) by omega,
        hseq_mod off (by omega), hseq_mod (off + 1) (by omega)]
      dsimp only [off]; cases fwd <;> simp; omega
    · intro j hj hne0 hne1 heq
      have hv := congrArg Fin.val heq
      simp only [mdir, layerM, hseq_mod j hj] at hv
      dsimp only [off] at hne0 hne1; cases fwd <;> simp at hv hne0 hne1 <;> omega
  -- Key step: prove by induction on `r ≤ M` that `E[exp(lam * D_{2*d*r})] ≤ exp(r * c)`:
  let c : ℝ := 2 * pEdge β N * lam ^ 2 + 8 * (pEdge β N) ^ 2 * |lam|
  have hind : ∀ (r : ℕ) (hr : r ≤ M),
      edgeExp β (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * r) (by nlinarith) i : ℝ))) ≤
        Real.exp ((r : ℝ) * c) := by
    intro r hr
    induction r with
    | zero =>
      simp only [seqDisp, Pi.zero_apply, Int.cast_zero, mul_zero, Real.exp_zero,
        Nat.cast_zero, zero_mul]
      rw [edgeExp_const]
    | succ r ihr =>
      have hr_add : 2 * d * (r + 1) = 2 * d * r + 2 * d := by ring
      have hrM : 2 * d * (r + 1) ≤ 2 * d * M := Nat.mul_le_mul_left (2 * d) hr
      have hinfo := hpair_info r (by omega)
      set k₀ := 2 * d * r + off
      -- Layers in round `r` other than `k₀` and `k₀ + 1` do not change coordinate `i`:
      have hstep_other : ∀ (k : ℕ) (hk : k < 2 * d * M) (ωe : EdgeCfg d L N hd),
          mdir (layerM hd (seq ⟨k, hk⟩)) ≠ i →
          seqDisp hL hd ωe seq x (k + 1) (by omega) i = seqDisp hL hd ωe seq x k (by omega) i := by
        intro k hk ωe hne
        simp only [seqDisp, Pi.add_apply, stepDispZ]
        split_ifs <;> simp [Pi.single_eq_of_ne hne.symm]
      have hdisp_after : ∀ ωe : EdgeCfg d L N hd,
          seqDisp hL hd ωe seq x (2 * d * (r + 1)) hrM i =
            seqDisp hL hd ωe seq x (k₀ + 2) (by omega) i := by
        intro ωe
        have hgo : ∀ (t : ℕ) (ht : k₀ + 2 + t ≤ 2 * d * (r + 1)),
            seqDisp hL hd ωe seq x (k₀ + 2 + t) (by omega) i =
              seqDisp hL hd ωe seq x (k₀ + 2) (by omega) i := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht =>
            have hj_lt : off + 2 + t < 2 * d := by omega
            have hidx : k₀ + 2 + t = 2 * d * r + (off + 2 + t) := by omega
            have hne := hinfo.2.2.2 (off + 2 + t) hj_lt (by omega) (by omega)
            have hne' : mdir (layerM hd (seq ⟨k₀ + 2 + t, by omega⟩)) ≠ i := by
              have hfin : (⟨k₀ + 2 + t, by omega⟩ : Fin (2 * d * M)) = ⟨2 * d * r + (off + 2 + t), by omega⟩ :=
                Fin.ext hidx
              rwa [hfin]
            exact (hstep_other (k₀ + 2 + t) (by omega) ωe hne').trans (iht (by omega))
        simpa [show k₀ + 2 + (2 * d * (r + 1) - (k₀ + 2)) = 2 * d * (r + 1) by omega] using
          hgo (2 * d * (r + 1) - (k₀ + 2)) (by omega)
      have hdisp_before : ∀ ωe : EdgeCfg d L N hd,
          seqDisp hL hd ωe seq x k₀ (by omega) i =
            seqDisp hL hd ωe seq x (2 * d * r) (by omega) i := by
        intro ωe
        have hgo : ∀ (t : ℕ) (ht : t ≤ off),
            seqDisp hL hd ωe seq x (2 * d * r + t) (by omega) i =
              seqDisp hL hd ωe seq x (2 * d * r) (by omega) i := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht =>
            have hne := hinfo.2.2.2 t (by omega) (by omega) (by omega)
            exact (hstep_other (2 * d * r + t) (by omega) ωe hne).trans (iht (by omega))
        exact hgo off le_rfl
      -- Compute the 2-layer increment at `k₀` and `k₀ + 1` given `u := seqWalk ... k₀`:
      let sA := seq ⟨k₀, by omega⟩
      let sB := seq ⟨k₀ + 1, by omega⟩
      have hmdirA : mdir (layerM hd sA) = i := hinfo.1
      have hmdirB : mdir (layerM hd sB) = i := hinfo.2.1
      have hmparB : mpar (layerM hd sB) = 1 - mpar (layerM hd sA) := hinfo.2.2.1
      -- Anchor relation between `sA` and `sB` at `u` vs `mate (layerM sA) u`:
      have hanch_same : ∀ u : Tor d L, isAnchor (layerM hd sB) u = !isAnchor (layerM hd sA) u := by
        intro u; unfold isAnchor; rw [hmdirB, hmdirA, hmparB]
        have hm : mpar (layerM hd sA) = 0 ∨ mpar (layerM hd sA) = 1 := by unfold mpar; omega
        have hu : (u i).val % 2 = 0 ∨ (u i).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hm with hm | hm <;> rcases hu with hu | hu <;> simp [hm, hu]
      have hanch_mate : ∀ u : Tor d L,
          isAnchor (layerM hd sB) (mate (layerM hd sA) u) = isAnchor (layerM hd sA) u := by
        intro u
        rw [hanch_same]
        have hflip : isAnchor (layerM hd sA) (mate (layerM hd sA) u) = !isAnchor (layerM hd sA) u := by
          unfold mate; cases h : isAnchor (layerM hd sA) u
          · simp [isAnchor_prevT hL, h]
          · simp [isAnchor_stepT hL, h]
        rw [hflip]; cases isAnchor (layerM hd sA) u <;> rfl
      -- Peel `k₀ + 1` then `k₀`:
      let F0 : EdgeCfg d L N hd → ℝ := fun ωe =>
        Real.exp (lam * (seqDisp hL hd ωe seq x k₀ (by omega) i : ℝ))
      let gB : EdgeCfg d L N hd → Bool → ℝ := fun ωe bB =>
        Real.exp (lam * (stepDispZ hd sB (seqWalk hL hd ωe seq x (k₀ + 1) (by omega)) bB i : ℝ))
      let F1 : EdgeCfg d L N hd → ℝ := fun ωe =>
        Real.exp (lam * (seqDisp hL hd ωe seq x (k₀ + 1) (by omega) i : ℝ))
      have hrew_k2 : (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * (r + 1)) hrM i : ℝ))) =
          fun ωe => F1 ωe * gB ωe (ωe (edgeSwOf hL hd sB (seqWalk hL hd ωe seq x (k₀ + 1) (by omega)))) := by
        funext ωe; rw [hdisp_after ωe]
        simp only [F1, gB, seqDisp, Pi.add_apply, Int.cast_add, mul_add, Real.exp_add]; rfl
      rw [hrew_k2]
      have hpeelB := edgeExp_peel_single β (seqSwSet hd seq (k₀ + 1)) F1
        (fun ωe => edgeSwOf hL hd sB (seqWalk hL hd ωe seq x (k₀ + 1) (by omega)))
        gB
        (fun _ _ hag => by dsimp only [F1]; rw [(seqWalk_depends_on_seqSwSet hL hd seq x (k₀ + 1) (by omega) hag).2.2])
        (fun _ _ hag => by rw [(seqWalk_depends_on_seqSwSet hL hd seq x (k₀ + 1) (by omega) hag).1])
        (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
        (fun _ _ b hag => by dsimp only [gB]; rw [(seqWalk_depends_on_seqSwSet hL hd seq x (k₀ + 1) (by omega) hag).1])
      rw [hpeelB]
      -- Now rewrite in terms of `F0 ωe * gA ωe (bA)` and peel `k₀`:
      let gA : EdgeCfg d L N hd → Bool → ℝ := fun ωe bA =>
        let u := seqWalk hL hd ωe seq x k₀ (by omega)
        let u' := if bA then mate (layerM hd sA) u else u
        Real.exp (lam * (stepDispZ hd sA u bA i : ℝ)) *
          ((1 - pEdge β N) * Real.exp (lam * (stepDispZ hd sB u' false i : ℝ)) +
           pEdge β N * Real.exp (lam * (stepDispZ hd sB u' true i : ℝ)))
      have hrew_k1 : (fun ωe => F1 ωe * ((1 - pEdge β N) * gB ωe false + pEdge β N * gB ωe true)) =
          fun ωe => F0 ωe * gA ωe (ωe (edgeSwOf hL hd sA (seqWalk hL hd ωe seq x k₀ (by omega)))) := by
        funext ωe
        simp only [F1, F0, gB, gA, seqDisp, seqWalk, layerPermE_apply, Pi.add_apply, Int.cast_add, mul_add, Real.exp_add]
        ring
      rw [hrew_k1]
      have hpeelA := edgeExp_peel_single β (seqSwSet hd seq k₀) F0
        (fun ωe => edgeSwOf hL hd sA (seqWalk hL hd ωe seq x k₀ (by omega)))
        gA
        (fun _ _ hag => by dsimp only [F0]; rw [(seqWalk_depends_on_seqSwSet hL hd seq x k₀ (by omega) hag).2.2])
        (fun _ _ hag => by rw [(seqWalk_depends_on_seqSwSet hL hd seq x k₀ (by omega) hag).1])
        (fun ωe => edgeSwOf_notMem_seqSwSet hL hd hinj (by omega) _)
        (fun _ _ b hag => by dsimp only [gA]; rw [(seqWalk_depends_on_seqSwSet hL hd seq x k₀ (by omega) hag).1])
      rw [hpeelA]
      -- Bound the inner 2-layer factor uniformly by `Real.exp c`:
      have hinner_le : ∀ ωe : EdgeCfg d L N hd,
          (1 - pEdge β N) * gA ωe false + pEdge β N * gA ωe true ≤ Real.exp c := by
        intro ωe
        set u := seqWalk hL hd ωe seq x k₀ (by omega) with hu_def
        have hstep_val : ∀ (s : Fin (numLayers d N)) (hs_dir : mdir (layerM hd s) = i) (v : Tor d L),
            (stepDispZ hd s v false i : ℝ) = 0 ∧
            (stepDispZ hd s v true i : ℝ) = if isAnchor (layerM hd s) v then 1 else -1 := by
          intro s hs_dir v
          refine ⟨by simp [stepDispZ], ?_⟩
          unfold stepDispZ; simp only [ite_true, hs_dir]
          cases isAnchor (layerM hd s) v <;> simp [Pi.single_eq_same]
        have hA := hstep_val sA hmdirA u
        have hB0 := hstep_val sB hmdirB u
        have hB1 := hstep_val sB hmdirB (mate (layerM hd sA) u)
        dsimp only [gA]
        rw [← hu_def]
        simp only [Bool.false_eq_true, ite_false, ite_true, hA.1, hA.2, hB0.1, hB0.2, hB1.1, hB1.2,
          hanch_same u, hanch_mate u, mul_zero, Real.exp_zero, one_mul, mul_one]
        have hbound := one_round_1D_mgf_le (pEdge_pos hβ hN).le (pEdge_lt_one (β := β) (N := N)).le
          hlam (isAnchor (layerM hd sA) u)
        cases h : isAnchor (layerM hd sA) u
        · simp only [h, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, mul_neg, mul_one] at hbound ⊢
          have hexp2 : Real.exp (-lam) * Real.exp (-lam) = Real.exp (-2 * lam) := by
            rw [← Real.exp_add]; congr 1; ring
          have heq : (1 - pEdge β N) * (1 - pEdge β N + pEdge β N * Real.exp lam) +
              pEdge β N * (Real.exp (-lam) * (1 - pEdge β N + pEdge β N * Real.exp (-lam))) =
              (1 - pEdge β N) ^ 2 + pEdge β N * (1 - pEdge β N) * (Real.exp lam + Real.exp (-lam)) +
              (pEdge β N) ^ 2 * (Real.exp (-lam) * Real.exp (-lam)) := by ring
          rw [heq, hexp2]; exact hbound
        · simp only [h, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, mul_neg, mul_one] at hbound ⊢
          have hexp2 : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
            rw [← Real.exp_add]; congr 1; ring
          have heq : (1 - pEdge β N) * (1 - pEdge β N + pEdge β N * Real.exp (-lam)) +
              pEdge β N * (Real.exp lam * (1 - pEdge β N + pEdge β N * Real.exp lam)) =
              (1 - pEdge β N) ^ 2 + pEdge β N * (1 - pEdge β N) * (Real.exp lam + Real.exp (-lam)) +
              (pEdge β N) ^ 2 * (Real.exp lam * Real.exp lam) := by ring
          rw [heq, hexp2]; exact hbound
      have hF0_eq : edgeExp β F0 =
          edgeExp β (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * r) (by omega) i : ℝ))) := by
        unfold edgeExp; apply Finset.sum_congr rfl; intro ωe _
        dsimp only [F0]; rw [hdisp_before ωe]
      calc edgeExp β (fun ωe => F0 ωe * ((1 - pEdge β N) * gA ωe false + pEdge β N * gA ωe true))
          ≤ edgeExp β (fun ωe => Real.exp c * F0 ωe) :=
            edgeExp_mono hβ hN (fun ωe => by
              rw [mul_comm (Real.exp c)]
              exact mul_le_mul_of_nonneg_left (hinner_le ωe) (Real.exp_pos _).le)
        _ = Real.exp c * edgeExp β F0 := edgeExp_mul_left β (Real.exp c) F0
        _ = Real.exp c * edgeExp β (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * r) (by omega) i : ℝ))) := by
            rw [hF0_eq]
        _ ≤ Real.exp c * Real.exp ((r : ℝ) * c) :=
            mul_le_mul_of_nonneg_left (ihr (by omega)) (Real.exp_pos _).le
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * c) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hfull := hind M le_rfl
  have hexp_eq : Real.exp ((M : ℝ) * c) =
      Real.exp (2 * (M : ℝ) * pEdge β N * lam ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |lam|) := by
    congr 1; dsimp only [c]; ring
  exact hfull.trans_eq hexp_eq

/-- Sub-Gaussian tail bound for a single coordinate of `seqDisp` over `M ≤ N` rounds. -/
theorem edgeProb_roundDisp_ge_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (hMN : M ≤ N) (fwd : Bool) (x : Tor d L) (i : Fin d)
    {R : ℝ} (hR : 0 < R) (hR4 : R ≤ 4 * ((M : ℝ) * (β / (N : ℝ))))
    (hRN : 2 * R * β ≤ (N : ℝ)) :
    let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
    let t := (M : ℝ) * (β / (N : ℝ))
    edgeProb β (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) ≤
      2 * Real.exp 1 * Real.exp (-R ^ 2 / (8 * t)) := by
  intro seq t
  have ht_pos : 0 < t := by linarith
  let lam : ℝ := R / (4 * t)
  have hlam_pos : 0 < lam := div_pos hR (by positivity)
  have hlam_le1 : lam ≤ 1 := (div_le_one (by positivity)).mpr hR4
  have honeside : ∀ sgn : ℝ, |sgn| = 1 →
      edgeProb β (fun ωe => R ≤ sgn * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) ≤
        Real.exp 1 * Real.exp (-R ^ 2 / (8 * t)) := by
    intro sgn hsgn
    have hslam : |sgn * lam| ≤ 1 := by rw [abs_mul, hsgn, one_mul, abs_of_pos hlam_pos]; exact hlam_le1
    have hmarkov : Real.exp (lam * R) *
        edgeProb β (fun ωe => R ≤ sgn * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) ≤
        edgeExp β (fun ωe => Real.exp ((sgn * lam) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ))) := by
      unfold edgeProb edgeExp; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ωe _
      by_cases h : R ≤ sgn * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)
      · simp only [h, ite_true]; rw [mul_comm (Real.exp (lam * R))]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (edgeMass_nonneg hβ hN ωe)
        have hmul := mul_le_mul_of_nonneg_left h hlam_pos.le
        linarith only [hmul]
      · simp only [h, ite_false, mul_zero]; exact mul_nonneg (edgeMass_nonneg hβ hN ωe) (Real.exp_pos _).le
    have hmgf := edgeExp_exp_roundDisp_le hL hd hN hβ s₀ hs₀ M hMN fwd x i hslam
    have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
    have hp_nn : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
    have hslam_sq : (sgn * lam) ^ 2 = lam ^ 2 := by
      rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
    have hslam_abs : |sgn * lam| = lam := by rw [abs_mul, hsgn, one_mul, abs_of_pos hlam_pos]
    have hexp_le : 2 * (M : ℝ) * pEdge β N * (sgn * lam) ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |sgn * lam| ≤
        2 * t * lam ^ 2 + 1 := by
      rw [hslam_sq, hslam_abs]
      have h1 : 2 * (M : ℝ) * pEdge β N * lam ^ 2 ≤ 2 * t * lam ^ 2 := by
        calc 2 * (M : ℝ) * pEdge β N * lam ^ 2
            ≤ 2 * (M : ℝ) * (β / (N : ℝ)) * lam ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le (by positivity)) (sq_nonneg lam)
          _ = 2 * t * lam ^ 2 := by dsimp only [t]; ring
      have h2 : 8 * (M : ℝ) * (pEdge β N) ^ 2 * lam ≤ 1 := by
        have hp2 : (pEdge β N) ^ 2 ≤ (β / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hp_nn hp_le 2
        have h3 : 8 * (M : ℝ) * (pEdge β N) ^ 2 * lam ≤ 8 * t * (β / (N : ℝ)) * lam := by
          calc 8 * (M : ℝ) * (pEdge β N) ^ 2 * lam
              ≤ 8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 * lam :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hlam_pos.le
            _ = 8 * t * (β / (N : ℝ)) * lam := by dsimp only [t]; ring
        have h4 : 8 * t * (β / (N : ℝ)) * lam = 2 * R * β / (N : ℝ) := by
          dsimp only [lam]; field_simp [ht_pos.ne', (Nat.cast_pos.mpr hN).ne']; ring
        have h5 : 2 * R * β / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr hRN
        linarith
      linarith
    have hcomb := (hmarkov.trans hmgf).trans (Real.exp_le_exp.mpr hexp_le)
    have hinv := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-lam * R)).le
    rw [← mul_assoc, ← Real.exp_add, show -lam * R + lam * R = 0 by ring, Real.exp_zero, one_mul,
        ← Real.exp_add] at hinv
    refine hinv.trans_eq ?_
    rw [← Real.exp_add]; congr 1
    dsimp only [lam]; field_simp [ht_pos.ne']; ring
  have hunion : edgeProb β (fun ωe => R ≤ |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) ≤
      edgeProb β (fun ωe => R ≤ (1 : ℝ) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) +
      edgeProb β (fun ωe => R ≤ (-1 : ℝ) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) := by
    refine (edgeProb_mono hβ hN (fun ωe h => ?_)).trans (edgeProb_union_le hβ hN _ _)
    rcases le_abs.mp h with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hp1 := honeside 1 (by norm_num)
  have hm1 := honeside (-1) (by norm_num)
  linarith

/-- Euclidean displacement first-moment bound `E[radius D] ≤ 36 * d * √t` over `M ≤ N` rounds. -/
theorem edgeExp_roundDisp_radius_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s₀ : Fin (numLayers d N)) (hs₀ : s₀.val % (2 * d) = 0)
    (M : ℕ) (hMN : M ≤ N) (fwd : Bool) (x : Tor d L)
    (ht1 : 1 ≤ (M : ℝ) * (β / (N : ℝ)))
    (hN_big : 8 * Real.sqrt ((M : ℝ) * (β / (N : ℝ))) * β ≤ (N : ℝ)) :
    let seq := if fwd then fwdRoundSeq s₀ M else bwdRoundSeq s₀ M
    let t := (M : ℝ) * (β / (N : ℝ))
    edgeExp β (fun ωe => TothGreen.radius (seqDisp hL hd ωe seq x (2 * d * M) le_rfl)) ≤
      36 * (d : ℝ) * Real.sqrt t := by
  intro seq t
  have ht_pos : 0 < t := by linarith
  have hrad_le_l1 : ∀ z : Fin d → ℤ, TothGreen.radius z ≤ ∑ i : Fin d, |(z i : ℝ)| := by
    intro z
    apply le_of_sq_le_sq _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    rw [TothGreen.r_sq]
    have hsq : ∑ i : Fin d, (z i : ℝ) ^ 2 = ∑ i : Fin d, |(z i : ℝ)| ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (sq_abs _).symm)
    rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
  let lam : ℝ := (Real.sqrt (2 * t))⁻¹
  have hsqrt2t_ge1 : 1 ≤ Real.sqrt (2 * t) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hlam_pos : 0 < lam := inv_pos.mpr (by linarith)
  have hlam_le1 : lam ≤ 1 := inv_le_one_of_one_le₀ hsqrt2t_ge1
  have hcoord : ∀ i : Fin d,
      edgeExp β (fun ωe => |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) ≤
        36 * Real.sqrt t := by
    intro i
    have hpt : ∀ ωe : EdgeCfg d L N hd,
        |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)| ≤
          lam⁻¹ * (Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) +
            Real.exp ((-lam) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ))) := by
      intro ωe
      set u := (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)
      have h1 : lam * |u| ≤ Real.exp (lam * u) + Real.exp ((-lam) * u) := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu]
          linarith [Real.add_one_le_exp (lam * u), Real.exp_pos ((-lam) * u)]
        · rw [abs_of_nonpos hu]
          have h2 := Real.add_one_le_exp ((-lam) * u)
          linarith [Real.exp_pos (lam * u)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul] at h2
    have hmgf_pos := edgeExp_exp_roundDisp_le hL hd hN hβ s₀ hs₀ M hMN fwd x i
      (by rw [abs_of_pos hlam_pos]; exact hlam_le1)
    have hmgf_neg := edgeExp_exp_roundDisp_le hL hd hN hβ s₀ hs₀ M hMN fwd x i
      (by rw [abs_neg, abs_of_pos hlam_pos]; exact hlam_le1)
    have hexp_bound : 2 * (M : ℝ) * pEdge β N * lam ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |lam| ≤ 2 := by
      have hp_le : pEdge β N ≤ β / (N : ℝ) := pEdge_le_div
      have hp_nn : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
      have h1 : 2 * (M : ℝ) * pEdge β N * lam ^ 2 ≤ 1 := by
        have hsq : lam ^ 2 = (2 * t)⁻¹ := by
          dsimp only [lam]; rw [inv_pow, Real.sq_sqrt (by positivity)]
        have h2M_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
        calc 2 * (M : ℝ) * pEdge β N * lam ^ 2
            ≤ 2 * (M : ℝ) * (β / (N : ℝ)) * lam ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le h2M_nn) (sq_nonneg lam)
          _ = 2 * t * lam ^ 2 := by dsimp only [t]; ring
          _ = 2 * t * (2 * t)⁻¹ := by rw [hsq]
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have h2 : 8 * (M : ℝ) * (pEdge β N) ^ 2 * |lam| ≤ 1 := by
        rw [abs_of_pos hlam_pos]
        have hp2 : (pEdge β N) ^ 2 ≤ (β / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hp_nn hp_le 2
        have hle : 8 * (M : ℝ) * (pEdge β N) ^ 2 * lam ≤ 8 * t * (β / (N : ℝ)) * lam := by
          calc 8 * (M : ℝ) * (pEdge β N) ^ 2 * lam
              ≤ 8 * (M : ℝ) * (β / (N : ℝ)) ^ 2 * lam :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hlam_pos.le
            _ = 8 * t * (β / (N : ℝ)) * lam := by dsimp only [t]; ring
        have hlam_eq : t * lam = Real.sqrt t / Real.sqrt 2 := by
          have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
          have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          dsimp only [lam]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
          field_simp [hs_pos.ne', h2_pos.ne']
          exact (Real.sq_sqrt ht_pos.le).symm
        have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hle2 : 8 * t * (β / (N : ℝ)) * lam ≤ 8 * Real.sqrt t * β / (N : ℝ) := by
          have : 8 * t * (β / (N : ℝ)) * lam = 8 * (t * lam) * β / (N : ℝ) := by ring
          rw [this, hlam_eq]
          have hdiv : Real.sqrt t / Real.sqrt 2 ≤ Real.sqrt t :=
            div_le_self (Real.sqrt_nonneg _) hsqrt2
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          exact div_le_div_of_nonneg_right (by nlinarith [hβ]) hNpos.le
        have hle3 : 8 * Real.sqrt t * β / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr hN_big
        linarith
      linarith
    have hneg_eq : 2 * (M : ℝ) * pEdge β N * (-lam) ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |-lam| =
        2 * (M : ℝ) * pEdge β N * lam ^ 2 + 8 * (M : ℝ) * (pEdge β N) ^ 2 * |lam| := by
      rw [neg_sq, abs_neg]
    rw [hneg_eq] at hmgf_neg
    have he2 : Real.exp 2 ≤ 9 := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    calc edgeExp β (fun ωe => |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|)
        ≤ edgeExp β (fun ωe => lam⁻¹ * (Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)) +
            Real.exp ((-lam) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)))) :=
          edgeExp_mono hβ hN hpt
      _ = lam⁻¹ * (edgeExp β (fun ωe => Real.exp (lam * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ))) +
            edgeExp β (fun ωe => Real.exp ((-lam) * (seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)))) := by
          rw [edgeExp_mul_left, edgeExp_add]
      _ ≤ lam⁻¹ * (Real.exp 2 + Real.exp 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (hmgf_pos.trans (Real.exp_le_exp.mpr hexp_bound))
            (hmgf_neg.trans (Real.exp_le_exp.mpr hexp_bound))) (inv_nonneg.mpr hlam_pos.le)
      _ ≤ Real.sqrt (2 * t) * 18 := by
          dsimp only [lam]; rw [inv_inv]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * 18) * Real.sqrt t := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ 36 * Real.sqrt t := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  calc edgeExp β (fun ωe => TothGreen.radius (seqDisp hL hd ωe seq x (2 * d * M) le_rfl))
      ≤ edgeExp β (fun ωe => ∑ i : Fin d, |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) :=
        edgeExp_mono hβ hN (fun ωe => hrad_le_l1 _)
    _ = ∑ i : Fin d, edgeExp β (fun ωe => |(seqDisp hL hd ωe seq x (2 * d * M) le_rfl i : ℝ)|) :=
        edgeExp_sum_finset β Finset.univ _
    _ ≤ ∑ _i : Fin d, (36 * Real.sqrt t) := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = 36 * (d : ℝ) * Real.sqrt t := by simp; ring

end
end TothJBE
