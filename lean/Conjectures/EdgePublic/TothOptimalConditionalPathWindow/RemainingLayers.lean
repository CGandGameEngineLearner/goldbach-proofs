import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingNetworkBase

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


namespace GoodTraj

variable {d L N j : ℕ} [NeZero L] {hL : Even L} {hd : 0 < d} {hN : 0 < N}
variable {x y : Tor d L} {M' K_jump : ℕ}

/-! ## Section 5: Exposed Kernel `remLayerMat`, Chernoff Confined Exit & Dissipation Identity -/

set_option maxHeartbeats 700000 in
/-- Remaining-network exposed single-layer transition matrix at layer `s` given pin set `P` and `ω`.
On edges disjoint from `occAt γ s ∪ remBlockedAtLayer`, this is a fresh `pEdge` jump;
on `occAt γ s` and `remBlockedAtLayer`, it follows `layerPerm ω s` deterministically. -/
def remLayerMat (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  let B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
  fun v u =>
    if u ∈ B ∨ mate (layerM hd s) u ∈ B then
      if v = layerPerm hL hd ω s u then 1 else 0
    else
      if v = u then 1 - pEdge β N
      else if v = mate (layerM hd s) u then pEdge β N
      else 0

set_option maxHeartbeats 700000 in
lemma remLayerMat_symm (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    (γ.remLayerMat β P ω s)ᵀ = γ.remLayerMat β P ω s := by
  ext v u
  change γ.remLayerMat β P ω s u v = γ.remLayerMat β P ω s v u
  unfold remLayerMat
  set B := γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
  have hlp_inv : ∀ w, layerPerm hL hd ω s (layerPerm hL hd ω s w) = w := fun w => by
    unfold layerPerm
    by_cases h : ω (Sum.inl (edgeSwOf hL hd s w)) = true
    · simp [h, edgeSwOf_mate, mate_invol hL]
    · simp [h]
  have hlp_pair : ∀ w, layerPerm hL hd ω s w = w ∨ layerPerm hL hd ω s w = mate (layerM hd s) w := fun w => by
    simp only [layerPerm, Equiv.coe_fn_mk]; split_ifs <;> simp
  by_cases huB : u ∈ B ∨ mate (layerM hd s) u ∈ B
  · by_cases hvB : v ∈ B ∨ mate (layerM hd s) v ∈ B
    · simp only [huB, hvB, ite_true]
      exact ite_eq_ite_of_iff
        ⟨fun h => by rw [h, hlp_inv], fun h => by rw [h, hlp_inv]⟩
        (fun _ => rfl) (fun _ => rfl)
    · simp only [huB, hvB, ite_true, ite_false]
      have hne1 : u ≠ v := fun h => hvB (h ▸ huB)
      have hne2 : u ≠ mate (layerM hd s) v := fun h => hvB (by
        have h1 : mate (layerM hd s) u = v := by rw [h, mate_invol hL]
        rcases huB with ha | hb
        · exact Or.inr (h ▸ ha)
        · exact Or.inl (h1 ▸ hb))
      have hne3 : v ≠ layerPerm hL hd ω s u := by
        rcases hlp_pair u with h | h
        · rw [h]; exact hne1.symm
        · rw [h]; intro heq; exact hne2 (by rw [heq, mate_invol hL])
      simp [hne1, hne2, hne3]
  · by_cases hvB : v ∈ B ∨ mate (layerM hd s) v ∈ B
    · simp only [huB, hvB, ite_true, ite_false]
      have hne1 : v ≠ u := fun h => huB (h ▸ hvB)
      have hne2 : v ≠ mate (layerM hd s) u := fun h => huB (by
        have h1 : mate (layerM hd s) v = u := by rw [h, mate_invol hL]
        rcases hvB with ha | hb
        · exact Or.inr (h ▸ ha)
        · exact Or.inl (h1 ▸ hb))
      have hne3 : u ≠ layerPerm hL hd ω s v := by
        rcases hlp_pair v with h | h
        · rw [h]; exact hne1.symm
        · rw [h]; intro heq; exact hne2 (by rw [heq, mate_invol hL])
      simp [hne1, hne2, hne3]
    · simp only [huB, hvB, ite_false]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp only [huv, hvu, ite_false]
        exact ite_eq_ite_of_iff
          ⟨fun h => by rw [h, mate_invol hL], fun h => by rw [h, mate_invol hL]⟩
          (fun _ => rfl) (fun _ => rfl)

set_option maxHeartbeats 700000 in
lemma remLayerMat_doubly_stoch (γ : GoodTraj d L N j hL hd hN x y M' K_jump)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    (∀ v u, 0 ≤ γ.remLayerMat β P ω s v u) ∧
    (∀ v, ∑ u : Tor d L, γ.remLayerMat β P ω s v u = 1) ∧
    (∀ u, ∑ v : Tor d L, γ.remLayerMat β P ω s v u = 1) := by
  have hcol : ∀ u, ∑ v : Tor d L, γ.remLayerMat β P ω s v u = 1 := by
    intro u; unfold remLayerMat
    by_cases hb : u ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω ∨
        mate (layerM hd s) u ∈ γ.occAt s ∪ remBlockedAtLayer hL hd hN (Equiv.swap x y) P s ω
    · simp only [hb, ite_true]; simp
    · simp only [hb, ite_false]
      have hne : mate (layerM hd s) u ≠ u := mate_ne hL (layerM hd s) u
      calc ∑ v : Tor d L, (if v = u then 1 - pEdge β N else if v = mate (layerM hd s) u then pEdge β N else 0)
          = (1 - pEdge β N) + ∑ v ∈ Finset.univ.erase u,
              (if v = u then 1 - pEdge β N else if v = mate (layerM hd s) u then pEdge β N else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; simp
        _ = (1 - pEdge β N) + pEdge β N := by
            congr 1
            rw [Finset.sum_eq_single (mate (layerM hd s) u)]
            · simp [hne]
            · intro v hv hvne; simp [(Finset.mem_erase.mp hv).1, hvne]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h
        _ = 1 := by ring
  refine ⟨fun v u => by
    unfold remLayerMat; split_ifs
    · norm_num
    · norm_num
    · linarith [pEdge_lt_one (β := β) (N := N)]
    · exact (pEdge_pos hβ hN).le
    · norm_num,
    fun v => by
      have hsym := γ.remLayerMat_symm β P ω s
      have heq : ∀ u, γ.remLayerMat β P ω s v u = γ.remLayerMat β P ω s u v := fun u => by
        have := congrFun (congrFun hsym u) v; simpa using this
      simp_rw [heq]; exact hcol v, hcol⟩

set_option maxHeartbeats 700000 in
/-- Remaining-network `k`-layer segment matrix along schedule `lay`. -/
def remSegMatSeq (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (lay : ℕ → Fin (numLayers d N)) :
    ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => γ.remLayerMat β P ω (lay k) * γ.remSegMatSeq β P ω lay k

set_option maxHeartbeats 700000 in
/-- Layer `s` has a `γ`-strand jump. -/
def isJumpLayer (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (s : Fin (numLayers d N)) : Prop :=
  ∃ a : Fin j, γ.pos a s.succ ≠ γ.pos a s.castSucc

set_option maxHeartbeats 700000 in
lemma card_isJumpLayer_le (γ : GoodTraj d L N j hL hd hN x y M' K_jump) :
    (Finset.univ.filter (fun s : Fin (numLayers d N) => γ.isJumpLayer s)).card ≤ K_jump := by
  let Jp := Finset.univ.filter (fun p : Fin j × Fin (numLayers d N) => γ.pos p.1 p.2.succ ≠ γ.pos p.1 p.2.castSucc)
  have hsub : Finset.univ.filter (fun s : Fin (numLayers d N) => γ.isJumpLayer s) ⊆ Jp.image Prod.snd := by
    intro s hs; rcases (Finset.mem_filter.mp hs).2 with ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨(a, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans γ.hjumps

set_option maxHeartbeats 700000 in
/-- Box-killed single-layer matrix for the remaining network. -/
def remLayerBox (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) : Matrix (Tor d L) (Tor d L) ℝ :=
  fun v u => if v ∈ boxT x₀ A ∧ u ∈ boxT x₀ A then γ.remLayerMat β P ω s v u else 0

set_option maxHeartbeats 700000 in
/-- Box-killed `k`-layer segment matrix along schedule `lay` for the remaining network. -/
def remSegBoxSeq (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => γ.remLayerBox β P ω x₀ A (lay k) * γ.remSegBoxSeq β P ω x₀ A lay k

set_option maxHeartbeats 700000 in
/-- Exit mass of `remSegBoxSeq` from `boxT x₀ A` in `K` steps starting at `u`. -/
def remExitMassSeq (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β : ℝ)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (lay : ℕ → Fin (numLayers d N)) (K : ℕ) (u : Tor d L) : ℝ :=
  1 - ∑ v ∈ boxT x₀ A, γ.remSegBoxSeq β P ω x₀ A lay K v u

set_option maxHeartbeats 700000 in
lemma remExp_free (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ) : ∀ g : SwCfg d L N hd → ℝ,
        γ.remExp β q g = ∑ u : γ.freeSw → Bool,
          (∏ i : γ.freeSw, if u i then swProb β q i.1 else 1 - swProb β q i.1) * g (γ.extendFree u) := by
      intro g; unfold remExp
      rw [← Finset.sum_filter_of_ne (p := fun ω => γ.isRemCfg ω) (fun ω _ hne => by
        by_contra hn; exact hne (by simp [remMass, hn]))]
      refine Finset.sum_bij (fun ω _ => fun i : γ.freeSw => ω i.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h1 ω₂ h2 heq
        rw [← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h1).2,
            ← γ.extendFree_eq_of_isRemCfg (Finset.mem_filter.mp h2).2, heq]
      · intro u _
        refine ⟨γ.extendFree u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.isRemCfg_extendFree u⟩, by
          funext i; simp [extendFree, i.2]⟩
      · intro ω hω
        have hrem := (Finset.mem_filter.mp hω).2
        rw [γ.extendFree_eq_of_isRemCfg hrem]; simp only [remMass, hrem, ite_true]
        rw [← Finset.prod_coe_sort γ.freeSw]

set_option maxHeartbeats 700000 in
lemma remProb_free_eq (γ : GoodTraj d L N j hL hd hN x y M' K_jump) (β q : ℝ)
    (e : SwIdx d L N hd) (he : e ∈ γ.freeSw) :
    γ.remProb β q (fun ω => ω e = true) = swProb β q e := by
  have h : γ.remProb β q (fun ω => ω e = true) =
      γ.remExp β q (fun ω => if ω e then 1 else 0) := by
    unfold remExp remProb; apply Finset.sum_congr rfl; intro ω _
    by_cases hh : ω e = true <;> simp [hh]
  rw [h, γ.remExp_free]
  let a : γ.freeSw := ⟨e,he⟩
  let r := fun (i : γ.freeSw) (b : Bool) => (if b then swProb β q i.1 else 1 - swProb β q i.1) *
    (if i = a then (if b then 1 else 0) else 1)
  have hprod : (∏ i : γ.freeSw, ∑ b : Bool, r i b) = swProb β q e := by
    rw [Finset.prod_eq_single a]
    · simp [r, a, Fintype.sum_bool]
    · intro i _ hi; simp [r, hi, Fintype.sum_bool]
    · simp
  refine Eq.trans ?_ hprod
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro u _
  dsimp only [r]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [extendFree,he,a]

set_option maxHeartbeats 700000 in
lemma remBlockedSet_inv (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (σ : Equiv.Perm (Tor d L)) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (v : VNet d L N) :
    remNetPerm hL hd hN σ ω v ∈ remBlockedSet hL hd hN σ P ω ↔ v ∈ remBlockedSet hL hd hN σ P ω := by
  set f := remNetPerm hL hd hN σ ω
  simp only [remBlockedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k; cases k with
    | zero =>
      obtain ⟨hpos, _, hcy, _⟩ := cycleLen_spec f v
      have hsub : ((f : VNet d L N → VNet d L N)^[cycleLen f v - 1]) (f v) = v := by
        rw [← Function.iterate_succ_apply, show (cycleLen f v - 1).succ = cycleLen f v by omega, hcy]
      have hh := h (cycleLen f v - 1)
      change ((f : _ → _)^[cycleLen f v - 1]) (f v) ∉ P at hh
      rw [hsub] at hh; exact hh
    | succ k => simpa [Function.iterate_succ_apply] using h k
  · intro h k; simpa [Function.iterate_succ_apply] using h (k + 1)

/-! ## Section 6: Abstract Substochastic Killed-Return Dissipation Identity `(6)` -/

set_option maxHeartbeats 700000 in
/-- Abstract algebraic identity `(6)` for ANY substochastic matrix `U` (`0 ≤ U`, row/col sums `≤ 1 - q`,
`0 < q < 1`) and nonempty test set `T₀`:
produces the unique harmonic potential `f : Tor d L → ℝ` (`0 ≤ f ≤ 1`, `f = 1` on `T₀`, `f = Uᵀ f` off `T₀`),
coercivity `q * ‖v‖_2^2 ≤ D(v)`, and exact identity
`⟨U η, f⟩ + D(f - η) = ⟨U η, η⟩ + ⟨U η, f - η⟩ + ⟨Uᵀ η, f - η⟩`. -/
theorem substoch_killed_return_dissipation {d L : ℕ} [NeZero L]
    (U : Matrix (Tor d L) (Tor d L) ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hU_nn : ∀ a b, 0 ≤ U a b)
    (hU_row : ∀ a, ∑ b : Tor d L, U a b ≤ 1 - q)
    (hU_col : ∀ b, ∑ a : Tor d L, U a b ≤ 1 - q)
    (T₀ : Finset (Tor d L)) :
    let D : (Tor d L → ℝ) → ℝ := fun v => ipT v (v - (1 / 2 : ℝ) • (U *ᵥ v + Uᵀ *ᵥ v))
    (∀ v : Tor d L → ℝ, q * normSqT v ≤ D v) ∧
    ∃ f : Tor d L → ℝ,
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      (∀ z ∈ T₀, f z = 1) ∧
      (∀ z ∉ T₀, f z = (Uᵀ *ᵥ f) z) ∧
      ipT (U *ᵥ etaT T₀) f + D (f - etaT T₀) =
        ipT (U *ᵥ etaT T₀) (etaT T₀) +
        ipT (U *ᵥ etaT T₀) (f - etaT T₀) +
        ipT (Uᵀ *ᵥ etaT T₀) (f - etaT T₀) := by
  intro D
  have hcoerc : ∀ v : Tor d L → ℝ, q * normSqT v ≤ D v := by
    intro v
    have hsym : ipT v (U *ᵥ v) = ipT v (Uᵀ *ᵥ v) := by rw [ipT_comm, ipT_mulVec]
    have hD_eq : D v = normSqT v - ipT v (U *ᵥ v) := by
      unfold D normSqT ipT
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, sq]
      have h1 : ∑ z : Tor d L, v z * (1 / 2 * (U *ᵥ v) z) = (1 / 2 : ℝ) * ipT v (U *ᵥ v) := by
        unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      have h2 : ∑ z : Tor d L, v z * (1 / 2 * (Uᵀ *ᵥ v) z) = (1 / 2 : ℝ) * ipT v (Uᵀ *ᵥ v) := by
        unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      unfold ipT at hsym h1 h2; linarith only [hsym, h1, h2]
    rw [hD_eq]
    have hcs : ipT v (U *ᵥ v) ≤ (1 - q) * normSqT v := by
      have h1 : ipT v (U *ᵥ v) = ∑ a : Tor d L, ∑ b : Tor d L, U a b * (v a * v b) := by
        unfold ipT; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
      rw [h1]
      have h2 : ∀ a b : Tor d L, U a b * (v a * v b) ≤ U a b * ((v a ^ 2 + v b ^ 2) / 2) := fun a b =>
        mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (v a - v b)]) (hU_nn a b)
      calc ∑ a : Tor d L, ∑ b : Tor d L, U a b * (v a * v b)
          ≤ ∑ a : Tor d L, ∑ b : Tor d L, U a b * ((v a ^ 2 + v b ^ 2) / 2) :=
            Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => h2 a b))
        _ = (1 / 2 : ℝ) * (∑ a : Tor d L, v a ^ 2 * ∑ b : Tor d L, U a b) +
            (1 / 2 : ℝ) * (∑ b : Tor d L, v b ^ 2 * ∑ a : Tor d L, U a b) := by
            have ha : (∑ a : Tor d L, ∑ b : Tor d L, U a b * (v a ^ 2 / 2)) =
                (1 / 2 : ℝ) * (∑ a : Tor d L, v a ^ 2 * ∑ b : Tor d L, U a b) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
            have hb : (∑ a : Tor d L, ∑ b : Tor d L, U a b * (v b ^ 2 / 2)) =
                (1 / 2 : ℝ) * (∑ b : Tor d L, v b ^ 2 * ∑ a : Tor d L, U a b) := by
              rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
            have hsp : ∀ a b, U a b * ((v a ^ 2 + v b ^ 2) / 2) = U a b * (v a ^ 2 / 2) + U a b * (v b ^ 2 / 2) :=
              fun a b => by ring
            simp_rw [hsp, Finset.sum_add_distrib]; linarith only [ha, hb]
        _ ≤ (1 / 2 : ℝ) * (∑ a : Tor d L, v a ^ 2 * (1 - q)) +
            (1 / 2 : ℝ) * (∑ b : Tor d L, v b ^ 2 * (1 - q)) :=
            sum_mono_pair
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hU_row a) (sq_nonneg _))) (by norm_num))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hU_col b) (sq_nonneg _))) (by norm_num))
        _ = (1 - q) * normSqT v := by
            unfold normSqT; rw [← Finset.sum_mul]; ring
    linarith only [hcs]
  refine ⟨hcoerc, ?_⟩
  -- Construct `f` explicitly by Neumann series `f = ∑' k, (A^k) *ᵥ etaT T₀` where `A z u = if z ∈ T₀ then 0 else U u z`:
  let A : Matrix (Tor d L) (Tor d L) ℝ := fun z u => if z ∈ T₀ then 0 else U u z
  have hA_nn : ∀ z u, 0 ≤ A z u := fun z u => by dsimp only [A]; split_ifs <;> first | exact le_rfl | exact hU_nn u z
  have hA_row : ∀ z, ∑ u : Tor d L, A z u ≤ 1 - q := fun z => by
    dsimp only [A]; split_ifs
    · simp; linarith
    · exact hU_col z
  have hApow_le : ∀ k : ℕ, ∀ z : Tor d L,
      0 ≤ ((A ^ k) *ᵥ etaT T₀) z ∧ ((A ^ k) *ᵥ etaT T₀) z ≤ (1 - q) ^ k := by
    intro k; induction k with
    | zero => intro z; simp [etaT]; split_ifs <;> norm_num
    | succ k ih =>
      intro z; rw [pow_succ', ← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct]
      refine ⟨Finset.sum_nonneg (fun u _ => mul_nonneg (hA_nn z u) (ih u).1), ?_⟩
      calc ∑ u : Tor d L, A z u * ((A ^ k) *ᵥ etaT T₀) u
          ≤ ∑ u : Tor d L, A z u * (1 - q) ^ k :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ih u).2 (hA_nn z u))
        _ = (∑ u : Tor d L, A z u) * (1 - q) ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - q) * (1 - q) ^ k := mul_le_mul_of_nonneg_right (hA_row z) (pow_nonneg (by linarith) k)
        _ = (1 - q) ^ (k + 1) := (pow_succ' (1 - q) k).symm
  have hsum_f : ∀ z : Tor d L, Summable (fun k : ℕ => ((A ^ k) *ᵥ etaT T₀) z) := fun z =>
    (summable_geometric_of_lt_one (by linarith) (by linarith : 1 - q < 1)).of_nonneg_of_le
      (fun k => (hApow_le k z).1) (fun k => (hApow_le k z).2)
  let f : Tor d L → ℝ := fun z => ∑' k : ℕ, ((A ^ k) *ᵥ etaT T₀) z
  have hf_eq : ∀ z : Tor d L, f z = etaT T₀ z + (A *ᵥ f) z := by
    intro z
    unfold f; rw [(hsum_f z).tsum_eq_zero_add]
    simp only [pow_zero, Matrix.one_mulVec]
    congr 1
    have hterm : ∀ k : ℕ, ((A ^ (k + 1)) *ᵥ etaT T₀) z = ∑ u : Tor d L, A z u * ((A ^ k) *ᵥ etaT T₀) u := by
      intro k; rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun u _ => (hsum_f u).mul_left (A z u))]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl; intro u _; exact tsum_mul_left
  have hf_on_T : ∀ z ∈ T₀, f z = 1 := by
    intro z hz; rw [hf_eq z]; simp [etaT, hz, Matrix.mulVec, dotProduct, A]
  have hf_off_T : ∀ z ∉ T₀, f z = (Uᵀ *ᵥ f) z := by
    intro z hz; rw [hf_eq z]; simp [etaT, hz, Matrix.mulVec, dotProduct, A]
  have hf_nn : ∀ z, 0 ≤ f z := fun z => tsum_nonneg (fun k => (hApow_le k z).1)
  have hf_le1 : ∀ z, f z ≤ 1 := by
    -- By induction on finite sums `S_n z := ∑ k < n, (A^k *ᵥ etaT T₀) z ≤ 1`:
    have hpart : ∀ n z, ∑ k ∈ Finset.range n, ((A ^ k) *ᵥ etaT T₀) z ≤ 1 := by
      intro n; induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        have hstep : ∑ k ∈ Finset.range (n + 1), ((A ^ k) *ᵥ etaT T₀) z =
            etaT T₀ z + ∑ u : Tor d L, A z u * ∑ k ∈ Finset.range n, ((A ^ k) *ᵥ etaT T₀) u := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, Matrix.one_mulVec, add_comm]
          congr 1
          have hterm : ∀ k, ((A ^ (k + 1)) *ᵥ etaT T₀) z = ∑ u : Tor d L, A z u * ((A ^ k) *ᵥ etaT T₀) u := by
            intro k; rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
          simp_rw [hterm]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
        rw [hstep]
        by_cases hz : z ∈ T₀
        · simp [etaT, hz, A]
        · simp only [etaT, hz, ite_false, zero_add]
          calc ∑ u : Tor d L, A z u * ∑ k ∈ Finset.range n, ((A ^ k) *ᵥ etaT T₀) u
              ≤ ∑ u : Tor d L, A z u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ih u) (hA_nn z u))
            _ = ∑ u : Tor d L, A z u := by simp
            _ ≤ 1 - q := hA_row z
            _ ≤ 1 := by linarith
    intro z
    exact le_of_tendsto (hsum_f z).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall (fun n => hpart n z))
  -- Exact algebraic identity `(6)`:
  refine ⟨f, fun z => ⟨hf_nn z, hf_le1 z⟩, hf_on_T, hf_off_T, ?_⟩
  set g : Tor d L → ℝ := f - etaT T₀
  have hDg : D g = ipT g (g - Uᵀ *ᵥ g) := by
    have hsym : ipT g (U *ᵥ g) = ipT g (Uᵀ *ᵥ g) := by rw [ipT_comm, ipT_mulVec]
    unfold D ipT
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ z : Tor d L, g z * (1 / 2 * (U *ᵥ g) z) = (1 / 2 : ℝ) * ipT g (U *ᵥ g) := by
      unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    have h2 : ∑ z : Tor d L, g z * (1 / 2 * (Uᵀ *ᵥ g) z) = (1 / 2 : ℝ) * ipT g (Uᵀ *ᵥ g) := by
      unfold ipT; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    unfold ipT at hsym h1 h2; linarith only [hsym, h1, h2]
  have h_orth : ipT g (f - Uᵀ *ᵥ f) = 0 := by
    unfold ipT; apply Finset.sum_eq_zero; intro z _
    by_cases hz : z ∈ T₀
    · simp [g, hf_on_T z hz, etaT, hz]
    · simp [hf_off_T z hz]
  have h1 : ipT g (g - Uᵀ *ᵥ g) = ipT g (Uᵀ *ᵥ etaT T₀) - ipT g (etaT T₀) := by
    have hvec : g - Uᵀ *ᵥ g = (f - Uᵀ *ᵥ f) - (etaT T₀ - Uᵀ *ᵥ etaT T₀) := by
      ext z; dsimp only [g]; rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply]; ring
    have hsub : ∀ a b : Tor d L → ℝ, ipT g (a - b) = ipT g a - ipT g b := fun a b => by
      unfold ipT; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hvec, hsub, h_orth, hsub]; ring
  have hg_eta : ipT g (etaT T₀) = 0 := by
    unfold ipT; apply Finset.sum_eq_zero; intro z _
    by_cases hz : z ∈ T₀
    · simp [g, hf_on_T z hz, etaT, hz]
    · simp [etaT, hz]
  have hf_split : ipT (U *ᵥ etaT T₀) f = ipT (U *ᵥ etaT T₀) (etaT T₀) + ipT (U *ᵥ etaT T₀) g := by
    unfold ipT; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
    dsimp only [g]; simp only [Pi.sub_apply]; ring
  rw [hDg, h1, hg_eta, hf_split, ipT_comm g (Uᵀ *ᵥ etaT T₀)]
  ring

end GoodTraj

end
end TothOCW
