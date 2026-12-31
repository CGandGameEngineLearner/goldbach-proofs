import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur

/-!
# Off-Diagonal Schur Complement Hit Identity and `m`-Step Expansion

Generalizes the Section 2 Schur-complement next-pin identity from total return rate
`returnRate s₀ T₀` to the individual off-diagonal hit probability `nextPinV (s₀, x) = (s₀, y)`
for arbitrary `x, y ∈ T₀`:
1. Defines the killed hitting-probability vector `hitVec y ω = ∑' k, A^k *ᵥ etaT {y}` with
   `0 ≤ hitVec y ω ≤ (mkKilledData ω).f ≤ 1`.
2. Proves the exact identity
   `cfgProb (nextPinV (s₀, x) = (s₀, y)) = cfgExp (fun ω => ipT (Uext ω *ᵥ etaT {x}) (hitVec y ω))`.
3. Proves the exact `m`-step decomposition `nextPin_nstep_decomp` bounding
   `|cfgProb (nextPinV (s₀, x) = (s₀, y)) - ∑_{j=1}^m cfgExp ((Kext^j) y x)|` by the
   two-sided delayed tail `cfgExp (ipT (Uext^m *ᵥ etaT T₀) f)`, survival error `m^2 * q`,
   and first-return overcount `∑_{j=1}^m ∑_{i=1}^{j-1} ∑_{z ∈ T₀} cfgExp ((K^i) z x * (K^(j-i)) y z)`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 1: Point-Target Killed Hitting Vector `hitVec` -/

private lemma killedA_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) (i j : Tor d L) :
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    let U := Uext hL hd hN β q s₀ T₀ ω
    0 ≤ kd.A i j ∧ kd.A i j ≤ Uᵀ i j := by
  intro kd U
  have hU_nn : 0 ≤ U j i := by
    unfold U Uext; simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith only [hq1]) ((Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω).1 j i)
  rw [kd.hA_def]; dsimp only
  split_ifs
  · exact ⟨le_rfl, hU_nn⟩
  · exact ⟨hU_nn, le_rfl⟩

private lemma killedA_pow_mono {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) (k : ℕ) {v w : Tor d L → ℝ}
    (hv : ∀ z, 0 ≤ v z) (hvw : ∀ z, v z ≤ w z) (z : Tor d L) :
    let A := (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).A
    0 ≤ ((A ^ k) *ᵥ v) z ∧ ((A ^ k) *ᵥ v) z ≤ ((A ^ k) *ᵥ w) z := by
  intro A
  induction k generalizing z with
  | zero => simp [hv z, hvw z]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine ⟨Finset.sum_nonneg (fun u _ => mul_nonneg (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).1 (ih u).1),
      Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (ih u).2
        (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).1)⟩

/-- Point-target killed hitting-probability vector `f_y = ∑' k, A^k *ᵥ etaT {y}`. -/
def hitVec {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (y : Tor d L) (ω : SwCfg d L N hd) : Tor d L → ℝ :=
  fun z => ∑' k : ℕ, (((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).A ^ k) *ᵥ etaT ({y} : Finset (Tor d L))) z

lemma hitVec_summable {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {y : Tor d L} (hy : y ∈ T₀) (ω : SwCfg d L N hd) (z : Tor d L) :
    Summable (fun k : ℕ => (((mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).A ^ k) *ᵥ etaT ({y} : Finset (Tor d L))) z) := by
  let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
  have hsum_f : Summable (fun k : ℕ => ((kd.A ^ k) *ᵥ etaT T₀) z) := (Pi.hasSum.mp kd.hf_sum z).summable
  have heta_nn : ∀ u, 0 ≤ etaT ({y} : Finset (Tor d L)) u := fun u => by unfold etaT; split_ifs <;> norm_num
  have heta_le : ∀ u, etaT ({y} : Finset (Tor d L)) u ≤ etaT T₀ u := fun u => by
    unfold etaT; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ((Finset.mem_singleton.mp h1) ▸ hy)
    · norm_num
    · exact le_rfl
  exact Summable.of_nonneg_of_le
    (fun k => (killedA_pow_mono hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω k heta_nn heta_le z).1)
    (fun k => (killedA_pow_mono hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω k heta_nn heta_le z).2)
    hsum_f

lemma hitVec_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {y : Tor d L} (hy : y ∈ T₀) (ω : SwCfg d L N hd) (z : Tor d L) :
    0 ≤ hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω z ∧
    hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω z ≤
      (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f z := by
  let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
  have hsum_f := Pi.hasSum.mp kd.hf_sum z
  have heta_nn : ∀ u, 0 ≤ etaT ({y} : Finset (Tor d L)) u := fun u => by unfold etaT; split_ifs <;> norm_num
  have heta_le : ∀ u, etaT ({y} : Finset (Tor d L)) u ≤ etaT T₀ u := fun u => by
    unfold etaT; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ((Finset.mem_singleton.mp h1) ▸ hy)
    · norm_num
    · exact le_rfl
  constructor
  · exact tsum_nonneg (fun k => (killedA_pow_mono hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω k heta_nn heta_le z).1)
  · rw [← hsum_f.tsum_eq]
    exact (hitVec_summable hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω z).tsum_le_tsum
      (fun k => (killedA_pow_mono hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω k heta_nn heta_le z).2)
      hsum_f.summable

lemma hitVec_eq_eta_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {y : Tor d L} (hy : y ∈ T₀) (ω : SwCfg d L N hd) :
    hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω =
      etaT ({y} : Finset (Tor d L)) +
      (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).A *ᵥ
        hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω := by
  let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
  funext z
  simp only [Pi.add_apply, hitVec]
  rw [(hitVec_summable hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω z).tsum_eq_zero_add]
  simp only [pow_zero, Matrix.one_mulVec]
  congr 1
  have hterm : ∀ k : ℕ, ((kd.A ^ (k + 1)) *ᵥ etaT ({y} : Finset (Tor d L))) z =
      ∑ u : Tor d L, kd.A z u * ((kd.A ^ k) *ᵥ etaT ({y} : Finset (Tor d L))) u := by
    intro k; rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
  rw [tsum_congr hterm]
  rw [Summable.tsum_finsetSum (fun u _ => (hitVec_summable hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω u).mul_left (kd.A z u))]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl; intro u _
  rw [tsum_mul_left]; rfl

lemma hitVec_on_T {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {y : Tor d L} (hy : y ∈ T₀) (ω : SwCfg d L N hd) {z : Tor d L} (hz : z ∈ T₀) :
    hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω z = if z = y then 1 else 0 := by
  have heq := congrFun (hitVec_eq_eta_add hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω) z
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at heq
  rw [heq]
  have hzero : ∑ u : Tor d L, (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).A z u *
      hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω u = 0 := by
    apply Finset.sum_eq_zero; intro u _
    rw [(mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).hA_def]; simp [hz]
  rw [hzero, add_zero]; unfold etaT; simp [Finset.mem_singleton]

lemma hitVec_off_T {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {y : Tor d L} (hy : y ∈ T₀) (ω : SwCfg d L N hd) {z : Tor d L} (hz : z ∉ T₀) :
    hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω z =
      ((Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω) z := by
  have heq := congrFun (hitVec_eq_eta_add hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω) z
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at heq
  rw [heq]
  have hne : z ≠ y := fun h => hz (h ▸ hy)
  have heta0 : etaT ({y} : Finset (Tor d L)) z = 0 := by unfold etaT; simp [hne]
  rw [heta0, zero_add]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  apply Finset.sum_congr rfl; intro u _
  rw [(mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).hA_def]; simp [hz]

lemma hitVec_eq_of_exposure {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (y : Tor d L) {ω₁ ω₂ : SwCfg d L N hd}
    (hexp : exposureOf hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω₁ =
      exposureOf hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω₂) :
    hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω₁ =
      hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω₂ := by
  have hK := (killedData_f_eq_of_exposure hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hexp).2
  have hU : Uext hL hd hN β q s₀ T₀ ω₁ = Uext hL hd hN β q s₀ T₀ ω₂ := by
    unfold Uext; rw [hK]
  have hA : (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₁).A =
      (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₂).A := by
    rw [(mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₁).hA_def,
      (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω₂).hA_def, hU]
  funext z; unfold hitVec; rw [hA]

/-! ## Section 2: Exact Off-Diagonal Schur Complement Identity -/

/-- Fiberwise off-diagonal next-pin identity: on every exposure fiber `ω₀`,
`cfgProb (exposure = exposure ω₀ ∧ nextPinV (s₀, x) = (s₀, y)) = Z * ipT (Uext ω₀ *ᵥ etaT {x}) (hitVec y ω₀)`. -/
theorem fiber_hit_eq_ip_Ufy {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {x y : Tor d L} (hx : x ∈ T₀) (hy : y ∈ T₀) (ω₀ : SwCfg d L N hd) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let Z := cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀)
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
      Z * ipT (Uext hL hd hN β q s₀ T₀ ω₀ *ᵥ etaT ({x} : Finset (Tor d L)))
        (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω₀) := by
  intro P Z
  let MH := matMH hL hd hN β q s₀ T₀ ω₀
  let AH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
      (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inl j)
  let BH : Matrix (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀))
      (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inl i) (Sum.inr j)
  let CH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
      (Fin (pCard (d := d) (L := L) (N := N) s₀ T₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inl j)
  let QH : Matrix (Fin (qCard hL hd hN s₀ T₀ ω₀))
      (Fin (qCard hL hd hN s₀ T₀ ω₀)) ℝ := fun i j => MH (Sum.inr i) (Sum.inr j)
  let HH := AH + BH * (1 - QH)⁻¹ * CH
  obtain ⟨hdetPos, hnext_eq_HH⟩ := schur_data_fiber hL hd hN hβ hq0 hq1 s₀ T₀ ω₀
  let fy := hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω₀
  let indY : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) → ℝ :=
    fun i => if ((eqP s₀ T₀).symm i).1 = Sum.inl (s₀, y) then 1 else 0
  let wQ : Fin (qCard hL hd hN s₀ T₀ ω₀) → ℝ :=
    fun j => wFullOf hL hd hN β q s₀ T₀ ω₀ fy ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr j))
  have hwP : ∀ i : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀),
      wFullOf hL hd hN β q s₀ T₀ ω₀ fy ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inl i)) = indY i := by
    intro i
    change wFullOf hL hd hN β q s₀ T₀ ω₀ fy
      ⟨((eqP s₀ T₀).symm i).1, pin_not_blk0 hL hd hN s₀ T₀ ω₀ ((eqP s₀ T₀).symm i).2⟩ = indY i
    rcases Finset.mem_union.mp ((eqP s₀ T₀).symm i).2 with hE | hT
    · rcases Finset.mem_image.mp hE with ⟨z, _, hz⟩
      have hne : ((eqP s₀ T₀).symm i).1 ≠ Sum.inl (s₀, y) := by rw [← hz]; simp
      simp [indY, hne, wFullOf, ← hz]
    · rcases Finset.mem_image.mp hT with ⟨z, hz, heq⟩
      have hiff : ((eqP s₀ T₀).symm i).1 = Sum.inl (s₀, y) ↔ z = y := by
        rw [← heq]; simp
      simp only [indY, wFullOf, ← heq, wLayerOf, le_refl, Nat.sub_self,
        extSegMat, Matrix.transpose_one, Matrix.one_mulVec, ite_true]
      dsimp only [fy]
      rw [hitVec_on_T hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω₀ hz]
      exact ite_eq_ite_of_iff (by simp) (fun _ => rfl) (fun _ => rfl)
  have hHarmQ : indY ᵥ* BH + wQ ᵥ* QH = wQ := by
    funext j
    let vj : HoleV hL hd hN s₀ T₀ ω₀ := (eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr j)
    have hvj_notP : vj.1 ∉ P := (Finset.mem_sdiff.mp ((eqQ hL hd hN s₀ T₀ ω₀).symm j).2).2
    have hsum_split : (indY ᵥ* BH + wQ ᵥ* QH) j =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ fy u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp (eqVH hL hd hN s₀ T₀ ω₀).symm
        (fun u => matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ fy u),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inr j))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl i)).symm)
          (hwP i).symm)
      · apply Finset.sum_congr rfl; intro k _
        exact (mul_comm _ _).trans (congrArg (· * wFullOf hL hd hN β q s₀ T₀ ω₀ fy
            ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr k)))
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inr j))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr k)).symm))
    rw [hsum_split]
    cases hv1 : vj.1 with
    | inl sx =>
      rcases sx with ⟨s, z⟩
      have hveq : vj = ⟨Sum.inl (s, z), hv1 ▸ vj.2⟩ := Subtype.ext hv1
      have harg : (Sum.inr j : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
          eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s, z), hv1 ▸ vj.2⟩ :=
        ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr j)).symm.trans
          (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
      have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ fy u) =
          ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
            matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
              (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s, z), hv1 ▸ vj.2⟩) *
              wFullOf hL hd hN β q s₀ T₀ ω₀ fy u :=
        Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
      rw [hsum_eq, matMH_wFull_inl]
      rcases eq_or_ne s s₀ with rfl | hs
      · have hznot : z ∉ T₀ := fun hz =>
          hvj_notP (hv1.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
        simp only [ite_true]
        rw [← hitVec_off_T hL hd hN hβ hq0 hq1 s T₀ hT₀ hy ω₀ hznot]
        change fy z = wFullOf hL hd hN β q s T₀ ω₀ fy vj
        rw [hveq]; simp [wFullOf, wLayerOf, extSegMat]
      · simp only [hs, ite_false]
        change wLayerOf hL hd hN β q s₀ T₀ ω₀ fy s z = wFullOf hL hd hN β q s₀ T₀ ω₀ fy vj
        rw [hveq]; rfl
    | inr zb =>
      rcases zb with ⟨z, b⟩
      cases b with
      | false =>
        have hveq : vj = ⟨Sum.inr (z, false), hv1 ▸ vj.2⟩ := Subtype.ext hv1
        have harg : (Sum.inr j : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
            eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inr (z, false), hv1 ▸ vj.2⟩ :=
          ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr j)).symm.trans
            (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
        have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
            matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inr j) *
              wFullOf hL hd hN β q s₀ T₀ ω₀ fy u) =
            ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
              matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
                (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inr (z, false), hv1 ▸ vj.2⟩) *
                wFullOf hL hd hN β q s₀ T₀ ω₀ fy u :=
          Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
        rw [hsum_eq, matMH_wFull_seam]
        exact congrArg (wFullOf hL hd hN β q s₀ T₀ ω₀ fy) hveq.symm
      | true =>
        exfalso
        exact hvj_notP (hv1.symm ▸ Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩))
  have hwQ_sol : wQ = indY ᵥ* (BH * (1 - QH)⁻¹) := by
    have hsub : wQ ᵥ* (1 - QH) = indY ᵥ* BH := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one]
      have h := congrArg (fun v => v - wQ ᵥ* QH) hHarmQ.symm
      simpa [add_sub_cancel_right] using h
    have hinv : (1 - QH) * (1 - QH)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (1 - QH) (isUnit_iff_ne_zero.mpr hdetPos.ne')
    calc wQ = wQ ᵥ* 1 := (Matrix.vecMul_one wQ).symm
      _ = wQ ᵥ* ((1 - QH) * (1 - QH)⁻¹) := by rw [hinv]
      _ = (wQ ᵥ* (1 - QH)) ᵥ* (1 - QH)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (indY ᵥ* BH) ᵥ* (1 - QH)⁻¹ := by rw [hsub]
      _ = indY ᵥ* (BH * (1 - QH)⁻¹) := Matrix.vecMul_vecMul _ _ _
  let ix := eqP s₀ T₀ ⟨Sum.inl (s₀, x), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
  let iy := eqP s₀ T₀ ⟨Sum.inl (s₀, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩
  have hindY_HH : (indY ᵥ* HH) ix = ((Uext hL hd hN β q s₀ T₀ ω₀)ᵀ *ᵥ fy) x := by
    have h1 : (indY ᵥ* HH) ix = (indY ᵥ* AH + wQ ᵥ* CH) ix := by
      dsimp only [HH]; rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← hwQ_sol]
    rw [h1]
    let vx : HoleV hL hd hN s₀ T₀ ω₀ := (eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inl ix)
    have hvx1 : vx.1 = Sum.inl (s₀, x) := by simp [vx, eqVH, ix]
    have hsum_split : (indY ᵥ* AH + wQ ᵥ* CH) ix =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ fy u := by
      simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
      rw [← Equiv.sum_comp (eqVH hL hd hN s₀ T₀ ω₀).symm
        (fun u => matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ fy u),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro i _
        exact (mul_comm _ _).trans (congrArg₂ (· * ·)
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inl ix))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl i)).symm)
          (hwP i).symm)
      · apply Finset.sum_congr rfl; intro k _
        exact (mul_comm _ _).trans (congrArg (· * wFullOf hL hd hN β q s₀ T₀ ω₀ fy
            ((eqVH hL hd hN s₀ T₀ ω₀).symm (Sum.inr k)))
          (congrArg (fun z => matMH hL hd hN β q s₀ T₀ ω₀ z (Sum.inl ix))
            ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inr k)).symm))
    rw [hsum_split]
    have hveq : vx = ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩ := Subtype.ext hvx1
    have harg : (Sum.inl ix : Fin (pCard (d := d) (L := L) (N := N) s₀ T₀) ⊕ Fin (qCard hL hd hN s₀ T₀ ω₀)) =
        eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩ :=
      ((eqVH hL hd hN s₀ T₀ ω₀).apply_symm_apply (Sum.inl ix)).symm.trans
        (congrArg (eqVH hL hd hN s₀ T₀ ω₀) hveq)
    have hsum_eq : (∑ u : HoleV hL hd hN s₀ T₀ ω₀,
        matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u) (Sum.inl ix) *
          wFullOf hL hd hN β q s₀ T₀ ω₀ fy u) =
        ∑ u : HoleV hL hd hN s₀ T₀ ω₀,
          matMH hL hd hN β q s₀ T₀ ω₀ (eqVH hL hd hN s₀ T₀ ω₀ u)
            (eqVH hL hd hN s₀ T₀ ω₀ ⟨Sum.inl (s₀, x), hvx1 ▸ vx.2⟩) *
            wFullOf hL hd hN β q s₀ T₀ ω₀ fy u :=
      Finset.sum_congr rfl (fun u _ => congrArg (· * _) (congrArg (matMH hL hd hN β q s₀ T₀ ω₀ _) harg))
    rw [hsum_eq, matMH_wFull_inl]; simp
  have hindY_eval : (indY ᵥ* HH) ix = HH iy ix := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single iy]
    · simp [indY, iy]
    · intro i _ hne
      have hval : ((eqP s₀ T₀).symm i).1 ≠ Sum.inl (s₀, y) := by
        intro h; apply hne
        have heq : (eqP s₀ T₀).symm i = ⟨Sum.inl (s₀, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩ :=
          Subtype.ext h
        calc i = eqP s₀ T₀ ((eqP s₀ T₀).symm i) := ((eqP s₀ T₀).apply_symm_apply i).symm
          _ = iy := congrArg (eqP s₀ T₀) heq
      simp [indY, hval]
    · intro h; exact absurd (Finset.mem_univ iy) h
  have hnext := hnext_eq_HH x y hx hy
  change cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
    Z * ipT (Uext hL hd hN β q s₀ T₀ ω₀ *ᵥ etaT ({x} : Finset (Tor d L))) fy
  have hnext' : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      exposureOf hL hd hN P ω = exposureOf hL hd hN P ω₀ ∧
      nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) = Z * HH iy ix := hnext
  rw [hnext', ← hindY_eval, hindY_HH]
  congr 1
  rw [ipT_mulVec]
  unfold ipT etaT
  simp

/-- Global exact off-diagonal next-pin identity:
`cfgProb (nextPinV (s₀, x) = (s₀, y)) = cfgExp (fun ω => ipT (Uext ω *ᵥ etaT {x}) (hitVec y ω))`. -/
theorem cfgProb_nextPin_eq_cfgExp_ip_Ufy {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {x y : Tor d L} (hx : x ∈ T₀) (hy : y ∈ T₀) :
    let P := softPins d L N ∪ testPins s₀ T₀
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT ({x} : Finset (Tor d L)))
          (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω)) := by
  intro P
  set EImg := Finset.univ.image (exposureOf hL hd hN P)
  have hLHS : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) =
      ∑ e ∈ EImg, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        exposureOf hL hd hN P ω = e ∧
        nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) := by
    unfold cfgProb; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.sum_eq_single (exposureOf hL hd hN P ω)]
    · by_cases h : nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y) <;> simp [h]
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩) h
  have hRHS : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT ({x} : Finset (Tor d L)))
        (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω)) =
      ∑ e ∈ EImg, ∑ ω : SwCfg d L N hd,
        if exposureOf hL hd hN P ω = e then
          cfgMass β q ω * ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT ({x} : Finset (Tor d L)))
            (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω)
        else 0 := by
    unfold cfgExp; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.sum_eq_single (exposureOf hL hd hN P ω)]
    · simp
    · intro e _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩) h
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl; intro e he
  rcases Finset.mem_image.mp he with ⟨ω₀, _, rfl⟩
  rw [fiber_hit_eq_ip_Ufy hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hx hy ω₀]
  unfold cfgProb; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro ω _
  rw [ite_mul, zero_mul]
  exact ite_eq_ite_of_iff Iff.rfl (fun h => by
    have hK := (killedData_f_eq_of_exposure hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ h).2
    have hU : Uext hL hd hN β q s₀ T₀ ω = Uext hL hd hN β q s₀ T₀ ω₀ := by unfold Uext; rw [hK]
    have hfy := hitVec_eq_of_exposure hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y h
    rw [hU, hfy]) (fun _ => rfl)

/-! ## Section 3: Exact `m`-Step Off-Diagonal Expansion -/

private lemma ipT_pow_transpose_eq' {d L : ℕ} [NeZero L] (U : Matrix (Tor d L) (Tor d L) ℝ)
    (v w : Tor d L → ℝ) (m : ℕ) :
    ipT (U *ᵥ v) ((Uᵀ ^ m) *ᵥ w) = ipT ((U ^ (m + 1)) *ᵥ v) w := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ipT_mulVec U, Matrix.mulVec_mulVec]
    have h := ih (U *ᵥ v)
    rw [Matrix.mulVec_mulVec] at h
    rw [← Matrix.mulVec_mulVec]
    simpa [pow_succ, Matrix.mul_assoc] using h

private lemma matrix_pow_sub_pow' {α : Type*} [Fintype α] [DecidableEq α]
    (B A : Matrix α α ℝ) (m : ℕ) :
    B ^ m - A ^ m = ∑ r ∈ Finset.range m, B ^ r * (B - A) * A ^ (m - 1 - r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hstep : B ^ (m + 1) - A ^ (m + 1) =
        B * (B ^ m - A ^ m) + (B - A) * A ^ m := by
      simp only [pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hstep, ih, Matrix.mul_sum, pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1; apply Finset.sum_congr rfl; intro r _
    simp only [pow_succ', Matrix.mul_assoc]
    have hidx : m - 1 - r = m - (r + 1) := by omega
    rw [hidx]

private lemma bernoulli_sub_le' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    1 - (1 - q) ^ k ≤ (k : ℝ) * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hpow1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]; nlinarith

/-- Exact `m`-step decomposition for `cfgProb (nextPinV (s₀, x) = (s₀, y))` with arbitrary
`T₀.Nonempty`, `x ∈ T₀`, `y ∈ T₀`, and `m ≥ 1` (e.g. `m = 2 * n`). -/
theorem nextPin_nstep_decomp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {x y : Tor d L} (hx : x ∈ T₀) (hy : y ∈ T₀) (m : ℕ) (hm : 1 ≤ m) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let K := fun ω => Kext hL hd hN β s₀ T₀ ω
    let U := fun ω => Uext hL hd hN β q s₀ T₀ ω
    let f := fun ω => (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f
    |cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) -
      ∑ j ∈ Finset.Icc 1 m, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) y x)| ≤
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω)) +
      (m : ℝ) ^ 2 * q +
      ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z) := by
  intro P K U f
  rw [cfgProb_nextPin_eq_cfgExp_ip_Ufy hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hx hy]
  -- Pointwise bound for every `ω`:
  have hpt : ∀ ω : SwCfg d L N hd,
      |ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω) -
        ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x| ≤
      ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω) + (m : ℝ) ^ 2 * q +
        ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
          ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z := by
    intro ω
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    let fy := hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω
    have hKds := Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω
    have hK_pow_nn : ∀ k a b, 0 ≤ ((K ω) ^ k) a b := by
      intro k; induction k with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ k ih =>
        intro a b; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (hKds.1 a z) (ih z b))
    have hK_pow_col : ∀ k b, ∑ a : Tor d L, ((K ω) ^ k) a b = 1 := by
      intro k; induction k with
      | zero => intro b; simp [Matrix.one_apply]
      | succ k ih =>
        intro b; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ a : Tor d L, K ω a z * ((K ω) ^ k) z b
            = ∑ z : Tor d L, (∑ a : Tor d L, K ω a z) * ((K ω) ^ k) z b := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, ((K ω) ^ k) z b := by
              apply Finset.sum_congr rfl; intro z _; rw [hKds.2.2 z, one_mul]
          _ = 1 := ih b
    have hK_pow_le1 : ∀ k a b, ((K ω) ^ k) a b ≤ 1 := fun k a b => by
      have h1 := Finset.single_le_sum (fun z _ => hK_pow_nn k z b) (Finset.mem_univ a)
      rwa [hK_pow_col k b] at h1
    have hU_pow : ∀ k, (U ω) ^ k = (1 - q) ^ k • (K ω) ^ k := fun k => by
      unfold U Uext; rw [smul_pow]
    have hU_nn : ∀ a b, 0 ≤ U ω a b := fun a b => by
      unfold U Uext; simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (hKds.1 a b)
    have hU_pow_le_K : ∀ k a b, 0 ≤ ((U ω) ^ k) a b ∧ ((U ω) ^ k) a b ≤ ((K ω) ^ k) a b := by
      intro k a b; rw [hU_pow k]; simp only [Matrix.smul_apply, smul_eq_mul]
      have h1q : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
      have h1q1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact ⟨mul_nonneg h1q (hK_pow_nn k a b), mul_le_of_le_one_left (hK_pow_nn k a b) h1q1⟩
    have hApow_le : ∀ (k : ℕ) (v : Tor d L → ℝ), (∀ z, 0 ≤ v z) →
        ∀ z, 0 ≤ ((kd.A ^ k) *ᵥ v) z ∧ ((kd.A ^ k) *ᵥ v) z ≤ (((U ω)ᵀ ^ k) *ᵥ v) z := by
      intro k v hv
      induction k with
      | zero => intro z; simp [hv z]
      | succ k ih =>
        intro z
        rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine ⟨Finset.sum_nonneg (fun u _ => mul_nonneg (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).1 (ih u).1),
          Finset.sum_le_sum (fun u _ => mul_le_mul (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).2
            (ih u).2 (ih u).1 (hU_nn u z))⟩
    -- (1) Iterate `fy = etaT {y} + kd.A *ᵥ fy` `m` times:
    have hiter : ∀ k : ℕ, fy = (∑ r ∈ Finset.range k, (kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) +
        (kd.A ^ k) *ᵥ fy := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_assoc]
        conv_lhs => rw [ih]
        congr 1
        conv_lhs => rw [show fy = etaT ({y} : Finset (Tor d L)) + kd.A *ᵥ fy from
          hitVec_eq_eta_add hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
    -- (2) Inner product decomposition:
    let F : ℕ → ℝ := fun j => ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L)))
      ((kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L)))
    have hip_split : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) fy =
        (∑ j ∈ Finset.Icc 1 m, F j) +
        ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) := by
      conv_lhs => rw [hiter m]
      unfold ipT; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      have hsum_v : ∀ z, (∑ r ∈ Finset.range m, (kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) z =
          ∑ r ∈ Finset.range m, ((kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) z := fun z =>
        Finset.sum_apply z _ _
      simp_rw [hsum_v, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_nbij' (fun r => r + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro r _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro r _; rfl
    -- (3) Tail bound `0 ≤ ipT (U *ᵥ etaT {x}) (A^m *ᵥ fy) ≤ ipT (U^m *ᵥ etaT T₀) (f ω)`:
    have hfy_bd : ∀ z, 0 ≤ fy z ∧ fy z ≤ f ω z := hitVec_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω
    have htail_nn : 0 ≤ ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) := by
      unfold ipT; apply Finset.sum_nonneg; intro z _
      apply mul_nonneg
      · simp [Matrix.mulVec, dotProduct, etaT]; exact hU_nn z x
      · exact (hApow_le m fy (fun u => (hfy_bd u).1) z).1
    have hUtf_le_f : ∀ z, ((U ω)ᵀ *ᵥ f ω) z ≤ f ω z := by
      intro z
      by_cases hz : z ∈ T₀
      · change ((U ω)ᵀ *ᵥ kd.f) z ≤ kd.f z
        rw [kd.hf_on_T z hz]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Uext, Matrix.smul_apply, smul_eq_mul]
        calc ∑ u : Tor d L, (1 - q) * K ω u z * kd.f u
            ≤ ∑ u : Tor d L, K ω u z := by
              apply Finset.sum_le_sum; intro u _
              have hf1 := kd.hf_bounds u
              have hKnn : 0 ≤ K ω u z := hKds.1 u z
              calc (1 - q) * K ω u z * kd.f u
                  ≤ (1 - q) * K ω u z * 1 :=
                    mul_le_mul_of_nonneg_left hf1.2 (mul_nonneg (by linarith) hKnn)
                _ ≤ K ω u z := by nlinarith
          _ = 1 := hKds.2.2 z
      · change ((U ω)ᵀ *ᵥ kd.f) z ≤ kd.f z
        rw [← kd.hf_off_T z hz]
    have htail_le : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) ≤
        ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω) := by
      have h1 : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) ≤
          ipT (U ω *ᵥ etaT T₀) (((U ω)ᵀ ^ m) *ᵥ f ω) := by
        unfold ipT; apply Finset.sum_le_sum; intro z _
        have hUx_nn : 0 ≤ (U ω *ᵥ etaT ({x} : Finset (Tor d L))) z := by
          simp [Matrix.mulVec, dotProduct, etaT]; exact hU_nn z x
        have hUx_le : (U ω *ᵥ etaT ({x} : Finset (Tor d L))) z ≤ (U ω *ᵥ etaT T₀) z := by
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (hU_nn z u)
          unfold etaT; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ((Finset.mem_singleton.mp h1) ▸ hx)
          · norm_num
          · exact le_rfl
        have hA_le : ((kd.A ^ m) *ᵥ fy) z ≤ (((U ω)ᵀ ^ m) *ᵥ f ω) z := by
          refine (hApow_le m fy (fun u => (hfy_bd u).1) z).2.trans ?_
          simp only [Matrix.mulVec, dotProduct, ← Matrix.transpose_pow, Matrix.transpose_apply]
          exact Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hfy_bd u).2 (hU_pow_le_K m u z).1)
        exact mul_le_mul hUx_le hA_le (hApow_le m fy (fun u => (hfy_bd u).1) z).1
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hU_nn z u) (by unfold etaT; split_ifs <;> norm_num)))
      have h2 : ipT (U ω *ᵥ etaT T₀) (((U ω)ᵀ ^ m) *ᵥ f ω) =
          ipT (((U ω) ^ m) *ᵥ etaT T₀) ((U ω)ᵀ *ᵥ f ω) := by
        rw [ipT_pow_transpose_eq', pow_succ', ← Matrix.mulVec_mulVec, ipT_mulVec]
      have h3 : ipT (((U ω) ^ m) *ᵥ etaT T₀) ((U ω)ᵀ *ᵥ f ω) ≤
          ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω) := by
        unfold ipT; apply Finset.sum_le_sum; intro z _
        have hUm_nn : 0 ≤ (((U ω) ^ m) *ᵥ etaT T₀) z := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K m z u).1 (by unfold etaT; split_ifs <;> norm_num))
        exact mul_le_mul_of_nonneg_left (hUtf_le_f z) hUm_nn
      linarith only [h1, h2, h3]
    -- (4) Overcount bound `0 ≤ (U^j) y x - F j ≤ ∑_{i=1}^{j-1} ∑_{z ∈ T₀} (K^i) z x * (K^(j-i)) y z`:
    have hover : ∀ j ∈ Finset.Icc 1 m,
        0 ≤ ((U ω) ^ j) y x - F j ∧
        ((U ω) ^ j) y x - F j ≤ ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
          ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hUj_eq : ((U ω) ^ j) y x = ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L)))
          (((U ω)ᵀ ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) := by
        rw [ipT_pow_transpose_eq', show j - 1 + 1 = j by omega]
        unfold ipT etaT; simp [Matrix.mulVec, dotProduct]
      have heta_y_nn : ∀ z, 0 ≤ etaT ({y} : Finset (Tor d L)) z := fun z => by unfold etaT; split_ifs <;> norm_num
      constructor
      · rw [hUj_eq]; dsimp only [F]; unfold ipT; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_nonneg; intro z _
        rw [← mul_sub]
        apply mul_nonneg
        · simp [Matrix.mulVec, dotProduct, etaT]; exact hU_nn z x
        · exact sub_nonneg.mpr (hApow_le (j - 1) _ heta_y_nn z).2
      · rw [hUj_eq]; dsimp only [F]
        have hsub : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (((U ω)ᵀ ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) -
            ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) =
            ∑ r ∈ Finset.range (j - 1),
              ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L)))
                (((U ω)ᵀ ^ r * ((U ω)ᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L))) := by
          have h1 : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (((U ω)ᵀ ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) -
              ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) =
              ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((((U ω)ᵀ ^ (j - 1) - kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L)))) := by
            unfold ipT; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro z _
            rw [Matrix.sub_mulVec, Pi.sub_apply]; ring
          rw [h1, matrix_pow_sub_pow', Matrix.sum_mulVec]
          unfold ipT
          have hsum_v : ∀ z, (∑ r ∈ Finset.range (j - 1),
              ((U ω)ᵀ ^ r * ((U ω)ᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L))) z =
              ∑ r ∈ Finset.range (j - 1),
              (((U ω)ᵀ ^ r * ((U ω)ᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L))) z :=
            fun z => Finset.sum_apply z _ _
          simp_rw [hsum_v, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsub]
        have hterm_le : ∀ r ∈ Finset.range (j - 1),
            ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L)))
              (((U ω)ᵀ ^ r * ((U ω)ᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L))) ≤
            ∑ z ∈ T₀, ((K ω) ^ (r + 1)) z x * ((K ω) ^ (j - (r + 1))) y z := by
          intro r hr
          have hr_lt : r < j - 1 := Finset.mem_range.mp hr
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ipT_pow_transpose_eq',
            ← Matrix.mulVec_mulVec]
          -- `((U ω)ᵀ - kd.A) *ᵥ w` vanishes off `T₀` and equals `(U ω)ᵀ *ᵥ w` on `T₀`:
          set w : Tor d L → ℝ := (kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L))
          have hw_nn : ∀ u, 0 ≤ w u := fun u => (hApow_le (j - 1 - 1 - r) _ heta_y_nn u).1
          have hdiff_vec : ∀ z, (((U ω)ᵀ - kd.A) *ᵥ w) z = if z ∈ T₀ then ((U ω)ᵀ *ᵥ w) z else 0 := by
            intro z; simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
            by_cases hz : z ∈ T₀
            · simp only [hz, ite_true]; apply Finset.sum_congr rfl; intro u _
              rw [kd.hA_def]; simp [hz]
            · simp only [hz, ite_false]; apply Finset.sum_eq_zero; intro u _
              rw [kd.hA_def]; simp [U, hz]
          unfold ipT; simp_rw [hdiff_vec]
          rw [← Finset.sum_subset (s₁ := T₀) (Finset.subset_univ _) (fun z _ hz => by simp [hz])]
          apply Finset.sum_le_sum; intro z hz
          simp only [hz, ite_true]
          have h1st : (((U ω) ^ (r + 1)) *ᵥ etaT ({x} : Finset (Tor d L))) z = ((U ω) ^ (r + 1)) z x := by
            simp [Matrix.mulVec, dotProduct, etaT]
          rw [h1st]
          have h2nd_nn : 0 ≤ ((U ω)ᵀ *ᵥ w) z := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_nn u z) (hw_nn u))
          have h2nd_le : ((U ω)ᵀ *ᵥ w) z ≤ ((K ω) ^ (j - (r + 1))) y z := by
            have h1 : ((U ω)ᵀ *ᵥ w) z ≤ ((U ω)ᵀ *ᵥ (((U ω)ᵀ ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L)))) z := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              exact Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (hApow_le (j - 1 - 1 - r) _ heta_y_nn u).2 (hU_nn u z))
            have h2 : ((U ω)ᵀ *ᵥ (((U ω)ᵀ ^ (j - 1 - 1 - r)) *ᵥ etaT ({y} : Finset (Tor d L)))) z =
                ((U ω) ^ (j - (r + 1))) y z := by
              rw [Matrix.mulVec_mulVec, ← pow_succ', show j - 1 - 1 - r + 1 = j - (r + 1) by omega,
                ← Matrix.transpose_pow]
              simp [Matrix.mulVec, dotProduct, etaT, Matrix.transpose_apply]
            exact h1.trans (h2.le.trans (hU_pow_le_K (j - (r + 1)) y z).2)
          exact mul_le_mul (hU_pow_le_K (r + 1) z x).2 h2nd_le h2nd_nn (hK_pow_nn (r + 1) z x)
        calc ∑ r ∈ Finset.range (j - 1), _
            ≤ ∑ r ∈ Finset.range (j - 1), ∑ z ∈ T₀, ((K ω) ^ (r + 1)) z x * ((K ω) ^ (j - (r + 1))) y z :=
              Finset.sum_le_sum hterm_le
          _ = ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀, ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z := by
              refine Finset.sum_nbij' (fun r => r + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
              · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
              · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
              · intro r _; omega
              · intro i hi; rw [Finset.mem_Icc] at hi; omega
              · intro r _; rfl
    -- (5) Survival stripping `0 ≤ (K^j) y x - (U^j) y x ≤ m * q`:
    have hsurv : ∀ j ∈ Finset.Icc 1 m,
        0 ≤ ((K ω) ^ j) y x - ((U ω) ^ j) y x ∧ ((K ω) ^ j) y x - ((U ω) ^ j) y x ≤ (m : ℝ) * q := by
      intro j hj
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      rw [hU_pow j]; simp only [Matrix.smul_apply, smul_eq_mul]
      have h1 : ((K ω) ^ j) y x - (1 - q) ^ j * ((K ω) ^ j) y x = (1 - (1 - q) ^ j) * ((K ω) ^ j) y x := by ring
      rw [h1]
      have h1q1 : (1 - q) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      refine ⟨mul_nonneg (by linarith) (hK_pow_nn j y x), ?_⟩
      calc (1 - (1 - q) ^ j) * ((K ω) ^ j) y x
          ≤ (1 - (1 - q) ^ j) * 1 := mul_le_mul_of_nonneg_left (hK_pow_le1 j y x) (by linarith)
        _ = 1 - (1 - q) ^ j := mul_one _
        _ ≤ (j : ℝ) * q := bernoulli_sub_le' hq0.le hq1.le j
        _ ≤ (m : ℝ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hq0.le
    -- (6) Combine:
    rw [hip_split]
    have hdiff_eq : (∑ j ∈ Finset.Icc 1 m, F j) +
        ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) -
        ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x =
        ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) -
        ∑ j ∈ Finset.Icc 1 m, (((K ω) ^ j) y x - ((U ω) ^ j) y x) -
        ∑ j ∈ Finset.Icc 1 m, (((U ω) ^ j) y x - F j) := by
      simp only [Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    have hs1_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, (((K ω) ^ j) y x - ((U ω) ^ j) y x) :=
      Finset.sum_nonneg (fun j hj => (hsurv j hj).1)
    have hs2_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, (((U ω) ^ j) y x - F j) :=
      Finset.sum_nonneg (fun j hj => (hover j hj).1)
    have hs1_le : ∑ j ∈ Finset.Icc 1 m, (((K ω) ^ j) y x - ((U ω) ^ j) y x) ≤ (m : ℝ) ^ 2 * q := by
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 m, ((m : ℝ) * q) := Finset.sum_le_sum (fun j hj => (hsurv j hj).2)
        _ = (m : ℝ) * ((m : ℝ) * q) := by simp [Nat.card_Icc]
        _ = (m : ℝ) ^ 2 * q := by ring
    have hs2_le : ∑ j ∈ Finset.Icc 1 m, (((U ω) ^ j) y x - F j) ≤
        ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
          ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z :=
      Finset.sum_le_sum (fun j hj => (hover j hj).2)
    rw [abs_le]; constructor <;> linarith only [htail_nn, htail_le, hs1_nn, hs2_nn, hs1_le, hs2_le]
  -- Take `cfgExp` of `hpt`:
  have hsum_exp : ∑ j ∈ Finset.Icc 1 m,
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) y x) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x) := by
    unfold cfgExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum_exp]
  have habs_exp : |cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω)) -
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x)| ≤
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        |ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω) -
          ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x|) := by
    unfold cfgExp; rw [← Finset.sum_sub_distrib]
    calc |∑ ω : SwCfg d L N hd, (cfgMass β q ω * _ - cfgMass β q ω * _)|
        ≤ ∑ ω : SwCfg d L N hd, |cfgMass β q ω * _ - cfgMass β q ω * _| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : SwCfg d L N hd, cfgMass β q ω * |_ - _| := by
          apply Finset.sum_congr rfl; intro ω _
          rw [← mul_sub, abs_mul, abs_of_nonneg (cfgMass_nonneg hβ hN hq0.le hq1.le ω)]
  refine habs_exp.trans ?_
  have hmono : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      |ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω) -
        ∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x|) ≤
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω) + (m : ℝ) ^ 2 * q +
        ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (j - 1), ∑ z ∈ T₀,
          ((K ω) ^ i) z x * ((K ω) ^ (j - i)) y z) := by
    unfold cfgExp
    exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (cfgMass_nonneg hβ hN hq0.le hq1.le ω))
  refine hmono.trans (le_of_eq ?_)
  unfold cfgExp
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [← Finset.sum_mul, sum_cfgMass, one_mul]
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]

end
end TothOCW
