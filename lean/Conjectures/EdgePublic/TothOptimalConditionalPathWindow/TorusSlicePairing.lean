import Mathlib
import Conjectures.EdgePublic.TothReturnEnergyAbsorption
import Conjectures.EdgePublic.TothSparsePinBootstrap
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows

open scoped BigOperators Matrix Classical

namespace TothOCW
noncomputable section

/-! ## Section 1: Elementary helpers and `BootToolkit` structure -/

/-- Any stretched-exponential decay `exp (-c * x^ξ)` is dominated by `C * x^(-k)` for `x ≥ 1`. -/
lemma exists_C_exp_neg_rpow_le {c ξ k : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (_hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-c * x ^ ξ) ≤ C * x ^ (-k) := by
  let m : ℕ := Nat.ceil (k / ξ)
  have hm_ge : k ≤ (m : ℝ) * ξ := (div_le_iff₀ hξ).mp (Nat.le_ceil (k / ξ))
  let C : ℝ := (Nat.factorial m : ℝ) / c ^ m
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hc m)
  refine ⟨C, hC_pos, ?_⟩
  intro x hx
  have hx_pos : 0 < x := by linarith
  set u : ℝ := c * x ^ ξ
  have hu_pos : 0 < u := mul_pos hc (Real.rpow_pos_of_pos hx_pos ξ)
  have hfact : u ^ m / (Nat.factorial m : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le m
  have hexp_inv : Real.exp (-u) ≤ (Nat.factorial m : ℝ) / u ^ m := by
    rw [Real.exp_neg]
    have h1 : (Real.exp u)⁻¹ ≤ (u ^ m / (Nat.factorial m : ℝ))⁻¹ :=
      inv_anti₀ (div_pos (pow_pos hu_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))) hfact
    simpa [inv_div] using h1
  have hu_pow : u ^ m = c ^ m * x ^ ((m : ℝ) * ξ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ξ) m, ← Real.rpow_mul hx_pos.le]
    congr 2; ring
  have hdiv : (Nat.factorial m : ℝ) / u ^ m = C * x ^ (-((m : ℝ) * ξ)) := by
    rw [hu_pow, Real.rpow_neg hx_pos.le]
    unfold C; field_simp
  have hrpow : x ^ (-((m : ℝ) * ξ)) ≤ x ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc Real.exp (-c * x ^ ξ) = Real.exp (-u) := by unfold u; ring_nf
    _ ≤ (Nat.factorial m : ℝ) / u ^ m := hexp_inv
    _ = C * x ^ (-((m : ℝ) * ξ)) := hdiv
    _ ≤ C * x ^ (-k) := mul_le_mul_of_nonneg_left hrpow hC_pos.le

lemma cycLayer_add_val {d N : ℕ} (s : Fin (numLayers d N)) (a b : ℕ) :
    cycLayer (cycLayer s a) b = cycLayer s (a + b) := by
  apply Fin.ext
  simp only [cycLayer, Nat.mod_add_mod, Nat.add_assoc]

lemma cycLayer_numLayers {d N : ℕ} (s : Fin (numLayers d N)) :
    cycLayer s (2 * d * N) = s := by
  apply Fin.ext
  change (s.val + numLayers d N) % numLayers d N = s.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

lemma testPin_not_mem_blockedAtLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) {v : Tor d L} (hv : v ∈ T₀) :
    v ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s₀ ω := by
  intro hmem
  have hblk := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2 0
  exact hblk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))

lemma regSliceZ_imp_nashSparseT {d L : ℕ} [NeZero L] {M_nash Mstar : ℕ} (hM : M_nash ≤ Mstar)
    {B : Finset (Tor d L)} {x₀ : Fin d → ℤ} {A : ℝ}
    (hreg : regSliceZ Mstar (liftBlocked (L := L) x₀ B) x₀ A) :
    nashSparseT B x₀ A M_nash (L / 4 + 2) := by
  intro z hz
  refine lt_of_le_of_lt (Finset.card_le_card (fun w hw => ?_)) (hreg.1 z hz)
  have hw' := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw'.1, hw'.2.trans (by exact_mod_cast hM)⟩

lemma extSegBox_zero_of_not_mem_boxT_left {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) {k : ℕ} (hk : 0 < k) {y x : Tor d L} (hy : y ∉ boxT x₀ A) :
    extSegBox hL hd hN β P ω x₀ A s k y x = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨k', rfl⟩
  change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k') * extSegBox hL hd hN β P ω x₀ A s k') y x = 0
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun z _ => by unfold extLayerBox; simp [hy])

lemma extSegBox_zero_of_not_mem_boxT_right {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ) (A : ℝ)
    (s : Fin (numLayers d N)) {k : ℕ} (hk : 0 < k) {y x : Tor d L} (hx : x ∉ boxT x₀ A) :
    extSegBox hL hd hN β P ω x₀ A s k y x = 0 := by
  have hk1 : k = 1 + (k - 1) := by omega
  rw [hk1, extSegBox_add, Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro z _
  have hone : extSegBox hL hd hN β P ω x₀ A s 1 z x = extLayerBox hL hd hN β P ω x₀ A s z x := by
    simp [extSegBox, cycLayer_zero]
  rw [hone]; unfold extLayerBox; simp [hx]

/-- Event that at most `R / 10` rounds out of `R` starting at `s_start` fail to be jump-free and Nash-sparse. -/
def nashGood {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) (A : ℝ) (M_nash : ℕ)
    (s_start : Fin (numLayers d N)) (R : ℕ) (ω : SwCfg d L N hd) : Prop :=
  ((Finset.univ.filter (fun r : Fin R =>
    ¬ (JumpFreeRound hL hd hN P ω (cycLayer s_start (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * r.val)) ω)
         x₀ A M_nash (L / 4 + 2)))).card : ℝ) ≤ (R : ℝ) / 10

lemma cfgProb_or_le {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P Q : SwCfg d L N hd → Prop) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => P ω ∨ Q ω) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q P + cfgProb (L := L) (N := N) (hd := hd) β q Q := by
  unfold cfgProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro ω _
  have hm := cfgMass_nonneg hβ hN hq0 hq1 ω
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp only [hp, hq, or_true, or_false, ite_true, ite_false]
  · linarith
  · linarith
  · linarith
  · linarith

lemma cfgExp_mono {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f g : SwCfg d L N hd → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    cfgExp (L := L) (N := N) (hd := hd) β q f ≤ cfgExp (L := L) (N := N) (hd := hd) β q g := by
  unfold cfgExp
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (cfgMass_nonneg hβ hN hq0 hq1 ω))

lemma cfgExp_nonneg {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : SwCfg d L N hd → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q f := by
  unfold cfgExp
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (cfgMass_nonneg hβ hN hq0 hq1 ω) (h ω))

lemma cfgExp_add {d L N : ℕ} [NeZero L] {hd : 0 < d}
    (β q : ℝ) (f g : SwCfg d L N hd → ℝ) :
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => f ω + g ω) =
      cfgExp (L := L) (N := N) (hd := hd) β q f + cfgExp (L := L) (N := N) (hd := hd) β q g := by
  unfold cfgExp; simp_rw [mul_add, Finset.sum_add_distrib]

lemma cfgExp_const_mul {d L N : ℕ} [NeZero L] {hd : 0 < d}
    (β q c : ℝ) (f : SwCfg d L N hd → ℝ) :
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => c * f ω) =
      c * cfgExp (L := L) (N := N) (hd := hd) β q f := by
  unfold cfgExp; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _; ring

lemma cfgExp_indicator_eq_cfgProb {d L N : ℕ} [NeZero L] {hd : 0 < d}
    (β q : ℝ) (P : SwCfg d L N hd → Prop) [DecidablePred P] :
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => if P ω then (1 : ℝ) else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q P := by
  unfold cfgExp cfgProb
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : P ω <;> simp [h]

lemma cfgExp_sum_fin {d L N m : ℕ} [NeZero L] {hd : 0 < d}
    (β q : ℝ) (f : Fin m → SwCfg d L N hd → ℝ) :
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ i : Fin m, f i ω) =
      ∑ i : Fin m, cfgExp (L := L) (N := N) (hd := hd) β q (f i) := by
  unfold cfgExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- Complete toolkit bundling Nash decay, confined exit (fwd+bwd, 1-period+multi-period),
and adaptive multisource slice flows with mutually compatible constants. -/
structure BootToolkit (d : ℕ) where
  hd3 : 3 ≤ d
  hd : 0 < d
  M_nash : ℕ
  A₀_nash : ℝ
  C_pt : ℝ
  C_prop : ℝ
  c_prop : ℝ
  fc : SliceFlowConsts d
  hM_nash : 20 * d + 20 < M_nash
  hA₀_nash : 1 ≤ A₀_nash
  hC_pt : 0 < C_pt
  hC_prop : 1 ≤ C_prop
  hc_prop : 0 < c_prop
  hfc_M : fc.M_nash = M_nash
  hfc_C : fc.C₀_flow = max 1 (C_pt * (3 : ℝ) ^ ((d : ℝ) / 2))
  hNash : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
    {β : ℝ}, 0 < β → 8 * (d : ℝ) * β ≤ (N : ℝ) →
    ∀ (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A : ℝ}, A₀_nash ≤ A → ∀ {R_lift : ℕ},
    A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
    ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, 2 ≤ R →
    let P := softPins d L N ∪ testPins s₀ T₀
    ((Finset.univ.filter (fun r : Fin R =>
      ¬ (JumpFreeRound hL hd hN P ω (cycLayer s_start (2 * d * r.val)) ∧
         nashSparseT (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * r.val)) ω)
           x₀ A M_nash R_lift))).card : ℝ) ≤ (R : ℝ) / 10 →
    ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
      x ∉ blockedAtLayer hL hd hN P s_start ω →
      y ∉ blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * R)) ω →
      extSegBox hL hd hN β P ω x₀ A s_start (2 * d * R) y x ≤
        C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
  hExitOne : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
    {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
    ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A : ℝ}, C_prop * β ≤ A →
    ∀ (s_start : Fin (numLayers d N)) {R : ℕ}, R ≤ N →
    cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMass hL hd hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
      Real.exp (-c_prop * β) ∧
    cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMassBwd hL hd hN β P ω x₀ A s_start (2 * d * R) (redT x₀)) ≤
      Real.exp (-c_prop * β)
  hExitMulti : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
    {β q : ℝ}, 1 ≤ β → 0 ≤ q → q ≤ 1 →
    ∀ (P : Finset (VNet d L N)) (x₀ : Fin d → ℤ) {A₁ : ℝ}, C_prop * β ≤ A₁ →
    ∀ (s_start : Fin (numLayers d N)) (n : ℕ) {R : ℕ}, R ≤ n * N →
    cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMass hL hd hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
      (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β) ∧
    cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => exitMassBwd hL hd hN β P ω x₀ ((n : ℝ) * A₁) s_start (2 * d * R) (redT x₀)) ≤
      (n : ℝ) * ((2 * Nat.floor ((n : ℝ) * A₁) + 1 : ℕ) : ℝ) ^ d * Real.exp (-c_prop * β)
  hFlow : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
    {β q : ℝ}, 0 < β → 0 ≤ q → q ≤ 1 →
    ∀ {A s p_boot : ℝ}, fc.A₀_flow ≤ A → 1 ≤ s → s ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
    0 ≤ p_boot → p_boot ≤ fc.p₀_sp →
    ∀ (s_mid : Fin (numLayers d N)) (B_tor : SwCfg d L N hd → Finset (Tor d L)),
    (∀ ω, B_tor ω ⊆ blockedEAt hL hd hN s_mid ω) →
    (∀ F : Finset (Tor d L), F.Nonempty → sparseT (3 * (fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => F ⊆ blockedEAt hL hd hN s_mid ω) ≤ p_boot ^ F.card) →
    ∀ {m : ℕ} (x : Fin m → (Fin d → ℤ))
    (sourceMass : SwCfg d L N hd → Fin m → (Fin d → ℤ) → ℝ),
    (∀ ω i y, sourceMass ω i y ≠ 0 →
      regSliceZ fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A ∧
      rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω) →
    (∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
      (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ fc.C₀_flow * s ^ (-(d : ℝ))) ∧
      (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1) →
    ∀ (Y : SwCfg d L N hd → Tor d L → ℝ),
    let Λ := fun (ω : SwCfg d L N hd) (i : Fin m) (v : Tor d L) =>
      ∑' y : Fin d → ℤ, if redT (L := L) y = v then sourceMass ω i y else 0
    (∀ i : Fin m,
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => ¬ regSliceZ fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A) ≤
      fc.C_sp * A ^ d * p_boot ^ (2 * d) + fc.C_sp * Real.exp (-fc.c_sp * A ^ fc.ξ_sp)) ∧
    (cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
      Real.sqrt ((m : ℝ) ^ 2 * fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y ω))) +
      fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y ω)))) ∧
    (Function.Injective (fun i => redT (L := L) (x i)) →
      (∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
        ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card : ℝ) ≤
          (3 * (fc.M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
      cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
      Real.sqrt (fc.C_dual * (3 * (fc.M_sp : ℝ)) * (m : ℝ) * A ^ ((1 : ℝ) / 100) *
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y ω))) +
      fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y ω))))
  hCompTail : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
    {β q : ℝ}, 0 < β → 0 ≤ q → q ≤ 1 →
    ∀ {p_boot : ℝ}, 0 ≤ p_boot → p_boot ≤ fc.p₀_sp → 100 ≤ L →
    ∀ (s_mid : Fin (numLayers d N)) (B_tor : SwCfg d L N hd → Finset (Tor d L)),
    (∀ ω, B_tor ω ⊆ blockedEAt hL hd hN s_mid ω) →
    (∀ F : Finset (Tor d L), F.Nonempty → sparseT (3 * (fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => F ⊆ blockedEAt hL hd hN s_mid ω) ≤ p_boot ^ F.card) →
    ∀ (x₀ z : Fin d → ℤ) (h : ℝ), 1 ≤ h →
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => z ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
        ∃ w ∈ liftBlocked (L := L) x₀ (B_tor ω),
          Relation.ReflTransGen (fun u v : Fin d → ℤ =>
            u ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧
            v ∈ liftBlocked (L := L) x₀ (B_tor ω) ∧ rhoZ u v ≤ 8) z w ∧
          h ≤ rhoZ w z) ≤
    fc.C_sp * Real.exp (-fc.c_sp * h ^ fc.γ_sp)

def BootToolkit.A₀_all {d : ℕ} (bt : BootToolkit d) : ℝ :=
  max bt.A₀_nash bt.fc.A₀_flow

lemma BootToolkit.hA₀_all_ge1 {d : ℕ} (bt : BootToolkit d) : 1 ≤ bt.A₀_all :=
  le_trans bt.hA₀_nash (le_max_left _ _)

theorem exists_boot_toolkit {d : ℕ} (hd3 : 3 ≤ d) : Nonempty (BootToolkit d) := by
  have hd : 0 < d := by omega
  obtain ⟨M_nash, A₀_nash, C_pt, hMn, hA0n, hCpt, hNash⟩ := extSegBox_pointwise_nash hd3
  obtain ⟨C_prop, c_prop, hCp, hcp, hExitOne, hExitMulti⟩ := cfgExp_exitMass_package hd3
  let C₀_flow : ℝ := max 1 (C_pt * (3 : ℝ) ^ ((d : ℝ) / 2))
  obtain ⟨fc, hfc_M, hfc_C, hFlow, hCompTail⟩ := exists_sliceFlow_package hd3 M_nash hMn C₀_flow (le_max_left _ _)
  exact ⟨{
    hd3 := hd3, hd := hd, M_nash := M_nash, A₀_nash := A₀_nash, C_pt := C_pt,
    C_prop := C_prop, c_prop := c_prop, fc := fc,
    hM_nash := hMn, hA₀_nash := hA0n, hC_pt := hCpt, hC_prop := hCp, hc_prop := hcp,
    hfc_M := hfc_M, hfc_C := hfc_C,
    hNash := fun {_ _ _} hL hN {_} hβ hN_big s₀ T₀ ω x₀ {_} hA {_} hRA hRL s_start {_} hR =>
      hNash hL hN hβ hN_big s₀ T₀ ω x₀ hA hRA hRL s_start hR,
    hExitOne := fun {_ _ _} hL hN {_ _} hβ hq0 hq1 P x₀ {_} hA s_start {_} hR =>
      hExitOne hL hN hβ hq0 hq1 P x₀ hA s_start hR,
    hExitMulti := fun {_ _ _} hL hN {_ _} hβ hq0 hq1 P x₀ {_} hA₁ s_start n {_} hR =>
      hExitMulti hL hN hβ hq0 hq1 P x₀ hA₁ s_start n hR,
    hFlow := fun {_ _ _} hL hN {_ _} hβ hq0 hq1 {_ _ _} hA hs1 hsA hLA hp0 hp_le s_mid B_tor hB_sub hBoot {_} x src hreg hbd Y =>
      hFlow hL hN hβ hq0 hq1 hA hs1 hsA hLA hp0 hp_le s_mid B_tor hB_sub hBoot x src hreg hbd Y,
    hCompTail := fun {_ _ _} hL hN {_ _} hβ hq0 hq1 {_} hp0 hp_le hL100 s_mid B_tor hB_sub hBoot x₀ z h hh =>
      hCompTail hL hN hβ hq0 hq1 hp0 hp_le hL100 s_mid B_tor hB_sub hBoot x₀ z h hh
  }⟩

/-- Markov bound on `¬ nashGood` over any `R ≥ 1` rounds starting at `s_start`. -/
theorem cfgProb_not_nashGood_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d) (hL : Even L) (hN : 0 < N)
    {β q A p_boot : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA_flow : bt.fc.A₀_flow ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ p_boot ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 0 < R) :
    cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ nashGood hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) x₀ A bt.M_nash s_start R ω) ≤
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
  let P := softPins d L N ∪ testPins s₀ T₀
  have hA1 : 1 ≤ A := bt.fc.hA₀_flow.trans hA_flow
  have hM_le : bt.M_nash ≤ bt.fc.Mstar := bt.hfc_M ▸ bt.fc.hMstar_nash
  let badR : SwCfg d L N bt.hd → Fin R → Prop := fun ω r =>
    ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s_start (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s_start (2 * d * r.val)) ω)
         x₀ A bt.M_nash (L / 4 + 2))
  have hmarkov : ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω) ≤
      ∑ r : Fin R, cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) := by
    have hpt : ∀ ω : SwCfg d L N bt.hd,
        ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0) ≤
          ∑ r : Fin R, (if badR ω r then (1 : ℝ) else 0) := by
      intro ω
      have hcard : ∑ r : Fin R, (if badR ω r then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun r : Fin R => badR ω r)).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hcard]
      by_cases hng : ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω
      · rw [ite_eq_left_iff.mpr (fun h => absurd hng h), mul_one]
        exact le_of_lt (lt_of_not_ge hng)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hng), mul_zero]
        exact Nat.cast_nonneg _
    have hLHS : ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω) =
        cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0)) := by
      rw [cfgExp_const_mul, cfgExp_indicator_eq_cfgProb]
    calc ((R : ℝ) / 10) * cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω)
        = cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            ((R : ℝ) / 10) * (if ¬ nashGood hL bt.hd hN P x₀ A bt.M_nash s_start R ω then (1 : ℝ) else 0)) := hLHS
      _ ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ∑ r : Fin R, if badR ω r then (1 : ℝ) else 0) :=
          cfgExp_mono hβ hN hq0 hq1 hpt
      _ = ∑ r : Fin R, cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) := by
          rw [cfgExp_sum_fin]
          apply Finset.sum_congr rfl; intro r _
          exact cfgExp_indicator_eq_cfgProb β q _
  have hterm : ∀ r : Fin R,
      cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) ≤
        (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) := by
    intro r
    set s_r := cycLayer s_start (2 * d * r.val)
    have himp : ∀ ω, badR ω r →
        ¬ JumpFreeRound hL bt.hd hN P ω s_r ∨
        ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A := by
      intro ω hb
      by_cases hjf : JumpFreeRound hL bt.hd hN P ω s_r
      · right; intro hreg; exact hb ⟨hjf, regSliceZ_imp_nashSparseT hM_le hreg⟩
      · exact Or.inl hjf
    have hreg_prob : cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A) ≤
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp) :=
      (bt.hFlow hL hN hβ hq0 hq1 hA_flow le_rfl hA1 hLA hp0 hp_le s_r
        (blockedAtLayer hL bt.hd hN P s_r)
        (fun ω => blockedAtLayer_subset_blockedEAt hL bt.hd hN s₀ s_r T₀ ω)
        (hBoot_all s_r) (m := 1) (fun _ => x₀) (fun _ _ _ => 0)
        (fun _ _ _ h => absurd rfl h)
        (fun _ _ => ⟨by simp, fun _ => ⟨le_rfl, by have := bt.fc.hC₀_flow; positivity⟩, by simp⟩)
        (fun _ _ => 0)).1 0
    calc cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r)
        ≤ cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => ¬ JumpFreeRound hL bt.hd hN P ω s_r) +
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN P s_r ω)) x₀ A) :=
          (cfgProb_mono hβ hN hq0 hq1 himp).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)
      _ ≤ (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          (bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
          exact sum_mono_pair (cfgProb_not_jumpFreeRound_le hL bt.hd hN hβ hq0 hq1 P s_r) hreg_prob
      _ = _ := by ring
  have hsum : ∑ r : Fin R, cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω => badR ω r) ≤
      (R : ℝ) * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
    calc _ ≤ ∑ _r : Fin R, ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
            bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) :=
          Finset.sum_le_sum (fun r _ => hterm r)
      _ = _ := by simp; ring
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  nlinarith

/-! ## Section 2: Master forward and backward slice-pairing lemma -/

lemma rhoT_redT_le_rhoZ {d L : ℕ} [NeZero L] (x y : Fin d → ℤ) :
    rhoT (redT (L := L) x) (redT (L := L) y) ≤ rhoZ x y := by
  unfold rhoT rhoZ redT
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have hnorm := norm_le_pi_norm (fun k : Fin d => (x k : ℝ) - (y k : ℝ)) j
  rw [Real.norm_eq_abs] at hnorm
  have hLpos : 0 < L := NeZero.pos L
  set a := x j
  set b := y j
  set d_int : ℤ := a - b
  have hmod_le : min ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)
      ((L : ℝ) - ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
    have hlt_a : ((a : ZMod L).val : ℤ) < (L : ℤ) := by exact_mod_cast (a : ZMod L).val_lt
    have hlt_b : ((b : ZMod L).val : ℤ) < (L : ℤ) := by exact_mod_cast (b : ZMod L).val_lt
    have hnn_a : (0 : ℤ) ≤ ((a : ZMod L).val : ℤ) := Nat.cast_nonneg _
    have hnn_b : (0 : ℤ) ≤ ((b : ZMod L).val : ℤ) := Nat.cast_nonneg _
    by_cases hbig : (L : ℤ) ≤ |d_int|
    · have hmin_le : min ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)
          ((L : ℝ) - ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)) ≤ (L : ℝ) :=
        le_trans (min_le_left _ _) (by
          have : deltaL (a : ZMod L) (b : ZMod L) ≤ L := by unfold deltaL; omega
          exact_mod_cast this)
      have hbigR : (L : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have : ((|d_int| : ℤ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by simp [d_int]
        rw [← this]; exact_mod_cast hbig
      exact hmin_le.trans hbigR
    · push Not at hbig
      set diff : ℤ := ((a : ZMod L).val : ℤ) - ((b : ZMod L).val : ℤ)
      have hcast0 : ((diff - d_int : ℤ) : ZMod L) = 0 := by
        simp [diff, d_int]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (diff - d_int) L).mp hcast0
      have hdiff_bd : -(L : ℤ) < diff ∧ diff < (L : ℤ) := ⟨by omega, by omega⟩
      have hd_bd : -(L : ℤ) < d_int ∧ d_int < (L : ℤ) := abs_lt.mp hbig
      have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
        have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
        have hk1 : -2 < k := by nlinarith
        have hk2 : k < 2 := by nlinarith
        omega
      rcases hk_cases with rfl | rfl | rfl
      · have : (deltaL (a : ZMod L) (b : ZMod L) : ℤ) = (L : ℤ) - d_int := by unfold deltaL; omega
        have hle : (L : ℝ) - ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) = (d_int : ℝ) := by
          have hcast : ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) = (L : ℝ) - (d_int : ℝ) := by
            exact_mod_cast this
          linarith
        refine (min_le_right _ _).trans ?_
        rw [hle]
        have : (d_int : ℝ) = (a : ℝ) - (b : ℝ) := by simp [d_int]
        rw [this]; exact le_abs_self _
      · have hdeq : diff = d_int := by omega
        have habs : (deltaL (a : ZMod L) (b : ZMod L) : ℤ) = |d_int| := by
          unfold deltaL; rw [← hdeq]; exact Int.natCast_natAbs diff
        refine (min_le_left _ _).trans ?_
        have hcast : ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
          have h1 : ((|d_int| : ℤ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by simp [d_int]
          rw [← h1]; exact_mod_cast habs
        rw [hcast]
      · have : (deltaL (a : ZMod L) (b : ZMod L) : ℤ) = (L : ℤ) + d_int := by unfold deltaL; omega
        have hle : (L : ℝ) - ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) = -(d_int : ℝ) := by
          have hcast : ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) = (L : ℝ) + (d_int : ℝ) := by
            exact_mod_cast this
          linarith
        refine (min_le_right _ _).trans ?_
        rw [hle]
        have : -(d_int : ℝ) = -((a : ℝ) - (b : ℝ)) := by simp [d_int]
        rw [this]; exact neg_le_abs _
  have hnn : 0 ≤ min ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)
      ((L : ℝ) - ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ)) := by
    apply le_min (Nat.cast_nonneg _)
    have : deltaL (a : ZMod L) (b : ZMod L) ≤ L := by
      unfold deltaL; have := (a : ZMod L).val_lt; have := (b : ZMod L).val_lt; omega
    have hcast : ((deltaL (a : ZMod L) (b : ZMod L) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hmod_le.trans hnorm

/-- Master slice-pairing lemma (handles BOTH `bwd = false` for `extSegMat` and `bwd = true` for `extSegMatᵀ`).
Returns BOTH the general-`m` bound and the sparse-`T₁` bound! -/
theorem cfgExp_slice_pairing {d L N : ℕ} [NeZero L] (bt : BootToolkit d) (hL : Even L) (hN : 0 < N)
    {β q A s p_boot exitBound : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_all : bt.A₀_all ≤ A) (hs1 : 1 ≤ s) (hsA : s ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s_m : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s_m ω) ≤ p_boot ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ T₁ : Finset (Tor d L))
    (bwd : Bool) (s₁ s_blk : Fin (numLayers d N)) {R₁ : ℕ} (hR₁ : 2 ≤ R₁)
    (hScale : ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ)))
    (hBlkEq : ∀ ω, JumpFreeRound hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω s_blk →
      blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s_blk ω =
      blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω)
    (hStart_nb : ∀ ω, ∀ v ∈ T₁,
      v ∉ blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀)
        (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω)
    (hExit : ∀ x₀ : Fin d → ℤ,
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        if bwd then exitMassBwd hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s₁ (2 * d * R₁) (redT x₀)
        else exitMass hL bt.hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s₁ (2 * d * R₁) (redT x₀)) ≤
      exitBound)
    (Y_raw : SwCfg d L N bt.hd → Tor d L → ℝ)
    (hY_bd : ∀ ω v, |Y_raw ω v| ≤ 1) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let M_seg := fun ω =>
      if bwd then (extSegMat hL bt.hd hN β P ω s₁ (2 * d * R₁))ᵀ
      else extSegMat hL bt.hd hN β P ω s₁ (2 * d * R₁)
    let E_dir := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      if JumpFreeRound hL bt.hd hN P ω s_blk then
        dirAll (blockedAtLayer hL bt.hd hN P s_blk ω) (Y_raw ω)
      else 0)
    let N_sq := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => normSqT (Y_raw ω))
    let errBad := exitBound + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp))
    (cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (T₁.card : ℝ) * errBad +
      Real.sqrt ((T₁.card : ℝ) ^ 2 * bt.fc.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) * E_dir) +
      bt.fc.C_dual * (T₁.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq) ∧
    (sparseT (3 * (bt.fc.M_sp : ℝ)) T₁ →
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (T₁.card : ℝ) * errBad +
      Real.sqrt (bt.fc.C_dual * (3 * (bt.fc.M_sp : ℝ)) * (T₁.card : ℝ) * A ^ ((1 : ℝ) / 100) * E_dir) +
      bt.fc.C_dual * (T₁.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq) := by
  let hd := bt.hd
  have hK_pos : 0 < 2 * d * R₁ := by positivity
  have hA_nash : bt.A₀_nash ≤ A := (le_max_left _ _).trans hA_all
  have hA_flow : bt.fc.A₀_flow ≤ A := (le_max_right _ _).trans hA_all
  have hA1 : 1 ≤ A := bt.hA₀_all_ge1.trans hA_all
  have hs_pos : 0 < s := by linarith
  intro P M_seg E_dir N_sq errBad
  let m := T₁.card
  let eT : Fin m ≃ T₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe T₁)).symm
  let x : Fin m → (Fin d → ℤ) := fun i => liftT (L := L) 0 (eT i).1
  have hx_red : ∀ i : Fin m, redT (L := L) (x i) = (eT i).1 := fun i => redT_liftT 0 (eT i).1
  have hx_inj : Function.Injective (fun i : Fin m => redT (L := L) (x i)) := by
    intro i j hij; dsimp only at hij; rw [hx_red, hx_red] at hij; exact eT.injective (Subtype.ext hij)
  let B_tor : SwCfg d L N hd → Finset (Tor d L) := fun ω => blockedAtLayer hL hd hN P s_blk ω
  let Y_jf : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    if JumpFreeRound hL hd hN P ω s_blk then Y_raw ω else 0
  let M_box : SwCfg d L N hd → Fin m → Matrix (Tor d L) (Tor d L) ℝ := fun ω i =>
    if bwd then (extSegBox hL hd hN β P ω (x i) A s₁ (2 * d * R₁))ᵀ
    else extSegBox hL hd hN β P ω (x i) A s₁ (2 * d * R₁)
  let Good : SwCfg d L N hd → Fin m → Prop := fun ω i =>
    JumpFreeRound hL hd hN P ω s_blk ∧
    nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω ∧
    regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A
  let sourceMass : SwCfg d L N hd → Fin m → (Fin d → ℤ) → ℝ := fun ω i y =>
    if Good ω i ∧ y ∈ cubeZ (x i) (L / 4 + 2) ∧ rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω then
      M_box ω i (redT (L := L) y) (redT (L := L) (x i))
    else 0
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by linarith
    have hdiv : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  have hA_lt_RL : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith
  have hsrc_reg : ∀ ω i y, sourceMass ω i y ≠ 0 →
      regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A ∧
      rhoZ y (x i) ≤ A ∧ redT (L := L) y ∉ B_tor ω := by
    intro ω i y hne
    unfold sourceMass at hne
    split_ifs at hne with hcond
    · exact ⟨hcond.1.2.2, hcond.2.2.1, hcond.2.2.2⟩
    · exact absurd rfl hne
  have hMbox_nn : ∀ ω i v w, 0 ≤ M_box ω i v w := by
    intro ω i v w; unfold M_box; split_ifs
    · exact extSegBox_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) w v
    · exact extSegBox_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) v w
  have hsrc_bounds : ∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
      (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ bt.fc.C₀_flow * s ^ (-(d : ℝ))) ∧
      (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1 := by
    intro ω i
    have hsupp : Function.support (sourceMass ω i) ⊆ (cubeZ (x i) (L / 4 + 2) : Set (Fin d → ℤ)) := by
      intro y hy; rw [Function.mem_support] at hy; unfold sourceMass at hy
      split_ifs at hy with hcond
      · exact Finset.mem_coe.mpr hcond.2.1
      · exact absurd rfl hy
    refine ⟨(cubeZ (x i) (L / 4 + 2)).finite_toSet.subset hsupp, ?_, ?_⟩
    · intro y; unfold sourceMass; split_ifs with hcond
      · refine ⟨hMbox_nn ω i _ _, ?_⟩
        obtain ⟨⟨hjf, hng, _⟩, _, hyA, hynB⟩ := hcond
        have hx_box : redT (L := L) (x i) ∈ boxT (x i) A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [rhoT_self]; linarith⟩
        have hy_box : redT (L := L) y ∈ boxT (x i) A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rhoT_redT_le_rhoZ y (x i)).trans hyA⟩
        have hyn_end : redT (L := L) y ∉ blockedAtLayer hL hd hN P (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω := by
          rw [← hBlkEq ω hjf]; exact hynB
        have hxn_start : redT (L := L) (x i) ∉ blockedAtLayer hL hd hN P (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω := by
          rw [hx_red]; exact hStart_nb ω _ (eT i).2
        have hpt : M_box ω i (redT (L := L) y) (redT (L := L) (x i)) ≤
            bt.C_pt * ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
          unfold M_box; cases bwd
          · simp only [Bool.false_eq_true, ite_false] at hyn_end hxn_start ⊢
            exact bt.hNash hL hN hβ hN_big s₀ T₀ ω (x i) hA_nash hA_lt_RL hRL_lt s₁ hR₁ hng _ hx_box _ hy_box hxn_start hyn_end
          · simp only [ite_true] at hyn_end hxn_start ⊢
            exact bt.hNash hL hN hβ hN_big s₀ T₀ ω (x i) hA_nash hA_lt_RL hRL_lt s₁ hR₁ hng _ hy_box _ hx_box hyn_end hxn_start
        calc M_box ω i (redT (L := L) y) (redT (L := L) (x i))
            ≤ bt.C_pt * ((R₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := hpt
          _ ≤ bt.C_pt * ((3 : ℝ) ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ))) :=
              mul_le_mul_of_nonneg_left hScale bt.hC_pt.le
          _ = (bt.C_pt * (3 : ℝ) ^ ((d : ℝ) / 2)) * s ^ (-(d : ℝ)) := by ring
          _ ≤ bt.fc.C₀_flow * s ^ (-(d : ℝ)) := by
              rw [bt.hfc_C]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _)
      · exact ⟨le_rfl, mul_nonneg (by linarith [bt.fc.hC₀_flow]) (Real.rpow_nonneg hs_pos.le _)⟩
    · rw [tsum_eq_sum (s := cubeZ (x i) (L / 4 + 2)) (fun y hy => by unfold sourceMass; simp [hy])]
      have hinj_cube : Set.InjOn (redT (L := L)) (cubeZ (x i) (L / 4 + 2) : Set (Fin d → ℤ)) := by
        intro a ha b hb hab
        have ha' : rhoZ a (x i) < (L : ℝ) / 2 :=
          lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp (Finset.mem_coe.mp ha)) hRL_lt
        have hb' : rhoZ b (x i) < (L : ℝ) / 2 :=
          lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp (Finset.mem_coe.mp hb)) hRL_lt
        rw [← liftT_redT (L := L) ha', ← liftT_redT (L := L) hb', hab]
      calc ∑ y ∈ cubeZ (x i) (L / 4 + 2), sourceMass ω i y
          ≤ ∑ y ∈ cubeZ (x i) (L / 4 + 2), M_box ω i (redT (L := L) y) (redT (L := L) (x i)) := by
            apply Finset.sum_le_sum; intro y _
            unfold sourceMass; split_ifs <;> [exact le_rfl; exact hMbox_nn ω i _ _]
        _ = ∑ v ∈ (cubeZ (x i) (L / 4 + 2)).image (redT (L := L)), M_box ω i v (redT (L := L) (x i)) :=
            (Finset.sum_image (f := fun v => M_box ω i v (redT (L := L) (x i))) hinj_cube).symm
        _ ≤ ∑ v : Tor d L, M_box ω i v (redT (L := L) (x i)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v => hMbox_nn ω i v _)
        _ ≤ 1 := by
            unfold M_box; split_ifs
            · exact extSegBox_row_sum_le hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
            · exact extSegBox_col_sum_le hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
  obtain ⟨hRegProb, hPairGen, hPairSp⟩ :=
    bt.hFlow hL hN hβ hq0 hq1 hA_flow hs1 hsA hLA hp0 hp_le s_blk B_tor
      (fun ω => blockedAtLayer_subset_blockedEAt hL hd hN s₀ s_blk T₀ ω)
      (hBoot_all s_blk) x sourceMass hsrc_reg hsrc_bounds Y_jf
  let Λ : SwCfg d L N hd → Fin m → Tor d L → ℝ := fun ω i v =>
    ∑' y : Fin d → ℤ, if redT (L := L) y = v then sourceMass ω i y else 0
  have hΛ_good : ∀ ω i, Good ω i → ∀ v : Tor d L, Λ ω i v = M_box ω i v (redT (L := L) (x i)) := by
    intro ω i hG v
    unfold Λ
    rw [tsum_eq_sum (s := cubeZ (x i) (L / 4 + 2)) (fun y hy => by
      split_ifs <;> [unfold sourceMass; rfl]; simp [hy])]
    by_cases hv_box : v ∈ boxT (x i) A
    · have hv_rho : rhoT v (redT (L := L) (x i)) ≤ A := (Finset.mem_filter.mp hv_box).2
      let y₀ := liftT (L := L) (x i) v
      have hy₀_rho : rhoZ y₀ (x i) ≤ A := by rw [rhoZ_liftT]; exact hv_rho
      have hy₀_cube : y₀ ∈ cubeZ (x i) (L / 4 + 2) := by rw [mem_cubeZ_iff_rhoZ_le]; linarith
      have hy₀_red : redT (L := L) y₀ = v := redT_liftT (x i) v
      rw [Finset.sum_eq_single y₀]
      · simp only [hy₀_red, ite_true]
        unfold sourceMass
        by_cases hvB : v ∈ B_tor ω
        · simp only [hG, hy₀_cube, hy₀_rho, hy₀_red, hvB, not_true_eq_false, and_false, ite_false]
          have hv_end : v ∈ blockedAtLayer hL hd hN P (if bwd then s₁ else cycLayer s₁ (2 * d * R₁)) ω := by
            rw [← hBlkEq ω hG.1]; exact hvB
          have hxn_start : redT (L := L) (x i) ∉ blockedAtLayer hL hd hN P (if bwd then cycLayer s₁ (2 * d * R₁) else s₁) ω := by
            rw [hx_red]; exact hStart_nb ω _ (eT i).2
          symm; unfold M_box; cases bwd
          · simp only [Bool.false_eq_true, ite_false] at hv_end hxn_start ⊢
            have h0 := extSegBox_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω (x i) A s₁ (2 * d * R₁)
              (fun z => if z = redT (L := L) (x i) then (1 : ℝ) else 0)
              (fun z hz => by split_ifs with heq; exact absurd (heq ▸ hz) hxn_start; rfl) v hv_end
            simpa [Matrix.mulVec, dotProduct] using h0
          · simp only [ite_true] at hv_end hxn_start ⊢
            have h0 := extSegBox_transpose_mulVec_zero_on_blocked hL hd hN β s₀ T₀ ω (x i) A s₁ (2 * d * R₁)
              (fun z => if z = redT (L := L) (x i) then (1 : ℝ) else 0)
              (fun z hz => by split_ifs with heq; exact absurd (heq ▸ hz) hxn_start; rfl) v hv_end
            simpa [Matrix.mulVec, dotProduct] using h0
        · simp [hG, hy₀_cube, hy₀_rho, hy₀_red, hvB]
      · intro y hy hne
        have hne_red : redT (L := L) y ≠ v := by
          intro hred; apply hne
          have hy' : rhoZ y (x i) < (L : ℝ) / 2 :=
            lt_of_le_of_lt (mem_cubeZ_iff_rhoZ_le.mp hy) hRL_lt
          rw [← liftT_redT (L := L) hy', hred]
        simp [hne_red]
      · intro h; exact absurd hy₀_cube h
    · have hsum0 : ∑ y ∈ cubeZ (x i) (L / 4 + 2), (if redT (L := L) y = v then sourceMass ω i y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro y _
        split_ifs with hred
        · unfold sourceMass; split_ifs with hcond
          · exfalso; apply hv_box; rw [← hred]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rhoT_redT_le_rhoZ y (x i)).trans hcond.2.2.1⟩
          · rfl
        · rfl
      rw [hsum0]; symm; unfold M_box; split_ifs
      · exact extSegBox_zero_of_not_mem_boxT_right hL hd hN β P ω (x i) A s₁ hK_pos hv_box
      · exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β P ω (x i) A s₁ hK_pos hv_box
  have hpt_decomp : ∀ ω : SwCfg d L N hd,
      ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) ≤
        (∑ i : Fin m, (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1)) +
        |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v| := by
    intro ω
    have hMseg_nn : ∀ v w, 0 ≤ M_seg ω v w := by
      intro v w; unfold M_seg; split_ifs
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).1 w v
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).1 v w
    have hMseg_col : ∀ w, ∑ v : Tor d L, M_seg ω v w = 1 := by
      intro w; unfold M_seg; split_ifs
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).2.1 w
      · exact (extSegMat_doubly_stoch hL hd hN hβ P ω s₁ (2 * d * R₁)).2.2 w
    have hMbox_le : ∀ i v w, M_box ω i v w ≤ M_seg ω v w := by
      intro i v w; unfold M_box M_seg; split_ifs
      · exact extSegBox_le_extSegMat hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) w v
      · exact extSegBox_le_extSegMat hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) v w
    have hvec_eq : ∀ v : Tor d L, (M_seg ω *ᵥ etaT T₁) v = ∑ i : Fin m, M_seg ω v (redT (L := L) (x i)) := by
      intro v; simp only [Matrix.mulVec, dotProduct, etaT]
      rw [← Finset.sum_subset (s₁ := T₁) (Finset.subset_univ _)]
      · symm
        refine Finset.sum_bij (fun i _ => (eT i).1) (fun i _ => (eT i).2)
          (fun a _ b _ h => eT.injective (Subtype.ext h))
          (fun w hw => ⟨eT.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by rw [hx_red, ite_eq_left_iff.mpr (fun h => absurd (eT i).2 h), mul_one])
      · intro w _ hw; simp [hw]
    have hLHS_eq : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) =
        ∑ i : Fin m, ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) * Y_raw ω v := by
      unfold ipT; simp_rw [hvec_eq, Finset.sum_mul]; exact Finset.sum_comm
    have hΛ_sum_eq : ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v =
        ∑ i : Fin m, ∑ v : Tor d L, Λ ω i v * Y_jf ω v := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have hdiff_le : ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω) - ∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v ≤
        ∑ i : Fin m, (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) := by
      rw [hLHS_eq, hΛ_sum_eq, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro i _
      by_cases hG : Good ω i
      · simp only [hG, ite_true]
        have hY_eq : Y_jf ω = Y_raw ω := by simp [Y_jf, hG.1]
        rw [hY_eq, ← Finset.sum_sub_distrib]
        calc ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) * Y_raw ω v - Λ ω i v * Y_raw ω v)
            = ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i))) * Y_raw ω v := by
              apply Finset.sum_congr rfl; intro v _; rw [hΛ_good ω i hG v]; ring
          _ ≤ ∑ v : Tor d L, (M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i))) := by
              apply Finset.sum_le_sum; intro v _
              have hnn : 0 ≤ M_seg ω v (redT (L := L) (x i)) - M_box ω i v (redT (L := L) (x i)) :=
                sub_nonneg.mpr (hMbox_le i v _)
              have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω v)
              nlinarith
          _ = 1 - ∑ v : Tor d L, M_box ω i v (redT (L := L) (x i)) := by
              rw [Finset.sum_sub_distrib, hMseg_col]
          _ ≤ if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
              else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)) := by
              have hsub : ∑ v ∈ boxT (x i) A, M_box ω i v (redT (L := L) (x i)) ≤
                  ∑ v : Tor d L, M_box ω i v (redT (L := L) (x i)) :=
                Finset.sum_le_univ_sum_of_nonneg (fun v => hMbox_nn ω i v _)
              unfold M_box at hsub ⊢; cases bwd <;> simp [exitMass, exitMassBwd] at hsub ⊢ <;> linarith
      · simp only [hG, ite_false]
        have hΛ0 : ∀ v, Λ ω i v = 0 := fun v => by unfold Λ sourceMass; simp [hG]
        simp_rw [hΛ0, zero_mul, Finset.sum_const_zero, sub_zero]
        calc ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) * Y_raw ω v
            ≤ ∑ v : Tor d L, M_seg ω v (redT (L := L) (x i)) := by
              apply Finset.sum_le_sum; intro v _
              have hy1 : Y_raw ω v ≤ 1 := (le_abs_self _).trans (hY_bd ω v)
              nlinarith [hMseg_nn v (redT (L := L) (x i))]
          _ = 1 := hMseg_col _
    linarith [le_abs_self (∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v)]
  have herr_exp : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ∑ i : Fin m, (if Good ω i then
          (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
           else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
        else 1)) ≤ (m : ℝ) * errBad := by
    rw [cfgExp_sum_fin]
    have hEach : ∀ i : Fin m,
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) ≤ errBad := by
      intro i
      have hle_sum : ∀ ω : SwCfg d L N hd,
          (if Good ω i then
            (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
             else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)))
          else 1) ≤
          (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
           else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
          (if ¬ Good ω i then (1 : ℝ) else 0) := by
        intro ω
        have hex_nn : 0 ≤ if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
            else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i)) := by
          split_ifs
          · exact exitMassBwd_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
          · exact exitMass_nonneg hL hd hN hβ P ω (x i) A s₁ (2 * d * R₁) _
        by_cases hG : Good ω i
        · simp only [hG, not_true_eq_false, ite_true, ite_false, add_zero, le_rfl]
        · simp only [hG, not_false_eq_true, ite_false, ite_true]; linarith only [hex_nn]
      have hbad_prob : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ Good ω i) ≤
          11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
            bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
        have hor : ∀ ω, ¬ Good ω i →
            (¬ JumpFreeRound hL hd hN P ω s_blk ∨ ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω) ∨
            ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A := by
          intro ω hng; by_contra h; push Not at h; exact hng ⟨h.1.1, h.1.2, h.2⟩
        have h1 := (cfgProb_mono hβ hN hq0 hq1 hor).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)
        have h2 := cfgProb_or_le hβ hN hq0 hq1
          (fun ω => ¬ JumpFreeRound hL hd hN P ω s_blk)
          (fun ω => ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω)
        have h_jf := cfgProb_not_jumpFreeRound_le hL hd hN hβ hq0 hq1 P s_blk
        have h_ng : cfgProb (L := L) (N := N) (hd := hd) β q
            (fun ω => ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω) ≤
            10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
              bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) :=
          cfgProb_not_nashGood_le bt hL hN hβ hq0 hq1 hA_flow hLA hp0 hp_le hBoot_all s₀ T₀ (x i) s₁ (by omega)
        have h_reg := hRegProb i
        calc cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ Good ω i)
            ≤ cfgProb (L := L) (N := N) (hd := hd) β q
                (fun ω => ¬ JumpFreeRound hL hd hN P ω s_blk ∨ ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω) +
              cfgProb (L := L) (N := N) (hd := hd) β q
                (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A) := h1
          _ ≤ (cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ JumpFreeRound hL hd hN P ω s_blk) +
               cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ nashGood hL hd hN P (x i) A bt.M_nash s₁ R₁ ω)) +
              cfgProb (L := L) (N := N) (hd := hd) β q
                (fun ω => ¬ regSliceZ bt.fc.Mstar (liftBlocked (L := L) (x i) (B_tor ω)) (x i) A) := by
              exact sum_mono_pair h2 le_rfl
          _ ≤ ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
               10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
                 bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp))) +
              (bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
              exact sum_mono_pair (sum_mono_pair h_jf h_ng) h_reg
          _ = _ := by ring
      calc cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => if Good ω i then _ else 1)
          ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
              (if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
               else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
              (if ¬ Good ω i then (1 : ℝ) else 0)) := cfgExp_mono hβ hN hq0 hq1 hle_sum
        _ = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
              if bwd then exitMassBwd hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))
              else exitMass hL hd hN β P ω (x i) A s₁ (2 * d * R₁) (redT (L := L) (x i))) +
            cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ¬ Good ω i) := by
            rw [cfgExp_add, cfgExp_indicator_eq_cfgProb]
        _ ≤ exitBound + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
              bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) + bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
            exact sum_mono_pair (hExit (x i)) hbad_prob
    calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, errBad := Finset.sum_le_sum (fun i _ => hEach i)
      _ = (m : ℝ) * errBad := by simp
  have hDir_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirAll (B_tor ω) (Y_jf ω)) = E_dir := by
    unfold cfgExp E_dir
    apply Finset.sum_congr rfl; intro ω _; congr 1
    by_cases hjf : JumpFreeRound hL hd hN P ω s_blk
    · simp [Y_jf, hjf, B_tor]
    · simp [Y_jf, hjf, dirAll]
  have hNorm_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω)) ≤ N_sq := by
    apply cfgExp_mono hβ hN hq0 hq1; intro ω
    by_cases hjf : JumpFreeRound hL hd hN P ω s_blk
    · simp [Y_jf, hjf]
    · simp only [Y_jf, hjf, ite_false]
      have h0 : normSqT (0 : Tor d L → ℝ) = 0 := by unfold normSqT; simp
      rw [h0]; exact normSqT_nonneg (Y_raw ω)
  have hMain_exp : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω)) ≤
      (m : ℝ) * errBad + cfgExp (L := L) (N := N) (hd := hd) β q
        (fun ω => |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v|) := by
    calc cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (M_seg ω *ᵥ etaT T₁) (Y_raw ω))
        ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            (∑ i : Fin m, if Good ω i then _ else 1) +
            |∑ v : Tor d L, (∑ i : Fin m, Λ ω i v) * Y_jf ω v|) :=
          cfgExp_mono hβ hN hq0 hq1 hpt_decomp
      _ = _ + _ := cfgExp_add _ _ _ _
      _ ≤ (m : ℝ) * errBad + _ := by linarith [herr_exp]
  rw [hDir_eq] at hPairGen hPairSp
  have hsqrt_le : bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_jf ω))) ≤
      bt.fc.C_dual * (m : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt N_sq :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNorm_le)
      (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg m)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
  refine ⟨?_, ?_⟩
  · linarith [hMain_exp, hPairGen, hsqrt_le]
  · intro hspT
    have hsp_fin : ∀ z : Tor d L, ∀ r : ℝ, 0 ≤ r →
        ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card : ℝ) ≤
          3 * (bt.fc.M_sp : ℝ) * (1 + r) ^ ((1 : ℝ) / 100) := by
      intro z r hr
      have hcard_le : (Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L) (x i)) z ≤ r)).card ≤
          (T₁.filter (fun w => rhoT w z ≤ r)).card := by
        refine Finset.card_le_card_of_injOn (fun i => redT (L := L) (x i)) ?_ (fun a _ b _ h => hx_inj h)
        intro i hi
        have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨by dsimp only; rw [hx_red i]; exact (eT i).2, hi'⟩)
      exact (Nat.cast_le.mpr hcard_le).trans (hspT z r hr)
    linarith [hMain_exp, hPairSp hx_inj hsp_fin, hsqrt_le]

end
end TothOCW
