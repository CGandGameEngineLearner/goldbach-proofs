import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureSchur
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.NashDecay
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ConfinedExit
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SliceFlows
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DelayedTail
import Conjectures.EdgePublic.TothPrescribedReturnGraph.FlipEntropy
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoSlicePins
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SinglePathComp
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SinglePathShort
import Conjectures.EdgePublic.TothPrescribedReturnGraph.SinglePathTail
import Conjectures.EdgePublic.TothPrescribedReturnGraph.MultiClockBase
import Conjectures.EdgePublic.TothPrescribedReturnGraph.MultiClockCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWKernelBridge
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RWApproxCoupling
import Conjectures.EdgePublic.TothPrescribedReturnGraph.WalkMGF
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoParticleQuotient
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TwoParticleNash
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceCylinder
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TraceShift
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RealLoc
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RealBadContact
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefWalkBounds
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleBase
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleHitQ
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefSingleSelf
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefPairCase1L
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefPairCase3R
import Conjectures.EdgePublic.TothPrescribedReturnGraph.RefBadContact

open scoped Matrix Classical

private lemma toReal_measure_mono_union {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {E₁ E₂ E₃ : Set Ω} (h12 : E₁ ⊆ E₂) (h23 : E₂ ⊆ E₁ ∪ E₃) :
    |(μ E₁).toReal - (μ E₂).toReal| ≤ (μ E₃).toReal := by
  have hle : (μ E₁).toReal ≤ (μ E₂).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ E₂) (MeasureTheory.measure_mono h12)
  have hup : μ E₂ ≤ μ E₁ + μ E₃ := (MeasureTheory.measure_mono h23).trans (MeasureTheory.measure_union_le E₁ E₃)
  have hupR : (μ E₂).toReal ≤ (μ E₁).toReal + (μ E₃).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top μ E₁,
      MeasureTheory.measure_ne_top μ E₃⟩) hup
    rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ E₁) (MeasureTheory.measure_ne_top μ E₃)] at h
  rw [abs_le]; constructor <;> linarith

private lemma toReal_measure_biUnion_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (S : Finset ι) (E : ι → Set Ω) :
    (μ (⋃ i ∈ S, E i)).toReal ≤ ∑ i ∈ S, (μ (E i)).toReal := by
  have hle : μ (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, μ (E i) := MeasureTheory.measure_biUnion_finset_le S E
  have htop : (∑ i ∈ S, μ (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => MeasureTheory.measure_ne_top μ (E i))
  have hR := ENNReal.toReal_mono htop hle
  rwa [ENNReal.toReal_sum (fun i _ => MeasureTheory.measure_ne_top μ (E i))] at hR

private lemma returnRate_le_of_eq18 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s : Fin (TothPRG.numLayers d N)) (T : Finset (TothPRG.Tor d L)) (hT : T.Nonempty)
    (hEq : TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothPRG.ipT (TothPRG.UextP hL hd hN β q (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s ω *ᵥ TothPRG.etaT T)
          (TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1 (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f) /
        (T.card : ℝ) +
      TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        TothPRG.dirichletTP hL hd hN β q (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s ω
          ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1 (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f -
            TothPRG.etaT T)) /
        (2 * (T.card : ℝ)) ≤
      C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    TothPRG.returnRate hL hd hN β q s T ≤ C₁ * (T.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hD_nn : 0 ≤ TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothPRG.dirichletTP hL hd hN β q (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s ω
        ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1 (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f -
          TothPRG.etaT T)) /
      (2 * (T.card : ℝ)) := by
    apply div_nonneg _ (by positivity)
    apply TothPRG.cfgExp_nonneg hβ hN hq0.le hq1.le; intro ω
    have hsq : TothPRG.normSqT ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f - TothPRG.etaT T) =
        TothPRG.ipT ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1
          (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f - TothPRG.etaT T)
          ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1
            (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f - TothPRG.etaT T) := by
      unfold TothPRG.normSqT TothPRG.ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ TothPRG.normSqT_nonneg _))
      ((TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1
        (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).hD_coercive _)
  have hrate_eq : TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      TothPRG.ipT (TothPRG.UextP hL hd hN β q (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s ω *ᵥ TothPRG.etaT T)
        (TothPRG.mkKilledDataP hL hd hN hβ hq0 hq1 (TothPRG.softPins d L N ∪ TothPRG.testPins s T) s T hT ω).f) /
      (T.card : ℝ) = TothPRG.returnRate hL hd hN β q s T := by
    rw [← TothPRG.card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s T hT]
    exact mul_div_cancel_left₀ _ hTpos.ne'
  linarith only [hEq, hD_nn, hrate_eq]

private lemma redT_injOn_cubeZ {d L R : ℕ} [NeZero L] (h2RL : 2 * R < L) :
    Set.InjOn (TothPRG.redT (d := d) (L := L)) (TothPRG.cubeZ (0 : Fin d → ℤ) R : Set (Fin d → ℤ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, TothPRG.mem_cubeZ_iff_rhoZ_le] at hx hy
  funext i
  have hxi : |(x i : ℝ)| ≤ (R : ℝ) := by
    have := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).mp hx i
    simpa only [Pi.zero_apply, Int.cast_zero, sub_zero, Real.norm_eq_abs] using this
  have hyi : |(y i : ℝ)| ≤ (R : ℝ) := by
    have := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).mp hy i
    simpa only [Pi.zero_apply, Int.cast_zero, sub_zero, Real.norm_eq_abs] using this
  have hxiZ : |x i| ≤ (R : ℤ) := by exact_mod_cast hxi
  have hyiZ : |y i| ≤ (R : ℤ) := by exact_mod_cast hyi
  have hdiffZ : |x i - y i| < (L : ℤ) := by
    have h1 := abs_sub (x i) (y i)
    omega
  have hcast : ((x i - y i : ℤ) : ZMod L) = 0 := by
    have hi := congrFun hxy i; simp only [TothPRG.redT] at hi
    rw [Int.cast_sub, hi, sub_self]
  have hdvd : (L : ℤ) ∣ (x i - y i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  by_contra hne
  have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hleL : (L : ℤ) ≤ |x i - y i| := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hdvd)
  omega

private lemma eq18_proof_irrel {d L N : ℕ} [NeZero L] (hL : Even L) {hd₁ hd₂ : 0 < d} (hN : 0 < N)
    {β q C₁ : ℝ} {hβ₁ hβ₂ hβ₃ hβ₄ : 0 < β} {hq0 : 0 < q} {hq1 : q < 1}
    (P : Finset (TothPRG.VNet d L N)) (s₀ : Fin (TothPRG.numLayers d N))
    (T₀ : Finset (TothPRG.Tor d L)) (hT₀ : T₀.Nonempty)
    (h : TothPRG.cfgExp (L := L) (N := N) (hd := hd₁) β q (fun ω =>
          TothPRG.ipT (TothPRG.UextP hL hd₁ hN β q P s₀ ω *ᵥ TothPRG.etaT T₀)
            (TothPRG.mkKilledDataP hL hd₁ hN hβ₁ hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
         TothPRG.cfgExp (L := L) (N := N) (hd := hd₁) β q (fun ω =>
          TothPRG.dirichletTP hL hd₁ hN β q P s₀ ω
            ((TothPRG.mkKilledDataP hL hd₁ hN hβ₂ hq0 hq1 P s₀ T₀ hT₀ ω).f - TothPRG.etaT T₀)) /
          (2 * (T₀.card : ℝ)) ≤ C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    TothPRG.cfgExp (L := L) (N := N) (hd := hd₂) β q (fun ω =>
      TothPRG.ipT (TothPRG.UextP hL hd₂ hN β q P s₀ ω *ᵥ TothPRG.etaT T₀)
        (TothPRG.mkKilledDataP hL hd₂ hN hβ₃ hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
    TothPRG.cfgExp (L := L) (N := N) (hd := hd₂) β q (fun ω =>
      TothPRG.dirichletTP hL hd₂ hN β q P s₀ ω
        ((TothPRG.mkKilledDataP hL hd₂ hN hβ₄ hq0 hq1 P s₀ T₀ hT₀ ω).f - TothPRG.etaT T₀)) /
      (2 * (T₀.card : ℝ)) ≤ C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
  have e0 : hd₁ = hd₂ := Subsingleton.elim _ _
  have e1 : hβ₁ = hβ₃ := Subsingleton.elim _ _
  have e2 : hβ₂ = hβ₄ := Subsingleton.elim _ _
  cases e0; cases e1; cases e2; exact h

private lemma refMatchMassAt_proof_irrel {d L N r_h : ℕ} [NeZero L]
    (hL : Even L) {hd₁ hd₂ : 0 < d} (hN : 0 < N) (β : ℝ)
    {hr1 : 1 ≤ r_h} {hrN₁ hrN₂ : r_h ≤ N}
    (A₀ : Finset (TothPRG.Tor d L)) (φ₀ : TothPRG.Tor d L → TothPRG.Tor d L) (j : ↥A₀ → ℕ) :
    TothPRG.refMatchMassAt hL hd₁ hN β r_h hr1 hrN₁ A₀ φ₀ j =
      TothPRG.refMatchMassAt hL hd₂ hN β r_h hr1 hrN₂ A₀ φ₀ j := by
  have e1 : hd₁ = hd₂ := Subsingleton.elim _ _
  have e2 : hrN₁ = hrN₂ := Subsingleton.elim _ _
  cases e1; cases e2; rfl

private lemma refBadSum_hrN_irrel {d L N r_h N_ent : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) (β : ℝ)
    {hr1 : 1 ≤ r_h} {hrN₁ hrN₂ : r_h ≤ N} {h2rh : 2 * r_h ≤ N}
    (T₀ A₀ : Finset (TothPRG.Tor d L)) (φ₀ : TothPRG.Tor d L → TothPRG.Tor d L) :
    (∑ j ∈ TothPRG.lapTuples A₀ N_ent,
      ∑ ωL : TothPRG.EdgeCfg d L N hd, ∑ ωR : TothPRG.EdgeCfg d L N hd,
        ∑ B : TothPRG.MidBits d L N r_h A₀ j,
          if TothPRG.MatchEnd hL hd hN r_h hr1 hrN₁ A₀ φ₀ j ωL ωR B ∧
              ¬ TothPRG.GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            TothPRG.edgeMass β ωL * TothPRG.edgeMass β ωR * TothPRG.midBitMass β r_h A₀ j B
          else 0) =
    (∑ j ∈ TothPRG.lapTuples A₀ N_ent,
      ∑ ωL : TothPRG.EdgeCfg d L N hd, ∑ ωR : TothPRG.EdgeCfg d L N hd,
        ∑ B : TothPRG.MidBits d L N r_h A₀ j,
          if TothPRG.MatchEnd hL hd hN r_h hr1 hrN₂ A₀ φ₀ j ωL ωR B ∧
              ¬ TothPRG.GoodSysAt hL hd hN r_h hr1 h2rh T₀ A₀ φ₀ j ωL ωR B then
            TothPRG.edgeMass β ωL * TothPRG.edgeMass β ωR * TothPRG.midBitMass β r_h A₀ j B
          else 0) := by
  have e : hrN₁ = hrN₂ := Subsingleton.elim _ _
  cases e; rfl

/-- Continuous-time seam hitting bound for any nonempty `A' ⊆ T` (`|T| ≤ m`) via `exists_D5_seam_coupling`
with `F = ∅` and `same_slice_new_pins_D5`. -/
private lemma cont_all_hit_bound {d m : ℕ} (hd : 0 < d)
    {β C₁ L₀ : ℝ} (hβ1 : 1 ≤ β) (hC₁ : 0 < C₁)
    (hBootRaw : ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
      L₀ ≤ (L : ℝ) → max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
      ∀ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1), 1 / (L : ℝ) ≤ q →
      ∀ (P : Finset (TothPRG.VNet d L N)) (_hSoft : TothPRG.softPins d L N ⊆ P)
        (s₀ : Fin (TothPRG.numLayers d N)) (T₀ : Finset (TothPRG.Tor d L))
        (_hTest : TothPRG.testPins s₀ T₀ ⊆ P) (hT₀ : T₀.Nonempty),
        TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          TothPRG.ipT (TothPRG.UextP hL hd hN β q P s₀ ω *ᵥ TothPRG.etaT T₀)
            (TothPRG.mkKilledDataP hL hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
        TothPRG.cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          TothPRG.dirichletTP hL hd hN β q P s₀ ω
            ((TothPRG.mkKilledDataP hL hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f - TothPRG.etaT T₀)) /
          (2 * (T₀.card : ℝ)) ≤ C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2))
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ)
    (hbells_ran : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hcount_m : ∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card))
    (hcount_law : ∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (hπdef : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧
          Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
            p.1 < r.1 ∧
            (∀ e, TothPRG.touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
            ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = TothPRG.tipZ e) ∨ (p.2 = TothPRG.tipZ e ∧ r.2 = e.1))) (0, x) (a, y) ∧
          ∀ e, TothPRG.touchesZ e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0)
    (T A' : Finset (Fin d → ℤ)) (hTm : T.card ≤ m) (hAT : A' ⊆ T) (hAne : A'.Nonempty) :
    let orbit := fun ω n (x : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) n x
    let hit := fun ω (T : Finset (Fin d → ℤ)) x y (j : ℕ) =>
      0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
    (μ {ω | ∀ x ∈ A', ∃ y ∈ T, ∃ j, hit ω T x y j}).toReal ≤
      ((max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2) + 1) * β ^ (-((A'.card : ℝ) * ((d : ℝ) / 2))) := by
  intro orbit hit
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let ε : ℝ := β ^ (-((A'.card : ℝ) * ((d : ℝ) / 2)))
  have hε : 0 < ε := Real.rpow_pos_of_pos hβpos _
  obtain ⟨q, L_coup, hq0, hq_le, _, hD5_L⟩ :=
    TothPRG.exists_D5_seam_coupling hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
      π hπdef T A' ∅ hAT (Finset.disjoint_empty_left T) hε (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hq1 : q < 1 := lt_of_le_of_lt hq_le (by norm_num)
  let L_req : ℝ := max (max L_coup L₀) (1 / q)
  let kL : ℕ := max 1 (Nat.ceil L_req)
  let L : ℕ := 2 * kL
  have hLpos : 0 < L := by dsimp only [L, kL]; omega
  have : NeZero L := ⟨hLpos.ne'⟩
  have hLeven : Even L := ⟨kL, by omega⟩
  have hL_ge : L_req ≤ (L : ℝ) :=
    (Nat.le_ceil L_req).trans (Nat.cast_le.mpr (by dsimp only [L, kL]; omega))
  have hLLc : L_coup ≤ (L : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hLL0 : L₀ ≤ (L : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have h1q : 1 / (L : ℝ) ≤ q := by
    have hle : 1 / q ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
    rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]
    linarith [(div_le_iff₀ hq0).mp hle]
  obtain ⟨hTcard, hAcard, hFcard, hAT0, hdisj0, N_coup, _, hD5_N⟩ := hD5_L hLeven hLLc
  let N_req : ℝ := max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d))
  let kN : ℕ := max 1 (Nat.ceil N_req)
  let N : ℕ := 6 * kN
  have hNpos : 0 < N := by dsimp only [N, kN]; omega
  have hN6 : 6 ∣ N := ⟨kN, rfl⟩
  have hN_ge : N_req ≤ (N : ℝ) :=
    (Nat.le_ceil N_req).trans (Nat.cast_le.mpr (by dsimp only [N, kN]; omega))
  have hcoup := hD5_N hNpos ((le_max_left _ _).trans hN_ge)
  have hEq18 := hBootRaw hLeven hNpos hN6 hLL0 ((le_max_right _ _).trans hN_ge) hq0 hq1 h1q
  let T₀ : Finset (TothPRG.Tor d L) := T.image (TothPRG.redT (L := L))
  let A₀ : Finset (TothPRG.Tor d L) := A'.image (TothPRG.redT (L := L))
  let F₀ : Finset (TothPRG.Tor d L) := (∅ : Finset (Fin d → ℤ)).image (TothPRG.redT (L := L))
  have hfin := TothPRG.same_slice_new_pins_D5 hLeven hd hNpos hβpos hq0 hq1 hC₁ hEq18
    m ⟨0, TothPRG.numLayers_pos hd hNpos⟩ T₀ A₀ F₀
    (by rw [hTcard]; exact hTm) hAT0 (hAne.image _) (by rw [hFcard]; simp) hdisj0
  rw [hAcard, hFcard] at hfin
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hfin
  have hsub : {ω : Ω | ∀ x ∈ A', ∃ y ∈ T, ∃ j, hit ω T x y j} ⊆
      {ω : Ω | ∃ j : (Fin d → ℤ) → ℕ, (∀ x ∈ A', ∃ y ∈ T, hit ω T x y (j x)) ∧
        ∀ z ∈ (∅ : Finset (Fin d → ℤ)), ∃ x ∈ A', ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z} := by
    intro ω hω
    let j : (Fin d → ℤ) → ℕ := fun x =>
      if hx : x ∈ A' then Classical.choose (Classical.choose_spec (hω x hx)).2 else 0
    refine ⟨j, fun x hx => ?_, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    refine ⟨Classical.choose (hω x hx), (Classical.choose_spec (hω x hx)).1, ?_⟩
    simpa only [j, hx, dite_true] using Classical.choose_spec (Classical.choose_spec (hω x hx)).2
  have hmono : (μ {ω | ∀ x ∈ A', ∃ y ∈ T, ∃ j, hit ω T x y j}).toReal ≤
      (μ {ω | ∃ j : (Fin d → ℤ) → ℕ, (∀ x ∈ A', ∃ y ∈ T, hit ω T x y (j x)) ∧
        ∀ z ∈ (∅ : Finset (Fin d → ℤ)), ∃ x ∈ A', ∃ n : ℕ, n < j x ∧ π 0 ω (orbit ω n x) = z}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono hsub)
  have hcomb := hmono.trans (hcoup.trans (add_le_add hfin le_rfl))
  exact hcomb.trans_eq (by dsimp only [ε]; ring)

set_option maxHeartbeats 1200000 in
theorem Conjectures.EdgePublic.TothPrescribedReturnGraph : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let s := (d:ℝ)/2
let δ := (s-1)/(4*s*((m:ℝ)+3))
let κ := δ*min 1 (s-1)/8
∀ (T A : Finset X) (φ : X → X),
 T.card = m → A ⊆ T → Set.InjOn φ (A : Set X) → (∀ x ∈ A, φ x ∈ T) →
 |(μ {ω | (∀ x ∈ A, ∃ j, hit ω T x (φ x) j) ∧
  ∀ x ∈ T, x ∉ A → ∀ j : ℕ, 0 < j → orbit ω j x ∉ T}).toReal -
   ∏ x ∈ A, G x (φ x)| ≤ C*β^(-((A.card:ℝ)*s)-κ))) := by
  intro d hd3 m
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨1, 2, zero_lt_one, by norm_num, ?_⟩
    intro β hβ X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
      quiet step π hπm hπdef orbit hit free Dir Ξ _ ν _ N_rw hN0m hNtm hN0 hNmono hNlaw rw_fn G
      s δ κ T A φ hTm hAT _ _
    have hT_emp : T = ∅ := Finset.card_eq_zero.mp hTm
    have hA_emp : A = ∅ := Finset.subset_empty.mp (hT_emp ▸ hAT)
    subst hT_emp; subst hA_emp
    have huniv : {ω : Ω | (∀ x ∈ (∅ : Finset X), ∃ j, hit ω ∅ x (φ x) j) ∧
        ∀ x ∈ (∅ : Finset X), x ∉ (∅ : Finset X) → ∀ j : ℕ, 0 < j → orbit ω j x ∉ (∅ : Finset X)} = Set.univ := by
      ext ω; simp
    rw [huniv, MeasureTheory.measure_univ, ENNReal.toReal_one, Finset.prod_empty, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hd : 0 < d := by omega
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    let s₀ : ℝ := (d : ℝ) / 2
    let δ₀ : ℝ := (s₀ - 1) / (4 * s₀ * ((m : ℝ) + 3))
    let κ₀ : ℝ := δ₀ * min 1 (s₀ - 1) / 8
    have hs_gt1 : 1 < s₀ := by dsimp only [s₀]; linarith
    have hδ_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
    have hδ_le_12 : δ₀ ≤ 1 / 12 := by
      dsimp only [δ₀]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hs_gt1, hmR]
    have hκ_pos : 0 < κ₀ := by
      have : 0 < min (1 : ℝ) (s₀ - 1) := lt_min zero_lt_one (by linarith)
      dsimp only [κ₀]; positivity
    -- Assemble all 7 verified toolkits:
    obtain ⟨bt, B₀, C₁, hB0_ge1, hC₁, hBoot⟩ := TothPRG.torus_bootstrap_and_eq18 hd3
    obtain ⟨A₀_rw, C_rw, hA0rw, hCrw, hRwNash_all⟩ := TothPRG.rwSegBox_pointwise_nash hd3
    obtain ⟨C_D4, hCD4, hFinD4⟩ := TothPRG.finite_torus_D4_bound hd3 m hm1 bt (by positivity : 0 < 2 * C₁) hA0rw hCrw
    obtain ⟨C_tr, hCtr_pos, hProdTrunc⟩ := TothPRG.prod_green_trunc_err hd3 m hm1
    obtain ⟨C_sh, hCsh_pos, hRefShift⟩ := TothPRG.refMatchMass_approx_kernel hd3 m hm1
    obtain ⟨C_real, b_real, hCreal_pos, hbreal_gt1, hRealBad⟩ := TothPRG.real_bad_contact_bound hd3 m hm1 bt hC₁
    obtain ⟨C_ref, A₀_2p, hCref_pos, hA02p_ge1, hRefBad⟩ := TothPRG.ref_bad_contact_bound (m := m) hd3 bt.hd hm1
    let C_seam : ℝ := (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2)
    have hCseam_pos : 0 < C_seam := by dsimp only [C_seam]; positivity
    let C : ℝ := (m : ℝ) * (C_seam + 1) + (C_D4 + 1) * (2 : ℝ) ^ (s₀ - 1) +
      C_tr * (2 : ℝ) ^ (s₀ - 1) + 1 + C_real + C_ref + 2 * C_sh
    let b : ℝ := max (max (max B₀ 100) b_real)
      (max (max (bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)) (((m : ℝ) + 2) ^ (4 / δ₀)))
           (max ((8 : ℝ) ^ (1 / δ₀)) ((8 : ℝ) ^ (1 / (1 - δ₀)))))
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100)
      (((le_max_right B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _))
    refine ⟨C, b, hC_pos, hb_gt1, ?_⟩
    intro β hβ_b X E tip touches Ω _ μ _ bells count hbells_ran hcount_m hcount_law
      quiet step π hπm hπdef orbit hit free Dir Ξ _ ν _ N_rw hN0m hNtm hN0 hNmono hNlaw rw_fn G
      s δ κ T A φ hTm hAT hφ_inj hφT
    have hβ_B0 : B₀ ≤ β := (((le_max_left B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_100 : 100 ≤ β := (((le_max_right B₀ 100).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_b
    have hβ_real : b_real ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ_b
    have hβ1 : 1 ≤ β := by linarith only [hβ_100]
    have hβpos : 0 < β := by linarith only [hβ_100]
    have hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
      have hbp : bt.fc.p₀_sp ^ (-(10 : ℝ) / 9) ≤ β :=
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_b
      have h1 := (Real.rpow_le_rpow_iff_of_neg hβpos
        (Real.rpow_pos_of_pos bt.fc.hp₀_pos _) (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hbp
      rw [← Real.rpow_mul bt.fc.hp₀_pos.le] at h1
      have hexp : (-(10 : ℝ) / 9) * (-(9 : ℝ) / 10) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h1; exact h1
    have hβ_δ_ge8 : 8 ≤ β ^ δ := by
      have h1 : (8 : ℝ) ^ (1 / δ) ≤ β :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_b
      have h2 := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h2
      exact h2
    have hβ_1mδ_ge8 : 8 ≤ β ^ (1 - δ) := by
      have h1 : (8 : ℝ) ^ (1 / (1 - δ)) ≤ β :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_b
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 - δ by linarith only [hδ_le_12])
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
          one_div_mul_cancel (by linarith only [hδ_le_12] : (1 - δ) ≠ 0), Real.rpow_one] at h2
      exact h2
    have hβ_δ4_ge : (m : ℝ) + 2 ≤ β ^ (δ / 4) := by
      have h1 : ((m : ℝ) + 2) ^ (4 / δ) ≤ β :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_b
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ δ / 4)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hexp : (4 / δ) * (δ / 4) = 1 := by
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        field_simp
      rw [hexp, Real.rpow_one] at h2; exact h2
    let N_ent : ℕ := Nat.floor (β ^ (δ / 4))
    have hNent_ge_m : m ≤ N_ent := Nat.le_floor (by linarith only [hβ_δ4_ge])
    have hNent1 : 1 ≤ N_ent := hm1.trans hNent_ge_m
    have hNent_le : (N_ent : ℝ) ≤ β ^ (δ / 4) := Nat.floor_le (by positivity)
    have hNent_lo : β ^ (δ / 4) / 2 ≤ (N_ent : ℝ) := by
      have hlt := Nat.lt_floor_add_one (β ^ (δ / 4))
      have : 2 ≤ β ^ (δ / 4) := by linarith only [hβ_δ4_ge, hmR]
      dsimp only [N_ent]; linarith
    have hNent_rpow : (N_ent : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * β ^ (-κ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hNent_lo (show 1 - s ≤ 0 by linarith only [hs_gt1])
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul hβpos.le,
          show (2 : ℝ) ^ (1 - s) = ((2 : ℝ) ^ (s - 1))⁻¹ by rw [← Real.rpow_neg (by norm_num)]; congr 1; ring,
          div_inv_eq_mul, mul_comm] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 ?_) (by positivity))
      have hκ_le : κ ≤ δ * (s - 1) / 8 := by
        dsimp only [κ]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ_pos.le) (by norm_num)
      have hprod : 0 < δ * (s - 1) := mul_pos hδ_pos (sub_pos.mpr hs_gt1)
      linarith only [hκ_le, hprod]
    obtain ⟨L₀, hL0_100, hBootL⟩ := hBoot hβ1 hβ_B0
    have hκ_le_δ : κ ≤ δ / 8 := by
      dsimp only [κ]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_of_le_one_right hδ_pos.le (min_le_left _ _)
    have hκ_le_s : κ ≤ s := by linarith only [hκ_le_δ, hδ_le_12, hs_gt1]
    -- Helper: for any `x ∈ T \ A`, `P(∀ y ∈ insert x A, hits T) ≤ (C_seam + 1) * β^(-|A|*s - κ)`:
    have hdrop_x : ∀ x ∈ T \ A,
        (μ {ω | ∀ y ∈ insert x A, ∃ z ∈ T, ∃ j, hit ω T y z j}).toReal ≤
          (C_seam + 1) * β ^ (-((A.card : ℝ) * s) - κ) := by
      intro x hx
      have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hsub : insert x A ⊆ T := Finset.insert_subset hxT hAT
      have hcard : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxA
      have hraw := cont_all_hit_bound (L₀ := L₀) bt.hd hβ1 hC₁
        (by
          intro L N _ hL hN hN6 hLL0 hNge q hq0 hq1 h1q
          exact (hBootL hL hN hN6 hLL0 hNge hq0 hq1 h1q).2.1)
        Ω μ bells hbells_ran hcount_m hcount_law π hπdef T (insert x A) (le_of_eq hTm) hsub
        (Finset.insert_nonempty x A)
      rw [hcard, Nat.cast_add, Nat.cast_one] at hraw
      refine hraw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 ?_) (by positivity))
      dsimp only [s] at hκ_le_s ⊢
      linarith only [hκ_le_s]
    -- Step 1: Drop `∀ x ∈ T, x ∉ A → ∀ j > 0, orbit ω j x ∉ T`!
    let E_full : Set Ω := {ω | (∀ x ∈ A, ∃ j, hit ω T x (φ x) j) ∧
      ∀ x ∈ T, x ∉ A → ∀ j : ℕ, 0 < j → orbit ω j x ∉ T}
    let E_hit : Set Ω := {ω | ∀ x ∈ A, ∃ j, hit ω T x (φ x) j}
    have hstep_drop : |(μ E_full).toReal - (μ E_hit).toReal| ≤
        (m : ℝ) * (C_seam + 1) * β ^ (-((A.card : ℝ) * s) - κ) := by
      have h12 : E_full ⊆ E_hit := fun _ h => h.1
      have h23 : E_hit ⊆ E_full ∪ ⋃ x ∈ T \ A, {ω | ∀ y ∈ insert x A, ∃ z ∈ T, ∃ j, hit ω T y z j} := by
        intro ω hω
        by_cases hrest : ∀ x ∈ T, x ∉ A → ∀ j : ℕ, 0 < j → orbit ω j x ∉ T
        · exact Or.inl ⟨hω, hrest⟩
        · right; push Not at hrest
          obtain ⟨x₀, hx0T, hx0A, j₁, hj1_pos, hj1_mem⟩ := hrest
          refine Set.mem_iUnion₂.mpr ⟨x₀, Finset.mem_sdiff.mpr ⟨hx0T, hx0A⟩, ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with hy0 | hyA
          · subst y
            have hex : ∃ j : ℕ, 0 < j ∧ orbit ω j x₀ ∈ T := ⟨j₁, hj1_pos, hj1_mem⟩
            let j₀ := Nat.find hex
            obtain ⟨hj0_pos, hj0_mem⟩ := Nat.find_spec hex
            refine ⟨orbit ω j₀ x₀, hj0_mem, j₀, hj0_pos, rfl, fun k hk0 hklt hmem => ?_⟩
            have hle := Nat.find_min' hex ⟨hk0, hmem⟩
            change j₀ ≤ k at hle; omega
          · obtain ⟨j, hj⟩ := hω y hyA
            exact ⟨φ y, hφT y hyA, j, hj⟩
      refine (toReal_measure_mono_union μ h12 h23).trans ((toReal_measure_biUnion_le μ (T \ A) _).trans ?_)
      refine (Finset.sum_le_sum hdrop_x).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((T \ A).card : ℝ) ≤ (m : ℝ) := by
        have : (T \ A).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
        rw [hTm] at this; exact_mod_cast this
      exact (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring)
    -- Handle `A = ∅` immediately:
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hEhit_univ : E_hit = Set.univ := by ext ω; simp [E_hit]
      rw [hEhit_univ, MeasureTheory.measure_univ, ENNReal.toReal_one] at hstep_drop
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, neg_zero] at hstep_drop ⊢
      refine hstep_drop.trans ?_
      have hCle : (m : ℝ) * (C_seam + 1) ≤ C := by dsimp only [C]; linarith [show 0 ≤ (C_D4 + 1) * (2 : ℝ) ^ (s₀ - 1) +
        C_tr * (2 : ℝ) ^ (s₀ - 1) + 1 + C_real + C_ref + 2 * C_sh by positivity]
      exact mul_le_mul_of_nonneg_right hCle (Real.rpow_nonneg hβpos.le _)
    · -- Now `A.Nonempty`!
      have hAm : A.card ≤ m := by rw [← hTm]; exact Finset.card_le_card hAT
      let E_trunc : Set Ω := {ω | ∃ j : ↥A → ℕ, j ∈ TothPRG.lapTuples A N_ent ∧ ∀ a : ↥A, hit ω T a.1 (φ a.1) (j a)}
      -- Step 2: Truncate total lap count `∑ x ∈ A, j x ≤ N_ent` via `(D4)`:
      have hstep_D4 : |(μ E_hit).toReal - (μ E_trunc).toReal| ≤
          (C_D4 + 1) * (2 : ℝ) ^ (s - 1) * β ^ (-((A.card : ℝ) * s) - κ) := by
        have h12 : E_trunc ⊆ E_hit := by
          intro ω ⟨j, _, hj⟩ x hx; exact ⟨j ⟨x, hx⟩, hj ⟨x, hx⟩⟩
        let E_tail : Set Ω := {ω | ∃ j : X → ℕ, (∀ x ∈ A, ∃ y ∈ T, hit ω T x y (j x)) ∧ N_ent < ∑ x ∈ A, j x}
        have h23 : E_hit ⊆ E_trunc ∪ E_tail := by
          intro ω hω
          let jsub : ↥A → ℕ := fun a => Classical.choose (hω a.1 a.2)
          have hjsub : ∀ a : ↥A, hit ω T a.1 (φ a.1) (jsub a) := fun a => Classical.choose_spec (hω a.1 a.2)
          by_cases hsum : ∑ a : ↥A, jsub a ≤ N_ent
          · left; refine ⟨jsub, TothPRG.mem_lapTuples.mpr ⟨fun a => ⟨(hjsub a).1, ?_⟩, hsum⟩, hjsub⟩
            exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hsum
          · right
            let jext : X → ℕ := fun x => if hx : x ∈ A then jsub ⟨x, hx⟩ else 0
            refine ⟨jext, fun x hx => ⟨φ x, hφT x hx, by simpa only [jext, hx, dite_true] using hjsub ⟨x, hx⟩⟩, ?_⟩
            have hseq : ∑ x ∈ A, jext x = ∑ a : ↥A, jsub a := by
              rw [← Finset.sum_coe_sort A]; apply Finset.sum_congr rfl; intro a _; simp [jext, a.2]
            rw [hseq]; omega
        rw [abs_sub_comm]
        refine (toReal_measure_mono_union μ h12 h23).trans ?_
        -- Bound `(μ E_tail).toReal ≤ (C_D4 + 1) * β^(-|A|*s) * N_ent^(1-s)` via `exists_D4_coupling` + `finite_torus_D4_bound`:
        let ε₁ : ℝ := β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)
        have hε₁ : 0 < ε₁ := by
          have : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr hNent1
          dsimp only [ε₁]; positivity
        let q_max_D4 : ℝ := min (1 / 2) (β ^ (-(2 * (d : ℝ))))
        have hqmax0 : 0 < q_max_D4 := lt_min (by norm_num) (Real.rpow_pos_of_pos hβpos _)
        have hqmax1 : q_max_D4 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        obtain ⟨q, L_coup, hq0, hq_max, _, hD4_L⟩ :=
          TothPRG.exists_D4_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
            π hπdef T A hAT N_ent hε₁ hqmax0 hqmax1
        have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
        have hq_le : q ≤ β ^ (-(2 * (d : ℝ))) := hq_max.trans (min_le_right _ _)
        let C_A_big : ℝ := max (max bt.A₀_all A₀_rw) bt.C_prop
        let L_req : ℝ := max (max L_coup L₀)
          (max (max (1 / q) (β ^ (2 * d) / q)) (100 * (((N_ent ^ 2 : ℕ) : ℝ) * (C_A_big * β) + 1)))
        let kL : ℕ := max 1 (Nat.ceil L_req)
        let L : ℕ := 2 * kL
        have hLpos : 0 < L := by dsimp only [L, kL]; omega
        have : NeZero L := ⟨hLpos.ne'⟩
        have hLeven : Even L := ⟨kL, by omega⟩
        have hL_ge : L_req ≤ (L : ℝ) :=
          (Nat.le_ceil L_req).trans (Nat.cast_le.mpr (by dsimp only [L, kL]; omega))
        have h1q : 1 / (L : ℝ) ≤ q := by
          have hle : 1 / q ≤ (L : ℝ) := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge
          rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]; linarith [(div_le_iff₀ hq0).mp hle]
        obtain ⟨hTcard, hAcard, hAT0, N_coup, _, hD4_N⟩ :=
          hD4_L hLeven (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
        let N_req : ℝ := max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)))
        let kN : ℕ := max 1 (Nat.ceil N_req)
        let N : ℕ := 6 * kN
        have hNpos : 0 < N := by dsimp only [N, kN]; omega
        have hN6 : 6 ∣ N := ⟨kN, rfl⟩
        have hN_ge : N_req ≤ (N : ℝ) :=
          (Nat.le_ceil N_req).trans (Nat.cast_le.mpr (by dsimp only [N, kN]; omega))
        have hcoup := hD4_N hNpos ((le_max_left _ _).trans hN_ge)
        have hN_ge2d : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ (2 * d)) ≤ (N : ℝ) :=
          (le_max_right _ _).trans hN_ge
        have hN_ged : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
          max_le ((le_max_left _ _).trans hN_ge2d)
            ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 (by omega)) (by positivity)).trans
              ((le_max_right _ _).trans hN_ge2d))
        obtain ⟨hBoot_all, hEq18, hBlk1⟩ :=
          hBootL hLeven hNpos hN6 (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge) hN_ged hq0 hq1 h1q
        let T₀ : Finset (TothPRG.Tor d L) := T.image (TothPRG.redT (L := L))
        let A₀ : Finset (TothPRG.Tor d L) := A.image (TothPRG.redT (L := L))
        have hAne0 : A₀.Nonempty := hAne.image _
        have hTne0 : T₀.Nonempty := hAne0.mono hAT0
        have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge2d
        have hRwNash : ∀ (ω : TothPRG.SwCfg d L N bt.hd) (x₀ : Fin d → ℤ) {A_r : ℝ}, A₀_rw ≤ A_r →
            ∀ {R_lift : ℕ}, A_r + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
            ∀ (s_start : Fin (TothPRG.numLayers d N)) {R : ℕ}, 2 ≤ R →
            ∀ x ∈ TothPRG.boxT x₀ A_r, ∀ y ∈ TothPRG.boxT x₀ A_r,
              TothPRG.extSegBox hLeven bt.hd hNpos β Finset.univ ω x₀ A_r s_start (2 * d * R) y x ≤
                C_rw * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) :=
          fun ω x₀ _ hA _ hRA hRL s_start _ hR x hx y hy =>
            hRwNash_all hLeven hNpos hβpos hN_big ω x₀ hA hRA hRL s_start hR x hx y hy
        have hBlk1' : ∀ (s' : Fin (TothPRG.numLayers d N)) (x : TothPRG.Tor d L),
            TothPRG.cfgProb (L := L) (N := N) (hd := bt.hd) β q
              (fun ω => x ∈ TothPRG.blockedEAt hLeven bt.hd hNpos s' ω) ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) :=
          fun s' x => (hBlk1 s' x).trans (mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (Real.rpow_nonneg hβpos.le _))
        have hRet2' : ∀ (s' : Fin (TothPRG.numLayers d N)) (T' : Finset (TothPRG.Tor d L)),
            T'.Nonempty → T'.card ≤ 2 →
            TothPRG.returnRate hLeven bt.hd hNpos β q s' T' ≤ (2 * C₁) * β ^ (-(d : ℝ) / 2) := by
          intro s' T' hT'ne hT'2
          have h1 := returnRate_le_of_eq18 hLeven bt.hd hNpos hβpos hq0 hq1 s' T' hT'ne
            (eq18_proof_irrel (hd₁ := bt.hd) (hd₂ := bt.hd)
              (hβ₁ := lt_of_lt_of_le zero_lt_one hβ1) (hβ₂ := lt_of_lt_of_le zero_lt_one hβ1)
              (hβ₃ := hβpos) (hβ₄ := hβpos) hLeven hNpos _ s' T' hT'ne
              (hEq18 (TothPRG.softPins d L N ∪ TothPRG.testPins s' T') Finset.subset_union_left s' T'
                Finset.subset_union_right hT'ne))
          have hT'R : (T'.card : ℝ) ≤ 2 := by exact_mod_cast hT'2
          exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC₁, hT'R]) (Real.rpow_nonneg hβpos.le _))
        have hEq18_2 := (eq18_proof_irrel (hd₁ := bt.hd) (hd₂ := bt.hd)
          (hβ₁ := lt_of_lt_of_le zero_lt_one hβ1) (hβ₂ := lt_of_lt_of_le zero_lt_one hβ1)
          (hβ₃ := lt_of_lt_of_le zero_lt_one hβ1) (hβ₄ := lt_of_lt_of_le zero_lt_one hβ1)
          hLeven hNpos _ ⟨0, TothPRG.numLayers_pos bt.hd hNpos⟩ T₀ hTne0
          (hEq18 (TothPRG.softPins d L N ∪ TothPRG.testPins ⟨0, TothPRG.numLayers_pos bt.hd hNpos⟩ T₀)
            Finset.subset_union_left ⟨0, TothPRG.numLayers_pos bt.hd hNpos⟩ T₀ Finset.subset_union_right hTne0)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C₁ ≤ 2 * C₁ by linarith only [hC₁]) (Nat.cast_nonneg T₀.card))
            (Real.rpow_nonneg hβpos.le _))
        have hfin := hFinD4 hLeven hNpos hN6 hβ1 hq0 hq1 hq_le hN_ge2d hp_le
          (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge)
          hRwNash hBoot_all hBlk1' hRet2' T₀ A₀ hTne0 (by rw [hTcard, hTm]) hAT0 hAne0 hEq18_2
          N_ent hNent_ge_m hNent_le ((le_max_right _ _).trans (le_max_right _ _) |>.trans hL_ge)
        rw [hAcard] at hfin
        have hD4_le : (μ E_tail).toReal ≤ (C_D4 + 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
          have h1 := hcoup.trans (add_le_add hfin le_rfl)
          exact h1.trans_eq (by dsimp only [ε₁]; ring)
        refine hD4_le.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hNent_rpow
          (mul_nonneg (show 0 ≤ C_D4 + 1 by positivity) (Real.rpow_nonneg hβpos.le (-((A.card : ℝ) * s))))
        refine hmul.trans_eq ?_
        rw [show -((A.card : ℝ) * s) - κ = -((A.card : ℝ) * s) + -κ by ring, Real.rpow_add hβpos]; ring
      -- Step 3: Green-kernel product truncation error:
      have hG_eq : ∀ x y : X, G x y = ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j) := by
        intro x y; dsimp only [G]
        congr 1; funext i
        exact TothPRG.rw_prob_eq_kernel Ξ ν N_rw hNtm hN0 hNlaw x y (by positivity)
      have hstep_Gtrunc : |(∏ x ∈ A, G x (φ x)) -
            ∑ j ∈ TothPRG.lapTuples A N_ent,
              ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
          C_tr * (2 : ℝ) ^ (s - 1) * β ^ (-((A.card : ℝ) * s) - κ) := by
        have hprod_G : ∏ x ∈ A, G x (φ x) =
            ∏ x ∈ A, ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => φ x j - x j) :=
          Finset.prod_congr rfl (fun x _ => hG_eq x (φ x))
        rw [hprod_G]
        obtain ⟨hnn, hle⟩ := hProdTrunc hβ1 A φ hAne hAm N_ent hNent_ge_m
        rw [abs_of_nonneg hnn]
        refine hle.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hNent_rpow
          (mul_nonneg hCtr_pos.le (Real.rpow_nonneg hβpos.le (-((A.card : ℝ) * s))))
        refine hmul.trans_eq ?_
        rw [show -((A.card : ℝ) * s) - κ = -((A.card : ℝ) * s) + -κ by ring, Real.rpow_add hβpos]; ring
      -- Step 4: Main coupling + cylinder + real bad + ref bad + end-piece shift!
      have hstep_main : |(μ E_trunc).toReal -
            ∑ j ∈ TothPRG.lapTuples A N_ent,
              ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
          (1 + C_real + C_ref + 2 * C_sh) * β ^ (-((A.card : ℝ) * s) - κ) := by
        let ε : ℝ := β ^ (-((A.card : ℝ) * s) - κ)
        have hε : 0 < ε := Real.rpow_pos_of_pos hβpos _
        let q_max : ℝ := min (1 / 2) (β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)))
        have hqmax0 : 0 < q_max := lt_min (by norm_num) (Real.rpow_pos_of_pos hβpos _)
        have hqmax1 : q_max < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        obtain ⟨q, L_coup, R_box, hq0, hq_max, _, hT_box, hLc_ge, hCoupL⟩ :=
          TothPRG.two_sided_E_phi_coupling bt.hd hβpos Ω μ bells hbells_ran hcount_m hcount_law
            π hπdef T A hAT φ hφT N_ent hε hqmax0 hqmax1
        have hq1 : q < 1 := lt_of_le_of_lt hq_max hqmax1
        have hq_le : q ≤ β ^ (-(((m + 7 : ℕ) * d + 4 : ℕ) : ℝ)) := hq_max.trans (min_le_right _ _)
        -- Choose `R_disp : ℕ`:
        let M_lap : ℝ := max 1 (((TothPRG.lapTuples A N_ent).card : ℝ) * (m : ℝ))
        have hMlap_ge1 : 1 ≤ M_lap := le_max_left _ _
        have hMlap_pos : 0 < M_lap := lt_of_lt_of_le zero_lt_one hMlap_ge1
        let R_disp_req : ℝ := max (5 * (d : ℝ) * β) (4 * (d : ℝ) * β + Real.log (max 1 (8 * M_lap / ε)))
        let R_disp : ℕ := Nat.ceil R_disp_req
        have hRdisp_ge : R_disp_req ≤ (R_disp : ℝ) := Nat.le_ceil R_disp_req
        have hRdisp_5 : 5 * (d : ℝ) * β ≤ (R_disp : ℝ) := (le_max_left _ _).trans hRdisp_ge
        have hRdisp_err : ((TothPRG.lapTuples A N_ent).card : ℝ) *
            (2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) ≤ ε / 4 := by
          have hlog_le : Real.log (max 1 (8 * M_lap / ε)) ≤ (R_disp : ℝ) - 4 * (d : ℝ) * β := by
            have h1 := (le_max_right _ _).trans hRdisp_ge; linarith only [h1]
          have hexp_le : Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β)) ≤ ε / (8 * M_lap) := by
            have h1 := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
            rw [Real.exp_neg (Real.log _), Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h1
            have h2 : (max 1 (8 * M_lap / ε))⁻¹ ≤ (8 * M_lap / ε)⁻¹ :=
              inv_anti₀ (by positivity) (le_max_right _ _)
            rw [inv_div] at h2; exact h1.trans h2
          have hcm_le : ((TothPRG.lapTuples A N_ent).card : ℝ) * (m : ℝ) ≤ M_lap := le_max_right _ _
          have h1 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 2 * (((TothPRG.lapTuples A N_ent).card : ℝ) * (m : ℝ)) by positivity)
          have h2 : 2 * (((TothPRG.lapTuples A N_ent).card : ℝ) * (m : ℝ)) * (ε / (8 * M_lap)) ≤ ε / 4 := by
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcm_le (by norm_num : (0 : ℝ) ≤ 2))
              (show 0 ≤ ε / (8 * M_lap) by positivity)
            refine h3.trans_eq ?_; field_simp [hMlap_pos.ne']; ring
          linarith only [h1, h2]
        -- Choose `err_target` and EVEN `L : ℕ`:
        let err_target : ℝ := min (((N_ent : ℝ) * β) ^ (-s) / 2) (ε / (8 * M_lap))
        have herr_t_pos : 0 < err_target := lt_min (by positivity) (by positivity)
        let L_tail_req : ℝ := 4 * Real.sqrt ((N_ent : ℝ) * β) *
          max 1 (Real.log (max 1 (4 * (d : ℝ) * Real.exp 1 / err_target)))
        let L_2p_req : ℝ := (4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) + 1 : ℕ)
        let L_req : ℝ := max (max (max L_coup L₀) (max (1 / q) (β ^ d / q)))
          (max (max (100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1)) L_2p_req)
               (max ((2 * (2 * R_box + 2 * R_disp) + 4 : ℕ) : ℝ) L_tail_req))
        let kL : ℕ := max 2 (Nat.ceil L_req)
        let L : ℕ := 2 * kL
        have hLpos : 0 < L := by dsimp only [L, kL]; omega
        have hL4 : 4 ≤ L := by dsimp only [L, kL]; omega
        have : NeZero L := ⟨hLpos.ne'⟩
        have hLeven : Even L := ⟨kL, by omega⟩
        have hL_ge : L_req ≤ (L : ℝ) :=
          (Nat.le_ceil L_req).trans (Nat.cast_le.mpr (by dsimp only [L, kL]; omega))
        have hLLc : L_coup ≤ (L : ℝ) := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge
        have hLL0 : L₀ ≤ (L : ℝ) := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge
        have h1q : 1 / (L : ℝ) ≤ q := by
          have hle : 1 / q ≤ (L : ℝ) := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_ge
          rw [div_le_iff₀ (Nat.cast_pos.mpr hLpos)]
          have h2 := (div_le_iff₀ hq0).mp hle
          linarith only [h2]
        have hLq : β ^ d / q ≤ (L : ℝ) := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_ge
        have hLA2 : 100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_ge
        have hL_2p : 4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) < L := by
          have h1 : L_2p_req ≤ (L : ℝ) :=
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_ge
          have h2 : 4 * (max (Nat.ceil A₀_2p) (2 * Nat.ceil (5 * (d : ℝ) * β)) + 5) + 1 ≤ L := by
            exact Nat.cast_le.mp h1
          omega
        have hL_disp : 2 * (2 * R_box + 2 * R_disp) ≤ L := by
          have h1 : ((2 * (2 * R_box + 2 * R_disp) + 4 : ℕ) : ℝ) ≤ (L : ℝ) :=
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
          have h2 : 2 * (2 * R_box + 2 * R_disp) + 4 ≤ L := by exact_mod_cast h1
          omega
        have hRL_box : 2 * R_box < L := by
          have h1 : ((2 * (2 * R_box + 2 * R_disp) + 4 : ℕ) : ℝ) ≤ (L : ℝ) :=
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
          have h2 : 2 * (2 * R_box + 2 * R_disp) + 4 ≤ L := by exact_mod_cast h1
          omega
        have hL_tail_full : L_tail_req ≤ (L : ℝ) :=
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
        have hL_tail : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ (L : ℝ) := by
          have h1 : 4 * Real.sqrt ((N_ent : ℝ) * β) ≤ L_tail_req := by
            dsimp only [L_tail_req]
            exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
          exact h1.trans hL_tail_full
        have herr_L : (d : ℝ) * (4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) ≤ err_target := by
          have hsq_pos : 0 < 4 * Real.sqrt ((N_ent : ℝ) * β) := by
            have : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr hNent1; positivity
          have hlog_le : Real.log (max 1 (4 * (d : ℝ) * Real.exp 1 / err_target)) ≤
              (L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)) := by
            rw [le_div_iff₀ hsq_pos, mul_comm]
            exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hsq_pos.le).trans hL_tail_full
          have hexp_le : Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))) ≤
              err_target / (4 * (d : ℝ) * Real.exp 1) := by
            rw [neg_div]
            have h1 := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
            rw [Real.exp_neg (Real.log _), Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h1
            have h2 : (max 1 (4 * (d : ℝ) * Real.exp 1 / err_target))⁻¹ ≤
                (4 * (d : ℝ) * Real.exp 1 / err_target)⁻¹ :=
              inv_anti₀ (by positivity) (le_max_right _ _)
            rw [inv_div] at h2; exact h1.trans h2
          have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ 4 * (d : ℝ) * Real.exp 1 by positivity)
          refine (le_of_eq (by ring)).trans (hmul.trans_eq ?_)
          field_simp [show (4 * (d : ℝ) * Real.exp 1) ≠ 0 by positivity]
        -- Get `N_coup` from `two_sided_E_phi_coupling` and choose `N` divisible by `6`:
        obtain ⟨N_coup, _, hCoupN⟩ := hCoupL hLeven hLLc
        let N_req : ℝ := max (max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)))
          (max (max (16 * (d : ℝ) * β ^ 3) (8 * Real.sqrt (2 * β ^ (1 - δ)) * β))
               (max (4 * β ^ δ) (8 * (d : ℝ) * (N_ent : ℝ) * β ^ 2 / err_target)))
        let kN : ℕ := max 1 (Nat.ceil N_req)
        let N : ℕ := 6 * kN
        have hNpos : 0 < N := by dsimp only [N, kN]; omega
        have hN6 : 6 ∣ N := ⟨kN, rfl⟩
        have hN_ge : N_req ≤ (N : ℝ) :=
          (Nat.le_ceil N_req).trans (Nat.cast_le.mpr (by dsimp only [N, kN]; omega))
        have hN_boot : max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge
        have hN_cub : 16 * (d : ℝ) * β ^ 3 ≤ (N : ℝ) :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge
        have hN_sqrt2 : 8 * Real.sqrt (2 * β ^ (1 - δ)) * β ≤ (N : ℝ) :=
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN_ge
        have hN_4δ : 4 * β ^ δ ≤ (N : ℝ) :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
        have herr_N : (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ))) ≤ err_target := by
          have h1 : 8 * (d : ℝ) * (N_ent : ℝ) * β ^ 2 / err_target ≤ (N : ℝ) :=
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN_ge
          have h2 := (div_le_iff₀ herr_t_pos).mp h1
          have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
          rw [show (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ))) =
              8 * (d : ℝ) * (N_ent : ℝ) * β ^ 2 / (N : ℝ) by ring, div_le_iff₀ hNposR]
          linarith only [h2]
        let err_RW : ℝ := (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ)) +
          4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β))))
        have herr_RW_le : err_RW ≤ 2 * err_target := by
          have hexp : err_RW = (d : ℝ) * (8 * (N_ent : ℝ) * β * (β / (N : ℝ))) +
              (d : ℝ) * (4 * Real.exp 1 * Real.exp (-(L : ℝ) / (4 * Real.sqrt ((N_ent : ℝ) * β)))) := by
            dsimp only [err_RW]; ring
          linarith only [hexp, herr_N, herr_L]
        have herr_RW_s : err_RW ≤ ((N_ent : ℝ) * β) ^ (-s) :=
          herr_RW_le.trans (by
            have h1 := min_le_left (((N_ent : ℝ) * β) ^ (-s) / 2) (ε / (8 * M_lap))
            linarith only [h1])
        have herr_RW_eps : ((TothPRG.lapTuples A N_ent).card : ℝ) * ((m : ℝ) * err_RW) ≤ ε / 4 := by
          have h1 : err_RW ≤ ε / (4 * M_lap) :=
            herr_RW_le.trans (by
              have h2 := min_le_right (((N_ent : ℝ) * β) ^ (-s) / 2) (ε / (8 * M_lap))
              refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
              field_simp [hMlap_pos.ne']
              norm_num)
          have hcm_le : ((TothPRG.lapTuples A N_ent).card : ℝ) * (m : ℝ) ≤ M_lap := le_max_right _ _
          have h2 := mul_le_mul hcm_le h1 (by dsimp only [err_RW]; positivity) hMlap_pos.le
          refine (le_of_eq (by ring)).trans (h2.trans_eq ?_)
          field_simp [hMlap_pos.ne']
        -- Choose `r_h := ⌊N * β^(-δ)⌋₊` and verify `h = r_h * (β / N) ∈ [β^(1-δ)/2, 2*β^(1-δ)]`:
        let r_h : ℕ := Nat.floor ((N : ℝ) * β ^ (-δ))
        have hNβ_ge4 : 4 ≤ (N : ℝ) * β ^ (-δ) := by
          have h1 := mul_le_mul_of_nonneg_right hN_4δ (Real.rpow_nonneg hβpos.le (-δ))
          rw [mul_assoc, ← Real.rpow_add hβpos, add_neg_cancel, Real.rpow_zero, mul_one] at h1
          exact h1
        have hr2 : 2 ≤ r_h := le_trans (by norm_num) (Nat.le_floor hNβ_ge4)
        have hr1 : 1 ≤ r_h := by omega
        have h4rh : 4 * r_h ≤ N := by
          have h1 : (r_h : ℝ) ≤ (N : ℝ) * β ^ (-δ) := Nat.floor_le (by positivity)
          have h2 : β ^ (-δ) ≤ 1 / 8 := by
            rw [Real.rpow_neg hβpos.le, one_div]
            exact inv_anti₀ (by norm_num) hβ_δ_ge8
          have h3 : 4 * (r_h : ℝ) ≤ (N : ℝ) := by
            have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
            linarith only [h1, h4]
          exact_mod_cast h3
        let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
        have hβ_sub : β ^ (1 - δ) = β * β ^ (-δ) := by
          rw [sub_eq_add_neg, Real.rpow_add hβpos, Real.rpow_one]
        have hh_lo : β ^ (1 - δ) / 2 ≤ h := by
          have hlt := Nat.lt_floor_add_one ((N : ℝ) * β ^ (-δ))
          have hhalf : (N : ℝ) * β ^ (-δ) / 2 ≤ (r_h : ℝ) := by dsimp only [r_h]; linarith only [hlt, hNβ_ge4]
          have hmul := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ β / (N : ℝ) by positivity)
          refine le_trans ?_ hmul
          have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hβ_sub]
          apply le_of_eq
          field_simp [hNne]
        have hh_hi : h ≤ 2 * β ^ (1 - δ) := by
          have h1 : (r_h : ℝ) ≤ (N : ℝ) * β ^ (-δ) := Nat.floor_le (by positivity)
          have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ β / (N : ℝ) by positivity)
          have heq : (N : ℝ) * β ^ (-δ) * (β / (N : ℝ)) = β ^ (1 - δ) := by
            have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hβ_sub]
            field_simp [hNne]
          rw [heq] at hmul
          have hrp := Real.rpow_nonneg hβpos.le (1 - δ)
          dsimp only [h]; linarith only [hmul, hrp]
        have hh1 : 1 ≤ h := by linarith only [hh_lo, hβ_1mδ_ge8]
        have hN_sqrt : 8 * Real.sqrt h * β ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_hi) (by norm_num)) hβpos.le).trans hN_sqrt2
        -- Torus sets `T₀, A₀` and maps `φ₀_T, φ₀_A` (agree on `A₀` by injectivity of `redT` on `cubeZ 0 R_box`):
        let T₀ : Finset (TothPRG.Tor d L) := T.image (TothPRG.redT (L := L))
        let A₀ : Finset (TothPRG.Tor d L) := A.image (TothPRG.redT (L := L))
        let φ₀_T : TothPRG.Tor d L → TothPRG.Tor d L := fun u =>
          if hx : ∃ x ∈ T, TothPRG.redT (L := L) x = u then TothPRG.redT (L := L) (φ (Classical.choose hx)) else u
        let φ₀_A : TothPRG.Tor d L → TothPRG.Tor d L := fun u =>
          if hx : ∃ x ∈ A, TothPRG.redT (L := L) x = u then TothPRG.redT (L := L) (φ (Classical.choose hx)) else u
        have hinj_cube := redT_injOn_cubeZ (d := d) (L := L) (R := R_box) hRL_box
        have hAcard0 : A₀.card = A.card :=
          Finset.card_image_of_injOn (hinj_cube.mono (fun x hx => hT_box x (hAT hx)))
        have hTcard0 : T₀.card = T.card :=
          Finset.card_image_of_injOn (hinj_cube.mono (fun x hx => hT_box x hx))
        have hAT0 : A₀ ⊆ T₀ := Finset.image_subset_image hAT
        have hφ_eval : ∀ x ∈ A, φ₀_A (TothPRG.redT (L := L) x) = TothPRG.redT (L := L) (φ x) ∧
            φ₀_T (TothPRG.redT (L := L) x) = TothPRG.redT (L := L) (φ x) := by
          intro x hx
          constructor
          · have hex : ∃ y ∈ A, TothPRG.redT (L := L) y = TothPRG.redT (L := L) x := ⟨x, hx, rfl⟩
            dsimp only [φ₀_A]; simp only [hex, dite_true]
            have hch := Classical.choose_spec hex
            rw [hinj_cube (hT_box _ (hAT hch.1)) (hT_box _ (hAT hx)) hch.2]
          · have hex : ∃ y ∈ T, TothPRG.redT (L := L) y = TothPRG.redT (L := L) x := ⟨x, hAT hx, rfl⟩
            dsimp only [φ₀_T]; simp only [hex, dite_true]
            have hch := Classical.choose_spec hex
            rw [hinj_cube (hT_box _ hch.1) (hT_box _ (hAT hx)) hch.2]
        have hφ₀_eq : ∀ u ∈ A₀, φ₀_T u = φ₀_A u := by
          intro u hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          rw [(hφ_eval x hx).1, (hφ_eval x hx).2]
        have hφ₀T : ∀ u ∈ A₀, φ₀_A u ∈ T₀ := by
          intro u hu; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          rw [(hφ_eval x hx).1]; exact Finset.mem_image_of_mem _ (hφT x hx)
        have hφ₀_inj : Set.InjOn φ₀_A (A₀ : Set (TothPRG.Tor d L)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
          rw [(hφ_eval x₁ hx₁).1, (hφ_eval x₂ hx₂).1] at heq
          have hφeq : φ x₁ = φ x₂ := hinj_cube (hT_box _ (hφT x₁ hx₁)) (hT_box _ (hφT x₂ hx₂)) heq
          rw [hφ_inj hx₁ hx₂ hφeq]
        -- 4a: Coupling error `≤ ε / 2`:
        have h4a : |(μ E_trunc).toReal - TothPRG.edgeProb (L := L) (N := N) (hd := bt.hd) β
              (TothPRG.torusPrescribedTrunc hLeven bt.hd T₀ A₀ φ₀_A N_ent)| ≤ ε / 2 := by
          have hc := hCoupN hNpos ((le_max_left _ _).trans (le_max_left _ _) |>.trans hN_ge)
          have hpred_eq : TothPRG.torusPrescribedTrunc (N := N) hLeven bt.hd T₀ A₀ φ₀_T N_ent =
              TothPRG.torusPrescribedTrunc hLeven bt.hd T₀ A₀ φ₀_A N_ent := by
            funext ωe; apply propext
            unfold TothPRG.torusPrescribedTrunc
            exact exists_congr (fun j => and_congr_right (fun _ => forall_congr' (fun a => by rw [hφ₀_eq a.1 a.2])))
          rw [← hpred_eq]
          exact hc
        -- 4b: Cylinder + real bad + ref bad `≤ (C_real + C_ref) * β^(-|A|*s - κ)`:
        obtain ⟨hBoot_all, hEq18, _⟩ := hBootL hLeven hNpos hN6 hLL0 hN_boot hq0 hq1 h1q
        have hrN : r_h ≤ N := by omega
        have h2rh : 2 * r_h ≤ N := by omega
        have hreal := hRealBad hLeven hNpos hN6 hβ_real hβpos hh_lo hh_hi hq0 hq1 hq_le hN_boot hN_cub hp_le
          hLA2 hLq hBoot_all (fun P hS s₀' T₀' hT' hTne' =>
            eq18_proof_irrel (hd₁ := bt.hd) (hd₂ := bt.hd)
              (hβ₁ := lt_of_lt_of_le zero_lt_one hβ1) (hβ₂ := lt_of_lt_of_le zero_lt_one hβ1)
              (hβ₃ := hβpos) (hβ₄ := hβpos) hLeven hNpos P s₀' T₀' hTne'
              (hEq18 P hS s₀' T₀' hT' hTne')) hr1 h2rh rfl hNent1 hNent_le T₀ A₀ φ₀_A
          (by rw [hTcard0, hTm]) hAT0 (hAne.image _) hφ₀T
        have href := hRefBad (by linarith only [hβ_100]) hLeven hL4 hNpos hNent1 hr1 hr2 hrN h2rh h4rh hL_2p
          ((le_max_left _ _).trans hN_boot) hL_tail herr_RW_s hh_lo hh_hi hNent_le
          (by rw [hTcard0, hTm]) hAT0 hφ₀_inj
        rw [hAcard0] at hreal href
        have hcyl := TothPRG.abs_torusPrescribedTrunc_sub_refMatchMass_le hLeven bt.hd hNpos hβpos hr1 h2rh
          T₀ A₀ φ₀_A hφ₀T N_ent
        have hcyl_rew : (∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 (by omega) A₀ φ₀_A j) =
            ∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 hrN A₀ φ₀_A j :=
          Finset.sum_congr rfl fun j _ => refMatchMassAt_proof_irrel hLeven hNpos β A₀ φ₀_A j
        rw [hcyl_rew, refBadSum_hrN_irrel (hrN₂ := hrN)] at hcyl
        have h4b : |TothPRG.edgeProb (L := L) (N := N) (hd := bt.hd) β
              (TothPRG.torusPrescribedTrunc hLeven bt.hd T₀ A₀ φ₀_A N_ent) -
            ∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 hrN A₀ φ₀_A j| ≤
            (C_real + C_ref) * β ^ (-((A.card : ℝ) * s) - κ) :=
          hcyl.trans ((add_le_add hreal href).trans_eq (by ring))
        -- 4c: End-piece shift approximation `≤ 2 * C_sh * β^(-|A|*s - κ) + ε / 2`:
        have hshift := hRefShift hβ1 A φ hAne hAm N_ent R_box R_disp
          (fun x hx => hT_box x (hAT hx)) (fun x hx => hT_box _ (hφT x hx)) hRdisp_5
          hLeven hL4 hNpos hRL_box hL_disp hL_tail r_h hr1 h4rh hh1 hN_sqrt
        dsimp only at hshift
        have hshift_rew : (∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven (by omega) hNpos β r_h hr1 (by omega) A₀ φ₀_A j) =
            ∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 hrN A₀ φ₀_A j :=
          Finset.sum_congr rfl fun j _ => refMatchMassAt_proof_irrel hLeven hNpos β A₀ φ₀_A j
        rw [hshift_rew] at hshift
        have hsqrt_hβ : Real.sqrt (h / β) ≤ 2 * β ^ (-κ) := by
          have h1 : h / β ≤ 2 * β ^ (-δ) := by
            have hd1 := div_le_div_of_nonneg_right hh_hi hβpos.le
            refine hd1.trans_eq ?_
            rw [hβ_sub]
            field_simp [hβpos.ne']
          have h2 : Real.sqrt (h / β) ≤ Real.sqrt 2 * β ^ (-δ / 2) := by
            have := Real.sqrt_le_sqrt h1
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (β ^ (-δ)), ← Real.rpow_mul hβpos.le] at this
            simpa only [show -δ * (1 / 2 : ℝ) = -δ / 2 by ring] using this
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hκ_le_d2 : κ ≤ δ / 2 := by linarith only [hκ_le_δ, hδ_pos]
          have hpow := Real.rpow_le_rpow_of_exponent_le hβ1 (show -δ / 2 ≤ -κ by linarith only [hκ_le_d2])
          exact h2.trans (mul_le_mul hsq2 hpow (Real.rpow_nonneg hβpos.le _) (by norm_num))
        have hsh_main : C_sh * β ^ (-((A.card : ℝ) * s)) * Real.sqrt (h / β) ≤
            2 * C_sh * β ^ (-((A.card : ℝ) * s) - κ) := by
          have h1 := mul_le_mul_of_nonneg_left hsqrt_hβ (mul_nonneg hCsh_pos.le (Real.rpow_nonneg hβpos.le (-((A.card : ℝ) * s))))
          refine h1.trans_eq ?_
          rw [show -((A.card : ℝ) * s) - κ = -((A.card : ℝ) * s) + -κ by ring, Real.rpow_add hβpos]; ring
        have hsh_err : ((TothPRG.lapTuples A N_ent).card : ℝ) *
            ((m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) ≤ ε / 2 := by
          have hexp : ((TothPRG.lapTuples A N_ent).card : ℝ) *
              ((m : ℝ) * err_RW + 2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) =
              ((TothPRG.lapTuples A N_ent).card : ℝ) * ((m : ℝ) * err_RW) +
              ((TothPRG.lapTuples A N_ent).card : ℝ) * (2 * (m : ℝ) * Real.exp (-((R_disp : ℝ) - 4 * (d : ℝ) * β))) := by ring
          linarith only [hexp, herr_RW_eps, hRdisp_err]
        have h4c : |∑ j ∈ TothPRG.lapTuples A₀ N_ent,
              TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 hrN A₀ φ₀_A j -
            ∑ j ∈ TothPRG.lapTuples A N_ent,
              ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)| ≤
            2 * C_sh * β ^ (-((A.card : ℝ) * s) - κ) + ε / 2 :=
          hshift.trans (add_le_add hsh_main hsh_err)
        -- Combine 4a + 4b + 4c via triangle inequality:
        have htri1 := abs_sub_le (μ E_trunc).toReal
          (TothPRG.edgeProb (L := L) (N := N) (hd := bt.hd) β (TothPRG.torusPrescribedTrunc hLeven bt.hd T₀ A₀ φ₀_A N_ent))
          (∑ j ∈ TothPRG.lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i))
        have htri2 := abs_sub_le
          (TothPRG.edgeProb (L := L) (N := N) (hd := bt.hd) β (TothPRG.torusPrescribedTrunc hLeven bt.hd T₀ A₀ φ₀_A N_ent))
          (∑ j ∈ TothPRG.lapTuples A₀ N_ent, TothPRG.refMatchMassAt hLeven bt.hd hNpos β r_h hr1 hrN A₀ φ₀_A j)
          (∑ j ∈ TothPRG.lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i))
        dsimp only [ε] at h4a h4c
        linarith only [htri1, htri2, h4a, h4b, h4c]
      -- Combine Steps 1, 2, 4, 3 into final inequality!
      have ht1 := abs_sub_le (μ E_full).toReal (μ E_hit).toReal (∏ x ∈ A, G x (φ x))
      have ht2 := abs_sub_le (μ E_hit).toReal (μ E_trunc).toReal (∏ x ∈ A, G x (φ x))
      have ht3 := abs_sub_le (μ E_trunc).toReal
        (∑ j ∈ TothPRG.lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i))
        (∏ x ∈ A, G x (φ x))
      rw [abs_sub_comm (∑ j ∈ TothPRG.lapTuples A N_ent, _) (∏ x ∈ A, G x (φ x))] at ht3
      dsimp only [C, s₀]
      linarith only [ht1, ht2, ht3, hstep_drop, hstep_D4, hstep_main, hstep_Gtrunc]
