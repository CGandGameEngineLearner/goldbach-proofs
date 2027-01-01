import Mathlib
import Conjectures.EdgePublic.TothWeightedMultipleArcs.AsymptoticAssembly

open Finset MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothBridgeContactMeasures
open TothWeightedMultipleArcs.EditReduction
open TothWeightedMultipleArcs.MultiArcBound
open TothWeightedMultipleArcs.TimeSplitLaw
open TothWeightedMultipleArcs.TimeSplitRewire
open TothWeightedMultipleArcs.LocalBoxCoupling
open TothWeightedMultipleArcs.AsymptoticAssembly
open scoped BigOperators Classical

set_option maxHeartbeats 800000 in
theorem Conjectures.EdgePublic.TothWeightedMultipleArcs : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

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
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let same := fun ω x y => ∃ m n : ℕ, orbit ω m x = orbit ω n y
let D := X
let H := E
let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
∀ T : ℕ → ℝ, (∀ l, 0 < T l) → Filter.Tendsto T Filter.atTop (nhds β) →
∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ T l ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (T l)) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let endp := fun l w =>
 ((List.range (N l w)).map (fun i => step l (e l w i))).reverse.prod
let shift := fun l (z : X l) (x : D) => fun i => z i + (x i : ZMod (l+3))
∀ (j r h : ℕ) (a : Fin j → D), Function.Injective a →
∀ (b : Fin r → H) (Y : (Fin r → ℚ → ℕ) → ℝ), Measurable Y →
 (∃ M : ℝ, ∀ p, |Y p| ≤ M) → ((∀ l, T l = β) ∨ (∀ p, Y p = 1)) →
∀ u : ∀ l, X l → ℝ, (∀ l z, 0 ≤ u l z) → (∀ l, ∑ z, u l z = 1) →
 (∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ z, u l z < ε) →
let localY := fun l w (z : X l) =>
 Y (fun i q => num l w (shift l z (b i).1,(b i).2) (Set.Ioc 0 (q:ℝ)))
let infY := fun ω => Y (fun i q => count (b i) 0 (q:ℝ) ω)
let blocks := fun ω => Finset.univ.image (fun i : Fin j =>
 Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
let lhs := fun l w (I : Fin j → Finset (X l)) =>
 ∑ z, if ∀ i, shift l z (a i) ∈ I i then u l z * localY l w z else 0
let rhs := fun l (I : Fin j → Finset (X l)) =>
 ∫ ω, (if ∀ i, free ω (a i) then infY ω *
  ∏ G ∈ blocks ω, ((Finset.univ.filter (fun x : X l => ∀ i ∈ G, x ∈ I i)).card : ℝ) /
   (η*(V l:ℝ)) else 0) ∂μ
let err := fun l w => sSup {v : ℝ | ∃ σ : Equiv.Perm (X l),
 (Finset.univ.filter (fun x => σ x ≠ endp l w x)).card ≤ h ∧
 ∃ I : Fin j → Finset (X l),
 (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
   I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
 v = |lhs l w I - rhs l I|}
Filter.Tendsto (fun l => ∫ w, (err l w)^2 ∂ρ) Filter.atTop (nhds 0))) := by
  intro d hd
  have hd0 : 0 < d := by omega
  obtain ⟨b_0, hb0_ge, hWP_all⟩ := exists_window_params_spec hd
  obtain ⟨b_q30, hbq1, hQ30_all⟩ := Conjectures.EdgePublic.TothIntermediateArcExclusion d hd
  have hb0_gt1 : 1 < b_0 := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨max b_0 b_q30 + 1, by linarith [le_max_right b_0 b_q30], ?_⟩
  intro β hβ
  have hb0_lt : b_0 < β := lt_of_le_of_lt (le_max_left b_0 b_q30) (by linarith)
  have hbq_lt : b_q30 < β := lt_of_le_of_lt (le_max_right b_0 b_q30) (by linarith)
  have hβ_pos : 0 < β := by linarith
  obtain ⟨C_p, c_lam_lo, N_p, hCp, _, _, hWP⟩ := hWP_all (M := β + 1) (by linarith)
  obtain ⟨C_30, A_30, δ_30, hC30, hA30, hδ30, hδ30_4, hQ30_raw⟩ := hQ30_all (β + 1) (by linarith)
  have hQ30 : ∀ a' : ℝ, b_q30 ≤ a' → a' ≤ β + 1 → ∀ (l n m : ℕ), 1 ≤ n → n ≤ m → m ≤ TorusModel.V d l →
      let u := (CycleWindowQ14.Z_fn (n : ℝ)) ^ (2 - (d : ℝ)) + (m : ℝ) / (TorusModel.V d l : ℝ)
      u < δ_30 → ∀ x y : TorusModel.X d l,
        TorusModel.avg d l a' (fun σ =>
          if ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ (σ : TorusModel.X d l → TorusModel.X d l)^[k] x = y ∧
            ∀ t' : ℕ, 0 < t' → t' < k → (σ : TorusModel.X d l → TorusModel.X d l)^[t'] x ≠ y
          then (1 : ℝ) else 0) ≤ C_30 * (Real.log (Real.log (1 / u))) ^ A_30 / Real.log (1 / u) :=
    fun a' ha1 ha2 => hQ30_raw a' ha1 ha2
  intro X₀ E₀ tip touches Ω mΩ μ hμ bells count hBells_rng hCount_meas hPoiss_μ
    quiet stepInf π hπ_meas hπ_ae_all orbit free η same D H X E V stepT
    T hT_pos hT_lim W0 mW0 ρ hρ N e t num hOrd hMeas hPoiss endp shift
    j r h a ha_inj b Y hY_meas hY_bd_ex hCase u hu_nn hu_sum hu_diff
    localY infY blocks lhs rhs err
  have hπ_ae := hπ_ae_all β hβ_pos.le le_rfl
  have hCount_meas' : ∀ (ed : LatE d) (s t' : ℝ),
      Measurable (fun ω => ((bells ed ω).filter (fun u => s < u ∧ u ≤ t')).card) := fun ed s t' => by
    convert hCount_meas ed s t' using 1
  have hPoiss_μ' : ∀ (n : ℕ) (edge : Fin n → LatE d) (a' b' : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a' i ∧ a' i < b' i ∧ b' i ≤ β) →
      (∀ i m, i ≠ m → edge i = edge m → b' i ≤ a' m ∨ b' m ≤ a' i) →
      (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a' i < u ∧ u ≤ b' i)).card = k i}).toReal =
      ∏ i, (Real.exp (-(b' i - a' i)) * (b' i - a' i) ^ k i / (Nat.factorial (k i) : ℝ)) := fun n edge a' b' k h1 h2 => by
    convert hPoiss_μ n edge a' b' k h1 h2 using 3
  have hMeas' : ∀ l (u : TorusModel.E d l) (A : Set ℝ), MeasurableSet A →
      Measurable (fun w => ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card) := fun l u A hA => by
    convert hMeas l u A hA using 1
  have hPoiss' : ∀ l (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (T l)) →
      (∀ i m, i ≠ m → u i = u m → Disjoint (A i) (A m)) →
      (ρ {w | ∀ i, ((Finset.range (N l w)).filter (fun m => e l w m = u i ∧ t l w m ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
        Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ) := fun l n u A k h1 h2 => by
    convert hPoiss l n u A k h1 h2 using 3
  obtain ⟨⟨hη_lo, hη_hi⟩, _⟩ := cutMass_L2_tendsto_zero_and_eta_bounds hd hβ_pos hb0_lt hbq_lt hCp hWP
    hC30 hA30 hδ30 hδ30_4 hQ30 μ bells hBells_rng hCount_meas' hPoiss_μ' π hπ_meas hπ_ae
    T hT_pos hT_lim ρ N e t hOrd hMeas' hPoiss'
  rcases hY_bd_ex with ⟨M₀, hY_bd⟩
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hY_leM : ∀ p, |Y p| ≤ M := fun p => (hY_bd p).trans (le_max_left _ _)
  let Y_pos : (Fin r → ℚ → ℕ) → ℝ := fun p => max (Y p) 0
  let Y_neg : (Fin r → ℚ → ℕ) → ℝ := fun p => max (-Y p) 0
  have hY_pos_m : Measurable Y_pos := hY_meas.max measurable_const
  have hY_neg_m : Measurable Y_neg := hY_meas.neg.max measurable_const
  have hY_pos_nn : ∀ p, 0 ≤ Y_pos p := fun p => le_max_right _ _
  have hY_neg_nn : ∀ p, 0 ≤ Y_neg p := fun p => le_max_right _ _
  have hY_pos_le : ∀ p, Y_pos p ≤ M := fun p => max_le ((le_abs_self _).trans (hY_leM p)) hM_pos.le
  have hY_neg_le : ∀ p, Y_neg p ≤ M := fun p => max_le ((neg_le_abs _).trans (hY_leM p)) hM_pos.le
  have hCase_pos : ((∀ l, T l = β) ∨ (∀ p, Y_pos p = 1)) ∨ (∀ p, Y_pos p = 0) := by
    rcases hCase with hT_eq | hY1
    · exact Or.inl (Or.inl hT_eq)
    · exact Or.inl (Or.inr fun p => by simp [Y_pos, hY1 p])
  have hCase_neg : ((∀ l, T l = β) ∨ (∀ p, Y_neg p = 1)) ∨ (∀ p, Y_neg p = 0) := by
    rcases hCase with hT_eq | hY1
    · exact Or.inl (Or.inl hT_eq)
    · exact Or.inr fun p => by simp [Y_neg, hY1 p]
  let localY_pos : (l : ℕ) → W0 → TorusModel.X d l → ℝ := fun l w z =>
    Y_pos (fun i q => ((Finset.range (N l w)).filter (fun k => e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card)
  let localY_neg : (l : ℕ) → W0 → TorusModel.X d l → ℝ := fun l w z =>
    Y_neg (fun i q => ((Finset.range (N l w)).filter (fun k => e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card)
  let blocks' := fun ω => Finset.univ.image (fun i : Fin j =>
    Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)))
  let μ_pos : FinPart j → ℝ := fun Pt =>
    ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then
      Y_pos (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) else 0) ∂μ
  let μ_neg : FinPart j → ℝ := fun Pt =>
    ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then
      Y_neg (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) else 0) ∂μ
  have hlim_pos : Filter.Tendsto (fun l => ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
      (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 ∂ρ) Filter.atTop (nhds 0) :=
    nonneg_multiArcDev_L2_tendsto_zero hd hβ_pos hb0_lt hbq_lt hCp hWP
      hC30 hA30 hδ30 hδ30_4 hQ30 μ bells hBells_rng hCount_meas' hPoiss_μ' π hπ_meas hπ_ae
      T hT_pos hT_lim ρ N e t hOrd hMeas' hPoiss' a ha_inj b Y_pos hY_pos_m hM_pos
      hY_pos_nn hY_pos_le hCase_pos u hu_nn hu_sum hu_diff
  have hlim_neg : Filter.Tendsto (fun l => ∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
      (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2 ∂ρ) Filter.atTop (nhds 0) :=
    nonneg_multiArcDev_L2_tendsto_zero hd hβ_pos hb0_lt hbq_lt hCp hWP
      hC30 hA30 hδ30 hδ30_4 hQ30 μ bells hBells_rng hCount_meas' hPoiss_μ' π hπ_meas hπ_ae
      T hT_pos hT_lim ρ N e t hOrd hMeas' hPoiss' a ha_inj b Y_neg hY_neg_m hM_pos
      hY_neg_nn hY_neg_le hCase_neg u hu_nn hu_sum hu_diff
  -- Bound `∑ |μ_pos Pt| ≤ M` and `∑ |μ_neg Pt| ≤ M`:
  have hμ_sum_bound : ∀ (F : (Fin r → ℚ → ℕ) → ℝ), Measurable F → (∀ p, 0 ≤ F p) → (∀ p, F p ≤ M) →
      ∑ Pt : FinPart j, |∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then
        F (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) else 0) ∂μ| ≤ M := by
    intro F hFm hFnn hFle
    let infF := fun ω => F (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card)
    have hnn_int : ∀ Pt : FinPart j,
        0 ≤ ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) ∂μ := fun Pt =>
      integral_nonneg fun ω => by split_ifs; exact hFnn _; exact le_rfl
    have habs_eq : ∀ Pt : FinPart j,
        |∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) ∂μ| =
        ∫ ω, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) ∂μ :=
      fun Pt => abs_of_nonneg (hnn_int Pt)
    dsimp only [infF] at habs_eq
    simp_rw [habs_eq]
    have hiter_m : ∀ (m : ℕ) (x : LatV d), Measurable (fun ω => (π β ω : LatV d → LatV d)^[m] x) := by
      intro m; induction m with
      | zero => intro _; exact measurable_const
      | succ m ih =>
        intro x; haveI : MeasurableSingletonClass (LatV d) := inferInstance
        intro s _
        have hpre : (fun ω => (π β ω : LatV d → LatV d)^[m + 1] x) ⁻¹' s =
            ⋃ y : LatV d, {ω | (π β ω : LatV d → LatV d)^[m] x = y} ∩ {ω | π β ω y ∈ s} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Function.iterate_succ_apply']
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, hy, hs⟩ => hy ▸ hs⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun y =>
          (ih x (measurableSet_singleton y)).inter (hπ_meas β y MeasurableSet.of_discrete)
    have hsame_m : ∀ i₁ i₂ : Fin j, MeasurableSet {ω | same ω (a i₁) (a i₂)} := fun i₁ i₂ => by
      have heq : {ω | same ω (a i₁) (a i₂)} =
          ⋃ m : ℕ, ⋃ n : ℕ, ⋃ y : LatV d,
            {ω | (π β ω : LatV d → LatV d)^[m] (a i₁) = y} ∩ {ω | (π β ω : LatV d → LatV d)^[n] (a i₂) = y} := by
        ext ω; simp only [same, orbit, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, _, rfl, h.symm⟩, fun ⟨m, n, _, h1, h2⟩ => ⟨m, n, h1.trans h2.symm⟩⟩
      rw [heq]
      exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun y =>
        (hiter_m m (a i₁) (measurableSet_singleton y)).inter (hiter_m n (a i₂) (measurableSet_singleton y))
    have hset_m : ∀ Pt : FinPart j, MeasurableSet {ω | (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val} := fun Pt => by
      have h1 : MeasurableSet {ω | ∀ i : Fin j, free ω (a i)} := by
        have : {ω | ∀ i : Fin j, free ω (a i)} =
            ⋂ i : Fin j, ⋂ k : {k : ℕ // 0 < k}, {ω | (π β ω : LatV d → LatV d)^[k.1] (a i) ≠ a i} := by
          ext ω; simp [free, orbit]
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
          (hiter_m k.1 (a i) (measurableSet_singleton (a i))).compl
      have h2 : MeasurableSet {ω | blocks' ω = Pt.val} := by
        have heq : {ω | blocks' ω = Pt.val} =
            ⋂ i₁ : Fin j, ⋂ i₂ : Fin j,
              if ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B then {ω | same ω (a i₁) (a i₂)}
              else {ω | same ω (a i₁) (a i₂)}ᶜ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          have hsame_refl : ∀ i : Fin j, same ω (a i) (a i) := fun i => ⟨0, 0, rfl⟩
          have hsame_symm : ∀ {i₁ i₂ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₁) :=
            fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
          have hsame_trans : ∀ {i₁ i₂ i₃ : Fin j}, same ω (a i₁) (a i₂) → same ω (a i₂) (a i₃) → same ω (a i₁) (a i₃) := by
            rintro i₁ i₂ i₃ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩
            refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
            dsimp only [orbit] at h1 h2 ⊢
            rw [add_comm m₁ m₂, Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
              Function.iterate_add_apply, h2, ← Function.iterate_add_apply]
          constructor
          · intro hEq i₁ i₂
            by_cases hB : ∃ B ∈ Pt.val, i₁ ∈ B ∧ i₂ ∈ B
            · rw [ite_eq_left hB]
              rcases hB with ⟨B, hB, hi₁, hi₂⟩; rw [← hEq] at hB
              rcases Finset.mem_image.mp hB with ⟨i₀, _, rfl⟩
              exact hsame_trans (hsame_symm (Finset.mem_filter.mp hi₁).2) (Finset.mem_filter.mp hi₂).2
            · rw [ite_eq_right hB]; intro hs; apply hB
              refine ⟨Finset.univ.filter (fun k : Fin j => same ω (a i₁) (a k)),
                hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₁),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_refl i₁⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
          · intro h; ext B; simp only [blocks', Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              obtain ⟨B₀, ⟨hB₀, hiB₀⟩, _⟩ := Pt.property.2 i
              have hBeq : Finset.univ.filter (fun k : Fin j => same ω (a i) (a k)) = B₀ := by
                ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hik := h i k
                by_cases hB : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
                · rw [ite_eq_left hB] at hik; rcases hB with ⟨B', hB', hi', hk'⟩
                  exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB₀, hiB₀⟩) ▸ hk')
                · rw [ite_eq_right hB] at hik; exact iff_of_false hik fun hk0 => hB ⟨B₀, hB₀, hiB₀, hk0⟩
              rwa [hBeq]
            · intro hB; obtain ⟨i, hi⟩ := Pt.property.1 B hB; refine ⟨i, ?_⟩
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hik := h i k
              by_cases hB' : ∃ B' ∈ Pt.val, i ∈ B' ∧ k ∈ B'
              · rw [ite_eq_left hB'] at hik; rcases hB' with ⟨B', hB', hi', hk'⟩
                exact iff_of_true hik (((Pt.property.2 i).unique ⟨hB', hi'⟩ ⟨hB, hi⟩) ▸ hk')
              · rw [ite_eq_right hB'] at hik; exact iff_of_false hik fun hk => hB' ⟨B, hB, hi, hk⟩
        rw [heq]
        exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => by
          split_ifs; exact hsame_m i₁ i₂; exact (hsame_m i₁ i₂).compl
      exact h1.inter h2
    have hinfF_m : Measurable infF :=
      hFm.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => hCount_meas' (b i) 0 (q : ℝ))
    have hint_Pt : ∀ Pt : FinPart j,
        Integrable (fun ω => if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) μ := fun Pt =>
      Integrable.of_bound (Measurable.ite (hset_m Pt) hinfF_m measurable_const).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω => by
          split_ifs
          · rw [Real.norm_of_nonneg (hFnn _)]; exact hFle _
          · rw [norm_zero]; exact hM_pos.le)
    rw [← integral_finset_sum _ fun Pt _ => hint_Pt Pt]
    calc ∫ ω, ∑ Pt : FinPart j, (if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) ∂μ
        ≤ ∫ _ω, M ∂μ := integral_mono (integrable_finset_sum _ fun Pt _ => hint_Pt Pt) (integrable_const M) (fun ω => by
          by_cases hex : ∃ Pt₀ : FinPart j, blocks' ω = Pt₀.val
          · rcases hex with ⟨Pt₀, hPt₀⟩
            rw [Finset.sum_eq_single Pt₀]
            · split_ifs; exact hFle _; exact hM_pos.le
            · intro Pt _ hne; exact ite_eq_right fun h => hne (Subtype.ext (h.2.symm.trans hPt₀))
            · intro h; exact absurd (Finset.mem_univ Pt₀) h
          · have h0 : (∑ Pt : FinPart j, if (∀ i : Fin j, free ω (a i)) ∧ blocks' ω = Pt.val then infF ω else 0) = 0 :=
              Finset.sum_eq_zero fun Pt _ => ite_eq_right fun h => hex ⟨Pt, h.2⟩
            linarith)
      _ = M := by rw [integral_const, probReal_univ, one_smul]
  have hμ_pos_sum : ∑ Pt : FinPart j, |μ_pos Pt| ≤ M := hμ_sum_bound Y_pos hY_pos_m hY_pos_nn hY_pos_le
  have hμ_neg_sum : ∑ Pt : FinPart j, |μ_neg Pt| ≤ M := hμ_sum_bound Y_neg hY_neg_m hY_neg_nn hY_neg_le
  -- Bound `(err l w)^2 ≤ 2 * ((h + 1)^j)^2 * (dev_pos^2 + dev_neg^2)` and prove integrability:
  have hle_int : ∀ l : ℕ,
      ∫ w, (err l w) ^ 2 ∂ρ ≤
      2 * ((h + 1 : ℝ) ^ j) ^ 2 *
        ((∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
          (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 ∂ρ) +
         (∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
          (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2 ∂ρ)) := by
    intro l
    have hpt_le : ∀ w : W0,
        (err l w) ^ 2 ≤
        2 * ((h + 1 : ℝ) ^ j) ^ 2 *
          ((multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 +
           (multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2) := by
      intro w
      have hw_pos_sum : ∑ z : X l, |u l z * localY_pos l w z| ≤ M := by
        calc ∑ z : X l, |u l z * localY_pos l w z|
            = ∑ z : X l, u l z * localY_pos l w z :=
              Finset.sum_congr rfl fun z _ => abs_of_nonneg (mul_nonneg (hu_nn l z) (hY_pos_nn _))
          _ ≤ ∑ z : X l, u l z * M :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_pos_le _) (hu_nn l z)
          _ = M := by rw [← Finset.sum_mul, hu_sum l, one_mul]
      have hw_neg_sum : ∑ z : X l, |u l z * localY_neg l w z| ≤ M := by
        calc ∑ z : X l, |u l z * localY_neg l w z|
            = ∑ z : X l, u l z * localY_neg l w z :=
              Finset.sum_congr rfl fun z _ => abs_of_nonneg (mul_nonneg (hu_nn l z) (hY_neg_nn _))
          _ ≤ ∑ z : X l, u l z * M :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_neg_le _) (hu_nn l z)
          _ = M := by rw [← Finset.sum_mul, hu_sum l, one_mul]
      have herr_eq : err l w = sSup {v : ℝ | ∃ σ : Equiv.Perm (TorusModel.X d l),
          (Finset.univ.filter (fun x => σ x ≠ endp l w x)).card ≤ h ∧
          ∃ I : Fin j → Finset (TorusModel.X d l),
            (∀ i, ∃ (x : TorusModel.X d l) (n : ℕ), n ≤ TorusModel.V d l ∧
              I i = (Finset.range n).image (fun k => Nat.iterate (σ : TorusModel.X d l → TorusModel.X d l) k x)) ∧
            v = |(∑ z : TorusModel.X d l, if ∀ i, shiftLat z (a i) ∈ I i then
                  u l z * localY_pos l w z - u l z * localY_neg l w z else 0) -
                 (∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) * ∏ B ∈ Pt.val,
                   ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                     (η * (TorusModel.V d l : ℝ)))|} := by
        have hlhs_rhs_eq : ∀ I : Fin j → Finset (TorusModel.X d l),
            lhs l w I = (∑ z : TorusModel.X d l, if ∀ i, shiftLat z (a i) ∈ I i then
              u l z * localY_pos l w z - u l z * localY_neg l w z else 0) ∧
            rhs l I = (∑ Pt : FinPart j, (μ_pos Pt - μ_neg Pt) * ∏ B ∈ Pt.val,
              ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ B, x ∈ I i)).card : ℝ) /
                (η * (TorusModel.V d l : ℝ))) := fun I => by
          constructor
          · dsimp only [lhs]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hI : ∀ i : Fin j, shiftLat z (a i) ∈ I i
            · rw [ite_eq_left (by exact hI), ite_eq_left hI]
              dsimp only [localY, localY_pos, localY_neg, Y_pos, Y_neg]
              have harg : (fun (i : Fin r) (q : ℚ) => num l w (shift l z (b i).1, (b i).2) (Set.Ioc 0 (q : ℝ))) =
                  (fun (i : Fin r) (q : ℚ) => ((Finset.range (N l w)).filter (fun k => e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card) := by
                funext i q; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
              rw [harg]
              rcases le_total (Y (fun i q => ((Finset.range (N l w)).filter (fun k => e l w k = shiftEdge z (b i) ∧ t l w k ∈ Set.Ioc 0 (q : ℝ))).card)) 0 with h0 | h0
              · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]; ring
              · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]; ring
            · rw [ite_eq_right (by exact hI), ite_eq_right hI]
          · have hrhs_bridge : rhs l I = ∫ ω, (if ∀ i, free ω (a i) then
                Y (fun i q => ((bells (b i) ω).filter (fun u => 0 < u ∧ u ≤ (q : ℝ))).card) *
                ∏ G ∈ blocks' ω, ((Finset.univ.filter (fun x : TorusModel.X d l => ∀ i ∈ G, x ∈ I i)).card : ℝ) /
                  (η * (TorusModel.V d l : ℝ)) else 0) ∂μ := rfl
            rw [hrhs_bridge]
            exact rhs_eq_sum_finPart (d := d) (l := l) (η := η) μ bells hCount_meas' π hπ_meas a b Y hY_meas hY_leM I
        dsimp only [err]; congr 1; ext v; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨σ, hσ, I, hI, rfl⟩
          refine ⟨σ, by rwa [congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ _ _)] at hσ, I, hI, ?_⟩
          rw [(hlhs_rhs_eq I).1, (hlhs_rhs_eq I).2]
        · rintro ⟨σ, hσ, I, hI, rfl⟩
          refine ⟨σ, by rwa [congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ _ _)] at hσ, I, hI, ?_⟩
          rw [(hlhs_rhs_eq I).1, (hlhs_rhs_eq I).2]
      have herr_le := herr_eq ▸ err_le_edit_mul_split (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_pos l w z) (fun z => u l z * localY_neg l w z)
        hw_pos_sum hw_neg_sum hη_lo μ_pos μ_neg hμ_pos_sum hμ_neg_sum
      have herr_nn : 0 ≤ err l w := by
        have hmem : |lhs l w (fun _ => ∅) - rhs l (fun _ => ∅)| ∈
            {v : ℝ | ∃ σ : Equiv.Perm (X l),
              (Finset.univ.filter (fun x => σ x ≠ endp l w x)).card ≤ h ∧
              ∃ I : Fin j → Finset (X l),
              (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
                I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
              v = |lhs l w I - rhs l I|} :=
          ⟨endp l w, by simp, fun _ => ∅, fun _ => ⟨0, 0, Nat.zero_le _, by simp⟩, rfl⟩
        have hbdd : BddAbove {v : ℝ | ∃ σ : Equiv.Perm (X l),
            (Finset.univ.filter (fun x => σ x ≠ endp l w x)).card ≤ h ∧
            ∃ I : Fin j → Finset (X l),
            (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
              I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
            v = |lhs l w I - rhs l I|} := by
          refine (Set.finite_range (fun p : Equiv.Perm (X l) × (Fin j → X l) × (Fin j → Fin (V l + 1)) =>
            let I : Fin j → Finset (X l) := fun i =>
              (Finset.range (p.2.2 i).val).image (fun k => Nat.iterate (p.1 : X l → X l) k (p.2.1 i))
            |lhs l w I - rhs l I|)).bddAbove.mono ?_
          rintro v ⟨σ, _, I, hI, rfl⟩
          choose xs ns hns hIeq using hI
          refine ⟨(σ, xs, fun i => ⟨ns i, Nat.lt_succ_of_le (hns i)⟩), ?_⟩
          have hI' : (fun i => (Finset.range (ns i)).image (fun k => Nat.iterate (σ : X l → X l) k (xs i))) = I :=
            funext fun i => (hIeq i).symm
          simp only [hI']
        exact (abs_nonneg _).trans (le_csSup hbdd hmem)
      set dp := multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_pos l w z) η μ_pos
      set dn := multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_neg l w z) η μ_neg
      have hsq : (err l w) ^ 2 ≤ (((h + 1 : ℝ) ^ j) * (dp + dn)) ^ 2 :=
        pow_le_pow_left₀ herr_nn herr_le 2
      have hcs : (dp + dn) ^ 2 ≤ 2 * (dp ^ 2 + dn ^ 2) := by nlinarith only [sq_nonneg (dp - dn)]
      calc (err l w) ^ 2 ≤ (((h + 1 : ℝ) ^ j) * (dp + dn)) ^ 2 := hsq
        _ = ((h + 1 : ℝ) ^ j) ^ 2 * (dp + dn) ^ 2 := by ring
        _ ≤ ((h + 1 : ℝ) ^ j) ^ 2 * (2 * (dp ^ 2 + dn ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = 2 * ((h + 1 : ℝ) ^ j) ^ 2 * (dp ^ 2 + dn ^ 2) := by ring
    -- Measurability of `endp l`, `localY`, `err l`, `multiArcDev`:
    have hendp_m : ∀ τ : Equiv.Perm (TorusModel.X d l), MeasurableSet {w | endp l w = τ} := fun τ => by
      have hstep_eq : ∀ ed : TorusModel.E d l, stepT l ed = TorusModel.step d l ed := fun _ => rfl
      have heq : ∀ w, endp l w = ((List.finRange (N l w)).map (fun i => TorusModel.step d l (e l w i.val))).reverse.prod := fun w => by
        dsimp only [endp]; congr 2; exact List.ext_getElem (by simp) fun i hi _ => by simp [hstep_eq]
      have hset : {w | endp l w = τ} =
          ⋃ p : {p : Σ n : ℕ, Fin n → TorusModel.E d l //
            ((List.finRange p.1).map (fun i => TorusModel.step d l (p.2 i))).reverse.prod = τ},
          {w | N l w = p.1.1 ∧ ∀ i : Fin p.1.1, e l w i.val = p.1.2 i} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro h'; exact ⟨⟨⟨N l w, fun i => e l w i.val⟩, by rw [← heq w]; exact h'⟩, rfl, fun _ => rfl⟩
        · rintro ⟨⟨⟨n, fn⟩, hτ⟩, rfl, he⟩
          rw [heq w, ← hτ]; congr 3; funext i; exact congrArg (TorusModel.step d l) (he i)
      rw [hset]
      exact MeasurableSet.iUnion fun p =>
        (Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder.poisson_word_law hd0 (hT_pos l) ρ (N l) (e l) (t l) (hOrd l) (hMeas' l) (hPoiss' l) p.1.1 p.1.2).1
    have hloc_m : ∀ z, Measurable (fun w => localY l w z) := fun z =>
      hY_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q =>
        hMeas l (shiftEdge z (b i)) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc)
    have hloc_pos_m : ∀ z, Measurable (fun w => u l z * localY_pos l w z) := fun z =>
      measurable_const.mul ((hY_pos_m.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => by
        convert hMeas' l (shiftEdge z (b i)) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc using 1
        funext w; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm)))
    have hloc_neg_m : ∀ z, Measurable (fun w => u l z * localY_neg l w z) := fun z =>
      measurable_const.mul ((hY_neg_m.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun q => by
        convert hMeas' l (shiftEdge z (b i)) (Set.Ioc 0 (q : ℝ)) measurableSet_Ioc using 1
        funext w; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _).symm)))
    have herr_m : Measurable (err l) := by
      let Idx := Equiv.Perm (X l) × (Fin j → X l) × (Fin j → Fin (V l + 1))
      have hne_idx : (Finset.univ : Finset Idx).Nonempty :=
        ⟨(1, fun _ => 0, fun _ => ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
      have hfixed : ∀ τ : Equiv.Perm (X l),
          Measurable (fun w => sSup {v : ℝ | ∃ σ : Equiv.Perm (X l),
            (Finset.univ.filter (fun x => σ x ≠ τ x)).card ≤ h ∧
            ∃ I : Fin j → Finset (X l),
            (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
              I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
            v = |lhs l w I - rhs l I|}) := by
        intro τ
        let fIdx : Idx → W0 → ℝ := fun p w =>
          if (Finset.univ.filter (fun x => p.1 x ≠ τ x)).card ≤ h then
            let I : Fin j → Finset (X l) := fun i =>
              (Finset.range (p.2.2 i).val).image (fun k => Nat.iterate (p.1 : X l → X l) k (p.2.1 i))
            |lhs l w I - rhs l I|
          else 0
        have hfIdx_m : ∀ p : Idx, Measurable (fIdx p) := fun p => by
          dsimp only [fIdx]
          split_ifs
          · refine Measurable.abs (Measurable.sub ?_ measurable_const)
            refine Finset.measurable_sum Finset.univ fun z _ => ?_
            split_ifs
            · exact measurable_const.mul (hloc_m z)
            · exact measurable_const
          · exact measurable_const
        have heq_sup : (fun w => sSup {v : ℝ | ∃ σ : Equiv.Perm (X l),
            (Finset.univ.filter (fun x => σ x ≠ τ x)).card ≤ h ∧
            ∃ I : Fin j → Finset (X l),
            (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
              I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
            v = |lhs l w I - rhs l I|}) =
            fun w => (Finset.univ : Finset Idx).sup' hne_idx (fun p => fIdx p w) := by
          funext w
          apply le_antisymm
          · refine csSup_le ⟨_, τ, by simp, fun _ => ∅, fun _ => ⟨0, 0, Nat.zero_le _, by simp⟩, rfl⟩ ?_
            rintro v ⟨σ, hσ, I, hI, rfl⟩
            choose xs ns hns hIeq using hI
            let p : Idx := (σ, xs, fun i => ⟨ns i, Nat.lt_succ_of_le (hns i)⟩)
            have hfp : fIdx p w = |lhs l w I - rhs l I| := by
              dsimp only [fIdx, p]; rw [if_pos hσ]
              have hI' : (fun i => (Finset.range (ns i)).image (fun k => Nat.iterate (σ : X l → X l) k (xs i))) = I :=
                funext fun i => (hIeq i).symm
              rw [hI']
            rw [← hfp]
            exact Finset.le_sup' (f := fun p => fIdx p w) (Finset.mem_univ p)
          · refine Finset.sup'_le _ _ fun p _ => ?_
            have hbdd : BddAbove {v : ℝ | ∃ σ : Equiv.Perm (X l),
                (Finset.univ.filter (fun x => σ x ≠ τ x)).card ≤ h ∧
                ∃ I : Fin j → Finset (X l),
                (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
                  I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
                v = |lhs l w I - rhs l I|} := by
              refine ⟨(Finset.univ : Finset Idx).sup' hne_idx (fun q => fIdx q w), ?_⟩
              rintro v ⟨σ, hσ, I, hI, rfl⟩
              choose xs ns hns hIeq using hI
              let q : Idx := (σ, xs, fun i => ⟨ns i, Nat.lt_succ_of_le (hns i)⟩)
              have hfq : fIdx q w = |lhs l w I - rhs l I| := by
                dsimp only [fIdx, q]; rw [if_pos hσ]
                have hI' : (fun i => (Finset.range (ns i)).image (fun k => Nat.iterate (σ : X l → X l) k (xs i))) = I :=
                  funext fun i => (hIeq i).symm
                rw [hI']
              rw [← hfq]
              exact Finset.le_sup' (f := fun q => fIdx q w) (Finset.mem_univ q)
            dsimp only [fIdx]
            split_ifs with hp
            · refine le_csSup hbdd ⟨p.1, hp, _, fun i => ⟨p.2.1 i, (p.2.2 i).val, Nat.le_of_lt_succ (p.2.2 i).isLt, rfl⟩, rfl⟩
            · exact (abs_nonneg _).trans (le_csSup hbdd ⟨τ, by simp, fun _ => ∅, fun _ => ⟨0, 0, Nat.zero_le _, by simp⟩, rfl⟩)
        rw [heq_sup]
        convert Finset.measurable_sup' hne_idx (fun p _ => hfIdx_m p) using 1
        funext w; exact (Finset.sup'_apply hne_idx fIdx w).symm
      have hsum_err : err l = fun w => ∑ τ : Equiv.Perm (X l), if endp l w = τ then
          sSup {v : ℝ | ∃ σ : Equiv.Perm (X l),
            (Finset.univ.filter (fun x => σ x ≠ τ x)).card ≤ h ∧
            ∃ I : Fin j → Finset (X l),
            (∀ i, ∃ (x : X l) (n : ℕ), n ≤ V l ∧
              I i = (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)) ∧
            v = |lhs l w I - rhs l I|} else 0 := by
        funext w
        rw [Finset.sum_eq_single (endp l w)]
        · simp [err]
        · intro τ _ hne; exact ite_eq_right (Ne.symm hne)
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum_err]
      exact Finset.measurable_sum Finset.univ fun τ _ => Measurable.ite (hendp_m τ) (hfixed τ) measurable_const
    have hdev_pos_m := measurable_multiArcDev_of_measurable (endp l) hendp_m
      (fun z i => shiftLat z (a i)) (fun w z => u l z * localY_pos l w z) hloc_pos_m η μ_pos
    have hdev_neg_m := measurable_multiArcDev_of_measurable (endp l) hendp_m
      (fun z i => shiftLat z (a i)) (fun w z => u l z * localY_neg l w z) hloc_neg_m η μ_neg
    have hdev_pos_le : ∀ w, multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_pos l w z) η μ_pos ≤ M * (1 + (8 : ℝ) ^ j) := fun w => by
      have hw : ∑ z : X l, |u l z * localY_pos l w z| ≤ M := by
        calc ∑ z : X l, |u l z * localY_pos l w z|
            = ∑ z : X l, u l z * localY_pos l w z :=
              Finset.sum_congr rfl fun z _ => abs_of_nonneg (mul_nonneg (hu_nn l z) (hY_pos_nn _))
          _ ≤ ∑ z : X l, u l z * M :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_pos_le _) (hu_nn l z)
          _ = M := by rw [← Finset.sum_mul, hu_sum l, one_mul]
      exact (multiArcDev_le_bound (endp l w) _ _ hM_pos.le hw hη_lo μ_pos hμ_pos_sum).trans_eq (by ring)
    have hdev_neg_le : ∀ w, multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_neg l w z) η μ_neg ≤ M * (1 + (8 : ℝ) ^ j) := fun w => by
      have hw : ∑ z : X l, |u l z * localY_neg l w z| ≤ M := by
        calc ∑ z : X l, |u l z * localY_neg l w z|
            = ∑ z : X l, u l z * localY_neg l w z :=
              Finset.sum_congr rfl fun z _ => abs_of_nonneg (mul_nonneg (hu_nn l z) (hY_neg_nn _))
          _ ≤ ∑ z : X l, u l z * M :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hY_neg_le _) (hu_nn l z)
          _ = M := by rw [← Finset.sum_mul, hu_sum l, one_mul]
      exact (multiArcDev_le_bound (endp l w) _ _ hM_pos.le hw hη_lo μ_neg hμ_neg_sum).trans_eq (by ring)
    have hint_pos : Integrable (fun w => (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2) ρ :=
      Integrable.of_bound (hdev_pos_m.pow_const 2).aestronglyMeasurable ((M * (1 + (8 : ℝ) ^ j)) ^ 2)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_pos_le w) 2)
    have hint_neg : Integrable (fun w => (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2) ρ :=
      Integrable.of_bound (hdev_neg_m.pow_const 2).aestronglyMeasurable ((M * (1 + (8 : ℝ) ^ j)) ^ 2)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_neg_le w) 2)
    have hint_err : Integrable (fun w => (err l w) ^ 2) ρ :=
      Integrable.of_bound (herr_m.pow_const 2).aestronglyMeasurable
        (4 * ((h + 1 : ℝ) ^ j) ^ 2 * (M * (1 + (8 : ℝ) ^ j)) ^ 2)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine (hpt_le w).trans ?_
          have h1 := pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_pos_le w) 2
          have h2 := pow_le_pow_left₀ (multiArcDev_nonneg _ _ _ _ _) (hdev_neg_le w) 2
          nlinarith only [h1, h2, sq_nonneg ((h + 1 : ℝ) ^ j)])
    calc ∫ w, (err l w) ^ 2 ∂ρ
        ≤ ∫ w, 2 * ((h + 1 : ℝ) ^ j) ^ 2 *
            ((multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 +
             (multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2) ∂ρ :=
          integral_mono hint_err ((hint_pos.add hint_neg).const_mul _) hpt_le
      _ = 2 * ((h + 1 : ℝ) ^ j) ^ 2 *
          ((∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 ∂ρ) +
           (∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i)) (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2 ∂ρ)) := by
          rw [integral_const_mul, integral_add hint_pos hint_neg]
  have hRHS_lim : Filter.Tendsto (fun l => 2 * ((h + 1 : ℝ) ^ j) ^ 2 *
      ((∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_pos l w z) η μ_pos) ^ 2 ∂ρ) +
       (∫ w, (multiArcDev (endp l w) (fun z i => shiftLat z (a i))
        (fun z => u l z * localY_neg l w z) η μ_neg) ^ 2 ∂ρ))) Filter.atTop (nhds 0) := by
    have hsum := hlim_pos.add hlim_neg
    rw [add_zero] at hsum
    simpa using hsum.const_mul (2 * ((h + 1 : ℝ) ^ j) ^ 2)
  exact squeeze_zero (fun l => integral_nonneg fun _ => sq_nonneg _) hle_int hRHS_lim
