import Mathlib

theorem Conjectures.EdgePublic.TothJointBridgeKernelConstruction : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → let X := Fin d → ℤ
∀ (r : ℕ) (Ω : Type) [MeasurableSpace Ω],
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
∀ (h : ℝ) (time : Fin r → ℝ), 0 < h → (∀ i, 2*h < time i) →
∀ L R : Fin r → ℝ → Ω → X, (∀ i t, Measurable (L i t)) → (∀ i t, Measurable (R i t)) →
let Y := Fin r → ℚ → X
let mid := fun i => time i-2*h
let ends := fun i ω ξ => rw (L i h ω) ξ (mid i) = R i h ω
(∀ i ω, 0 < (ν {ξ | ends i ω ξ}).toReal) ∧
∃ ρ : Ω → MeasureTheory.Measure Y, (∀ ω, MeasureTheory.IsProbabilityMeasure (ρ ω)) ∧
(∀ B, MeasurableSet B → Measurable (fun ω => ρ ω B)) ∧
∀ (ω : Ω) (F : Fin r → Finset ℚ) (z : Y),
 (ρ ω {y | ∀ i, ∀ q ∈ F i, y i q = z i q}).toReal =
 ∏ i, (ν {ξ | ends i ω ξ ∧ ∀ q ∈ F i,
   let t := max 0 (min (time i) (q:ℝ))
   (if t ≤ h then L i t ω else if time i-h ≤ t then R i (time i-t) ω
    else rw (L i h ω) ξ (t-h)) = z i q}).toReal/(ν {ξ | ends i ω ξ}).toReal)) := by
  classical
  intro d hd X r Ω mΩ Dir Ξ mΞ ν hν N hN0 hN h0 hmono hpoisson walk h time hh ht L R hL hR Y mid ends
  have hpos : ∀ i ω, 0 < (ν {ξ | ends i ω ξ}).toReal := by
    intro i ω
    have hm : 0 < mid i := sub_pos.mpr (ht i)
    let e : Fin (Fintype.card Dir) ≃ Dir := (Fintype.equivFin Dir).symm
    let diff : Fin d → ℤ := fun j => R i h ω j - L i h ω j
    let k : Dir → ℕ := fun j => if j.2 then (diff j.1).toNat else (-diff j.1).toNat
    have hprob := hpoisson _ e (fun _ => 0) (fun _ => mid i) (fun a => k (e a))
      (fun _ => ⟨le_rfl,hm⟩) (fun a b hab he => (hab (e.injective he)).elim)
    have hsub : {ξ | ∀ a, N (e a) (mid i) ξ - N (e a) 0 ξ = k (e a)} ⊆
        {ξ | ends i ω ξ} := by
      intro ξ hc
      have allk : ∀ j, N j (mid i) ξ = k j := by
        intro j
        obtain ⟨a,rfl⟩ := e.surjective j
        simpa only [h0,Nat.sub_zero] using hc a
      change walk (L i h ω) ξ (mid i) = R i h ω
      funext j
      simp only [walk,allk,k,if_true,Bool.false_eq_true,if_false,diff]
      omega
    refine lt_of_lt_of_le ?_ (ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_mono hsub))
    rw [hprob]
    apply Finset.prod_pos
    intro a ha
    simp only [sub_zero]
    positivity
  refine ⟨hpos,?_⟩
  let μ : MeasureTheory.Measure (Fin r → Ξ) := MeasureTheory.Measure.pi (fun _ : Fin r => ν)
  let W : Set (Ω × (Fin r → Ξ)) := {p | ∀ i, ends i p.1 (p.2 i)}
  let E := fun ω => Prod.mk ω ⁻¹' W
  have hwalk : ∀ (i : Fin r) (t : ℝ),
      Measurable (fun p : Ω × (Fin r → Ξ) => walk (L i h p.1) (p.2 i) t) := by
    intro i t
    apply Measurable.of_eval
    intro j
    have hc : Measurable (fun n : ℕ => (n : ℤ)) := measurable_of_countable _
    exact (((measurable_pi_apply j).comp ((hL i h).comp measurable_fst)).add
      (hc.comp ((hN (j,true) t).comp ((measurable_pi_apply i).comp measurable_snd)))).sub
      (hc.comp ((hN (j,false) t).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hw : MeasurableSet W := by
    simp only [W,ends,Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hwalk i (mid i)) ((hR i h).comp measurable_fst)
  have eprod : ∀ ω, μ (E ω) = ∏ i, ν {ξ | ends i ω ξ} := by
    intro ω
    have he : E ω = Set.univ.pi (fun i => {ξ | ends i ω ξ}) := by
      ext ξ
      simp [E,W,Set.mem_pi]
    rw [he]
    exact MeasureTheory.Measure.pi_pi _ _
  have hepos : ∀ ω, μ (E ω) ≠ 0 := by
    intro ω
    rw [eprod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact fun he => by simpa [he] using hpos i ω
  let stitch := fun (i : Fin r) (ω : Ω) (ξ : Ξ) (q : ℚ) =>
    let t := max 0 (min (time i) (q:ℝ))
    if t ≤ h then L i t ω else if time i-h ≤ t then R i (time i-t) ω
    else walk (L i h ω) ξ (t-h)
  let f : Ω × (Fin r → Ξ) → Y := fun p i q => stitch i p.1 (p.2 i) q
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro q
    dsimp only [f,stitch]
    split_ifs
    · exact (hL i _).comp measurable_fst
    · exact (hR i _).comp measurable_fst
    · exact hwalk i _
  let g := fun ω => f ∘ Prod.mk ω
  have hg : ∀ ω, Measurable (g ω) := fun ω => hf.comp measurable_prodMk_left
  let ρ := fun ω => (ProbabilityTheory.cond μ (E ω)).map (g ω)
  refine ⟨ρ,?_,?_,?_⟩
  · intro ω
    exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff (hg ω).aemeasurable).mpr
      (ProbabilityTheory.cond_isProbabilityMeasure (hepos ω))
  · intro B hB
    have he : Measurable (fun ω => μ (E ω)) := measurable_measure_prodMk_left hw
    have hA : Measurable (fun ω => μ (E ω ∩ g ω ⁻¹' B)) :=
      measurable_measure_prodMk_left (ν := μ) (hw.inter (hf hB))
    simp only [ρ, MeasureTheory.Measure.map_apply (hg _) hB,
      ProbabilityTheory.cond_apply' ((hg _) hB)]
    exact he.inv.mul hA
  · intro ω F z
    let B : Set Y := {y | ∀ i, ∀ q ∈ F i, y i q = z i q}
    have hB : MeasurableSet B := by
      simp only [B,Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
        MeasurableSet.iInter fun _ => measurableSet_eq_fun
          ((measurable_pi_apply q).comp (measurable_pi_apply i)) measurable_const
    let A := fun i => {ξ | ends i ω ξ ∧ ∀ q ∈ F i, stitch i ω ξ q = z i q}
    have hA : E ω ∩ g ω ⁻¹' B = Set.univ.pi A := by
      ext ξ
      simp [E,W,g,B,f,A,Set.mem_pi,forall_and]
    change (ρ ω B).toReal = ∏ i, (ν (A i)).toReal / (ν {ξ | ends i ω ξ}).toReal
    dsimp only [ρ]
    rw [MeasureTheory.Measure.map_apply (hg ω) hB,ProbabilityTheory.cond_apply' ((hg ω) hB),
      hA,eprod,show μ (Set.univ.pi A) = ∏ i, ν (A i) from MeasureTheory.Measure.pi_pi _ _,
      mul_comm,← div_eq_mul_inv,ENNReal.toReal_div,ENNReal.toReal_prod,
      ENNReal.toReal_prod,Finset.prod_div_distrib]
