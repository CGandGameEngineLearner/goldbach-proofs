import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.PoisLaw
import Conjectures.EdgePublic.TothPoissonTableOfLoops

noncomputable section
open MeasureTheory TothPTL
open Classical
namespace PTLStep

abbrev Mark (d : ℕ) := ℕ × (ℚ → Lat d)
def Invar {d m : ℕ} (D : Fin m → Set (Mark d)) : Prop :=
  ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shiftA a j ∈ D i)

def Table {d : ℕ} (C ε β : ℝ) : Prop :=
  ∀ (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d)),
    (B.card:ℝ) ≤ C * β^((d:ℝ)/2) →
    ∀ (m : ℕ) (D : Fin m → Set (Mark d)),
      (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
      Invar D → ∀ A : Set (Fin m → ℕ),
        |(I.μ {ω | ∃ k ∈ A, ∀ i, countAtI I B D ω i = (k i:ℝ)}).toReal -
          ∑' k : A, poisVec (rateR R β B D) k.val| ≤ ε

set_option maxHeartbeats 850000 in
lemma get_table {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β → Table (d := d) C ε β := by
  obtain ⟨b,hb,hw⟩ := Conjectures.EdgePublic.TothPoissonTableOfLoops d hd C hC ε he
  refine ⟨b,hb,?_⟩
  intro β hβ I R B hB m D hm hdj hs A
  let N := fun (ω : I.Ω) (i : Fin m) => ∑ x ∈ B, ∑' n : ℕ,
    if (0 < n+1 ∧ orbitI I ω (n+1) x = x ∧
      ∀ j : ℕ, 0 < j → j < n+1 → orbitI I ω j x ∉ ({x} : Finset _)) ∧
      recXI I ω x (n+1) ∈ D i then (1:ℝ)/hitsB B (recXI I ω x (n+1)) else 0
  have hn : countAtI I B D = N := by
    funext ω i
    dsimp only [N,countAtI,hitI]
    refine Finset.sum_congr rfl fun x _ => tsum_congr fun n => ?_
    by_cases hP : (0 < n+1 ∧ orbitI I ω (n+1) x = x ∧
        ∀ j : ℕ, 0 < j → j < n+1 → orbitI I ω j x ∉ ({x} : Finset _)) ∧
        recXI I ω x (n+1) ∈ D i
    · simp only [hP]
    · simp only [hP,↓reduceIte]
  rw [hn]
  exact hw β hβ I.Ω I.μ I.bells I.hbells_mem I.hcount_meas I.hcount_law
    I.π I.hπ_meas I.hπ_path R.Ξ R.ν R.N R.hN0_meas R.hN_meas R.hN0
    R.hN_mono R.hN_law B hB m D hm hdj hs A

variable {d m : ℕ} {β : ℝ}

lemma orbit_meas (I : InterchangeData d β) (n : ℕ) (x : Lat d) :
    Measurable fun ω => orbitI I ω n x := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    intro S hS
    have he : (fun ω => orbitI I ω (n+1) x) ⁻¹' S =
        ⋃ y : Lat d, ((fun ω => orbitI I ω n x) ⁻¹' {y} ∩ (fun ω => I.π β ω y) ⁻¹' S) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
      rw [orbitI,Function.iterate_succ_apply']
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨y,e,h⟩ => by rw [← e] at h; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun y => (ih (MeasurableSet.singleton y)).inter (I.hπ_meas β y hS)

lemma hit_meas (I : InterchangeData d β) (x : Lat d) (n : ℕ) :
    MeasurableSet {ω | hitI I ω {x} x x (n+1)} := by
  have he : {ω | hitI I ω {x} x x (n+1)} =
      ((fun ω => orbitI I ω (n+1) x) ⁻¹' {x}) ∩
      ⋂ k ∈ Finset.Ioo 0 (n+1), ((fun ω => orbitI I ω k x) ⁻¹' {x})ᶜ := by
    ext ω
    simp [hitI, Finset.mem_Ioo]
  rw [he]
  exact (orbit_meas I _ _ (MeasurableSet.singleton x)).inter
    (Finset.measurableSet_biInter _ fun k _ => (orbit_meas I k x (MeasurableSet.singleton x)).compl)

lemma rec_meas (I : InterchangeData d β) (x : Lat d) (k : ℕ) :
    Measurable fun ω => recXI I ω x k := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun u => ?_)
  let t := min (k:ℝ) (max 0 (u:ℝ))
  let r := (t - (⌊t⌋₊:ℝ))*β
  intro S hS
  have he : (fun ω => I.π r ω (orbitI I ω ⌊t⌋₊ x)) ⁻¹' S =
      ⋃ y : Lat d, ((fun ω => orbitI I ω ⌊t⌋₊ x) ⁻¹' {y} ∩ (fun ω => I.π r ω y) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨y,e,h⟩ => by rw [e]; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion fun y =>
    (orbit_meas I ⌊t⌋₊ x (MeasurableSet.singleton y)).inter (I.hπ_meas r y hS)

lemma count_meas (I : InterchangeData d β) (B : Finset (Lat d))
    {D : Fin m → Set (Mark d)} (hm : ∀ i, MeasurableSet (D i)) (i : Fin m) :
    Measurable fun ω => countAtI I B D ω i := by
  unfold countAtI
  refine Finset.measurable_sum B fun x _ => Measurable.tsum fun n => ?_
  have hr := rec_meas I x (n+1)
  exact Measurable.ite ((hit_meas I x n).inter (hr (hm i)))
    (measurable_const.div ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_hitsB B).comp hr))) measurable_const

end PTLStep
end
