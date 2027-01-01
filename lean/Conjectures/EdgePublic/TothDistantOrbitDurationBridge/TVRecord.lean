import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Common
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TVBasic
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.RefWalkTrajectories

noncomputable section
open MeasureTheory TothPTL
open scoped Classical
namespace DistantTV

variable {d : ℕ} {β : ℝ}
abbrev Hist (d : ℕ) := ℕ × (ℚ → Lat d)

def orb (I : InterchangeData d β) (x : Lat d) (n : ℕ) (ω : I.Ω) :=
  Nat.iterate (I.π β ω : Lat d → Lat d) n x

def free (I : InterchangeData d β) (x : Lat d) (ω : I.Ω) : Prop :=
  ∀ k : ℕ, 0 < k → orb I x k ω ≠ x

def hit (I : InterchangeData d β) (x y : Lat d) (n : ℕ) (ω : I.Ω) : Prop :=
  0 < n ∧ orb I x n ω = y ∧
    ∀ k : ℕ, 0 < k → k < n → orb I x k ω ∉ ({x,y} : Finset _)

def event (I : InterchangeData d β) (x y : Lat d) (j : ℕ) : Set I.Ω :=
  {ω | free I x ω ∧ hit I x y (j+1) ω}

def Xrec (I : InterchangeData d β) (x : Lat d) (j : ℕ) (ω : I.Ω) : Hist d :=
  TothCapstone.recX I.π β ω x (j+1)

def Yrec (R : RWData d) (β : ℝ) (x : Lat d) (j : ℕ) (ξ : R.Ξ) : Hist d :=
  TothCapstone.recY R.N β ξ x (j+1)

def pin (R : RWData d) (β : ℝ) (x y : Lat d) (j : ℕ) : Set R.Ξ :=
  {ξ | rwPos R x ξ (((j:ℝ)+1)*β) = y}

lemma orb_meas (I : InterchangeData d β) (x : Lat d) (n : ℕ) :
    Measurable (orb I x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    intro S hS
    have he : (orb I x (n+1)) ⁻¹' S =
        ⋃ y : Lat d, ((orb I x n) ⁻¹' {y} ∩ (fun ω => I.π β ω y) ⁻¹' S) := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
      rw [orb,Function.iterate_succ_apply']
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨y,e,h⟩ => by rw [← e] at h; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun y => (ih (MeasurableSet.singleton y)).inter (I.hπ_meas β y hS)

lemma Xrec_meas (I : InterchangeData d β) (x : Lat d) (j : ℕ) :
    Measurable (Xrec I x j) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun u => ?_)
  let t := min ((j+1:ℕ):ℝ) (max 0 (u:ℝ))
  let r := (t - (⌊t⌋₊:ℝ))*β
  intro S hS
  have he : (fun ω => I.π r ω (orb I x ⌊t⌋₊ ω)) ⁻¹' S =
      ⋃ y : Lat d, ((orb I x ⌊t⌋₊) ⁻¹' {y} ∩ (fun ω => I.π r ω y) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨y,e,h⟩ => by rw [e]; exact h⟩
  exact he.symm ▸ MeasurableSet.iUnion fun y =>
    (orb_meas I x _ (MeasurableSet.singleton y)).inter (I.hπ_meas r y hS)

lemma Yrec_meas (R : RWData d) (β : ℝ) (x : Lat d) (j : ℕ) :
    Measurable (Yrec R β x j) :=
  measurable_const.prodMk (measurable_pi_iff.mpr fun _ =>
    TothCapstone.measurable_rwPos R.hN_meas x _)

lemma pin_meas (R : RWData d) (β : ℝ) (x y : Lat d) (j : ℕ) :
    MeasurableSet (pin R β x y j) :=
  TothCapstone.measurable_rwPos R.hN_meas x _ (MeasurableSet.singleton y)

lemma event_meas (I : InterchangeData d β) (x y : Lat d) (j : ℕ) :
    MeasurableSet (event I x y j) := by
  have he : event I x y j =
      (⋂ k : ℕ, ⋂ _ : 0 < k, ((orb I x k) ⁻¹' {x})ᶜ) ∩
      ((orb I x (j+1)) ⁻¹' {y} ∩
        ⋂ k ∈ Finset.Ioo 0 (j+1), ((orb I x k) ⁻¹' (({x,y} : Finset _) : Set (Lat d)))ᶜ) := by
    ext ω
    simp [event,hit,free,Finset.mem_Ioo]
  rw [he]
  exact (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (orb_meas I x k (MeasurableSet.singleton x)).compl).inter
    ((orb_meas I x (j+1) (MeasurableSet.singleton y)).inter
      (Finset.measurableSet_biInter _ fun k _ =>
        (orb_meas I x k (Finset.measurableSet _)).compl))

lemma event_disj (I : InterchangeData d β) (x y : Lat d) :
    Pairwise (Function.onFun Disjoint (event I x y)) := by
  intro j k hne
  refine Set.disjoint_left.mpr fun ω hj hk => ?_
  rcases lt_or_gt_of_ne hne with h|h
  · exact hk.2.2.2 (j+1) (Nat.succ_pos _) (Nat.succ_lt_succ h) (by simp [hj.2.2.1])
  · exact hj.2.2.2 (k+1) (Nat.succ_pos _) (Nat.succ_lt_succ h) (by simp [hk.2.2.1])

open DistantBridge

def test (x : Lat d) (β r : ℝ) (F : ℝ → W d → ℝ) (a : Hist d) : ℝ :=
  F ((a.1:ℝ)*β/r^2) (fun _i u i => ((a.2 (u.val * a.1) i:ℝ)-x i)/r)

lemma test_meas (x : Lat d) (β r : ℝ) {F : ℝ → W d → ℝ}
    (hm : Measurable (Function.uncurry F)) : Measurable (test x β r F) := by
  refine measurable_from_prod_countable_right fun k => ?_
  refine hm.comp (g := Function.uncurry F)
    (f := fun p : ℚ → Lat d => ((k:ℝ)*β/r^2,fun (_i : Fin 1) (u : Q) (i : Fin d) =>
      ((p (u.val*k) i:ℝ)-x i)/r)) ?_
  fun_prop

end DistantTV
end
