import Conjectures.TriangleLogSaving.Gq10.Quant
import Conjectures.TriangleLogSaving.Gq10.ChooseRows
import Conjectures.TriangleLogSaving.Gq10.Ready

-- Adapted from our GQ05 Prepare and Supply.

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology

open Crown
open EngineD

private lemma chooseMain (v : V) (m : ℕ) (hm : 1 ≤ m)
    (G : Fin 7 → Finset ℕ) (R : Fin 4 → Finset ℕ)
    (hg : ∀ i, 100000 ≤ (G i).card) (hr : ∀ i, 100000*m ≤ (R i).card) :
    ∃ U : USet, ∃ t : Picks, (∀ i, U i ⊆ R i) ∧
      (∀ i, (U i).card = m) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, t i ∈ G (pad i)) ∧ Function.Injective t ∧
      Disjoint (univ.biUnion U) (univ.image t) ∧
      spaced ((univ.biUnion U) ∪ univ.image t) (keys v) := by
  let s : Fin 9 → Finset ℕ := fun j => Fin.addCases (m:=4) (n:=5) (motive:=fun _ => Finset ℕ) R (fun i => G (pad i)) j
  have hs : ∀ i : Fin 9, 100000*(if i.val < 4 then m else 1) ≤ (s i).card := by
    intro i
    refine Fin.addCases (m:=4) (n:=5) ?_ ?_ i
    · intro j
      simpa [s, j.isLt] using hr j
    · intro j
      have : ¬ 4 + j.val < 4 := by omega
      simpa [s,this] using hg (pad j)
  obtain ⟨U,t,h1,h2,h3,h4,h5⟩ := chooseRows m hm s (keys v) (keyCap _) hs
  refine ⟨U,t,?_,h2,h3,?_,h5⟩
  · intro i
    have q : U i ⊆ s (Fin.castAdd 5 i) := h1 i
    simpa [s] using q
  · simpa [s] using h4

theorem supply (harv : ∃ k : ℝ, 0 < k ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop,
    ∀ base : V, ValidBase T base → ∀ bad : ℕ → Prop,
    δ * (grid Var T wheel).card ≤ (((grid Var T wheel).filter (onTarget base bad)).card:ℝ) →
    ∃ z ∈ grid Var T wheel, onTarget base bad z ∧ (∀ i, rowok T base i z) ∧
     ∀ i, k * ((scale*T:ℕ):ℝ) ≤ ((pool T base z i).card:ℝ) * root (scale*T)^(charge i)) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop,
    ∀ base : V, ValidBase T base → ∀ bad : ℕ → Prop,
    δ * (grid Var T wheel).card ≤ (((grid Var T wheel).filter (onTarget base bad)).card:ℝ) →
    let N := scale*T
    ∃ m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks, Ready N m v U t ∧
      a*N ≤ (m:ℝ)*Real.log N^7 ∧ bad (spanN v) := by
  obtain ⟨k,hk,h⟩ := harv
  have hk' : 0 < k/2 := by positivity
  have ha' : 0 < k/2/400000 := by positivity
  refine ⟨k/2/400000,ha',?_⟩
  intro δ hδ
  filter_upwards [h δ hδ,atScale.eventually (pureMany k hk),atScale.eventually (rare _ hk'),
    atScale.eventually (quant _ hk'),atScale.eventually (banExtra _ ha'),eventually_ge_atTop 1]
    with T hh hpure hr hq hban ht base hv bad hbad
  intro N
  specialize hh base hv bad hbad
  obtain ⟨m,hm,ha,hb',hc⟩ := hq
  have hp := fun z => @play T base z ht hv
  have hb := fun z => @bounds T wheel base z
  have hdry := fun z => @ready T m base z ht hv
  generalize grid Var T wheel = F at hh hp hb hdry
  obtain ⟨z,hz,htarget,_,hh⟩ := hh
  let v := sample base z
  have hd : RangeData N v := place ht hv (fun i => (hb z hz i).1)
  have hr' (i : Fin 7) (x : ℕ) (hx : x ∈ pool T base z i) :
      okRow N v x i ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) := by
    obtain ⟨a,b,c,_⟩ := hp z hz i x hx
    exact ⟨a,b,c⟩
  choose P hP hP' hpur using fun i => hpure v hd i _ (hr' i) (hh i)
  have hsub (i) : P i ⊆ (pool T base z i).filter (pureRow v i) :=
    fun x hx => mem_filter.mpr ⟨hP i hx, hpur i x hx⟩
  have hhalf (i) : k/2*N ≤ ((P i).card:ℝ)*root N^(charge i) := by
    have he : ((pool T base z i).card:ℝ) ≤ 2*(P i).card := by exact_mod_cast hP' i
    have hnn : 0 ≤ root N := Real.sqrt_nonneg _
    have hle : k*N ≤ 2*(P i).card * root N^(charge i) :=
      (hh i).trans (mul_le_mul_of_nonneg_right he (pow_nonneg hnn _))
    linarith
  have ht' (i : Fin 4) : k/2*N ≤ ((P (idx i)).card:ℝ)*root N^14 := by
    have e : charge (idx i) = 14 := by fin_cases i <;> rfl
    simpa only [e] using hhalf (idx i)
  choose R hR hR' hs using fun i =>
    hr v hd i _ (fun x hx => hr' _ x (hP _ hx)) (ht' i)
  have h₁ (i) := hc i _ (hhalf i)
  have h₂ (i) : 100000*m ≤ (R i).card := by
    have := hb' _ (ht' i)
    have := hR' i
    omega
  obtain ⟨U,t,h1,h2,h3,h4,h5,h6,h7⟩ := chooseMain v m (by omega) P R h₁ h₂
  have dry : Dry N m v U t := ⟨hd,hm,h2,h3,h5,h6,h7⟩
  have hsize : k/2/400000*N ≤ ((U 0).card:ℝ) * root N^14 := by rw [h2]; exact ha
  rw [power14] at ha
  refine ⟨m,v,U,t,?_,ha,htarget⟩
  exact hdry z hz dry (fun i => ((h1 i).trans (hR i)).trans (hsub _))
    (fun i => hsub _ (h4 i)) (fun i x hx => hs i x (h1 i hx))
    (hban v hd 0 _ (fun x hx => hr' _ x (hP _ (hR _ (h1 0 hx)))) hsize)

end DenseQ
