import Conjectures.TriangleLogSaving.Gq05.Quant
import Conjectures.TriangleLogSaving.Gq05.ChooseRows

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace VertexQ

open scoped Topology

open Crown
open EngineQ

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

theorem selectRows : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks, Dry N m v U t ∧ c*N ≤ (m:ℝ)*root N^14 ∧
      ∃ z : Var → ℕ, z ∈ grid Var T wheel ∧ v = sample (model T) z ∧
      (∀ i, U i ⊆ pool T z (idx i)) ∧ (∀ i, t i ∈ pool T z (pad i)) ∧
      (∀ i, ∀ x ∈ U i, ∀ a ∈ arms v, ((x:ℤ)+a).toNat.Prime → a = D v i) ∧
      (∀ x ∈ U 0, okRow N v x (idx 0) ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) := by
  obtain ⟨k,hk,h⟩ := harvest
  refine ⟨k/400000,by positivity,?_⟩
  filter_upwards [h,atScale.eventually (rare k hk),atScale.eventually (quant k hk),
    eventually_ge_atTop 1] with T hh hr hq ht hw
  intro N
  have hp := fun z => @play T z ht hw
  have hb := fun z => @bounds T wheel (model T) z
  specialize hh hw
  generalize grid Var T wheel = F at hh hp hb ⊢
  obtain ⟨z,hz,_,hh⟩ := hh
  obtain ⟨m,hm,ha,hb',hc⟩ := hq
  let v := sample (model T) z
  have hd : RangeData N v := place ht (fun i => (hb z hz i).1)
  have hr' (i : Fin 4) (x : ℕ) (hx : x ∈ pool T z (idx i)) :
      okRow N v x (idx i) ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) := by
    obtain ⟨a,b,c,_⟩ := hp z hz (idx i) x hx
    exact ⟨a,b,c⟩
  have ht' (i : Fin 4) : k*N ≤ ((pool T z (idx i)).card:ℝ)*root N^14 := by
    have e : charge (idx i) = 14 := by fin_cases i <;> rfl
    simpa only [e] using hh (idx i)
  choose R hR hR' hs using fun i => hr v hd i _ (hr' i) (ht' i)
  have h₁ (i) := hc i _ (hh i)
  have h₂ (i) : 100000*m ≤ (R i).card := by
    have := hb' _ (ht' i)
    have := hR' i
    omega
  obtain ⟨U,t,h1,h2,h3,h4,h5,h6,h7⟩ := chooseMain v m (by omega) _ R h₁ h₂
  exact ⟨m,v,U,t,⟨hd,hm,h2,h3,h5,h6,h7⟩,ha,z,hz,rfl,fun i => (h1 i).trans (hR i),
    h4,fun i x hx => hs i x (h1 i hx),fun x hx => hr' _ x (hR _ (h1 0 hx))⟩

end VertexQ
