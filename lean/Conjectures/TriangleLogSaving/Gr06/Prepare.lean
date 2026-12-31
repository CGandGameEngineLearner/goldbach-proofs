import Conjectures.TriangleLogSaving.Gr06.Table
import Conjectures.TriangleLogSaving.Gr06.Ban
import Conjectures.TriangleLogSaving.Gr06.ChooseRows
import Conjectures.TriangleLogSaving.Gr06.Quant

-- Adapted from our GQ05 Prepare for two simultaneous samples.
-- The row selection uses our GL06 and GR05 constructions.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

private lemma chooseMain (v : V) (r : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (G : Fin 7 → Finset ℕ) (R : Fin 4 → Finset ℕ)
    (hg : ∀ i, 100000 ≤ (G i).card) (hr : ∀ i, 100000*m ≤ (R i).card) :
    ∃ U : USet, ∃ t : Picks, (∀ i, U i ⊆ R i) ∧
      (∀ i, (U i).card = m) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, t i ∈ G (pad i)) ∧ Function.Injective t ∧
      Disjoint (univ.biUnion U) (univ.image t) ∧
      spaced ((univ.biUnion U) ∪ univ.image t) (keys2 v r) := by
  let s : Fin 9 → Finset ℕ := fun j => Fin.addCases (m:=4) (n:=5) (motive:=fun _ => Finset ℕ) R (fun i => G (pad i)) j
  have hs : ∀ i : Fin 9, 100000*(if i.val < 4 then m else 1) ≤ (s i).card := by
    intro i
    refine Fin.addCases (m:=4) (n:=5) ?_ ?_ i
    · intro j
      simpa [s, j.isLt] using hr j
    · intro j
      have : ¬ 4 + j.val < 4 := by omega
      simpa [s,this] using hg (pad j)
  obtain ⟨U,t,h1,h2,h3,h4,h5⟩ := chooseRows m hm s (keys2 v r) (keyCap _ _) hs
  refine ⟨U,t,?_,h2,h3,?_,h5⟩
  · intro i
    have q : U i ⊆ s (Fin.castAdd 5 i) := h1 i
    simpa [s] using q
  · simpa [s] using h4

private lemma narrowKeys {v w : V} {r : ℤ} (hd : D v = D w) (h : rest w ⊆ more v r)
    {E : Finset ℕ} (hs : spaced E (keys2 v r)) : spaced E (keys w) := by
  have sub : keys w ⊆ keys2 v r := by
    intro a ha
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
    obtain ⟨d,hdd,rfl⟩ := mem_image.mp ha
    refine mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨d,h hdd,?_⟩⟩
    simp only [extra,hd]
  exact fun x hx y hy a ha b hb => hs x hx y hy a (sub ha) b (sub hb)

theorem selectRows (harv : ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ z w : Var → ℕ, z ∈ grid Var T wheel ∧ w ∈ grid Var T wheel ∧
      let v := sample (model T) z
      let u := sample (model T) w
      H v + S v = H u + S u ∧ D v = D u ∧ S v ≠ S u ∧
      (∀ x ∈ arms v, ∀ y ∈ arms v, (S u-S v) ∣ x-y → x=y) ∧
      ∀ i : Fin 7, k*N ≤ ((pool T z i ∩ pool T w i).card:ℝ) * root N^(if i.val < 4 then 20 else 78)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ m : ℕ, ∃ v v' : V, ∃ U : USet, ∃ t : Picks, Dry N m v U t ∧ Dry N m v' U t ∧
      H v + S v = H v' + S v' ∧ D v = D v' ∧ S v ≠ S v' ∧
      (∀ x ∈ arms v, ∀ y ∈ arms v, (S v'-S v) ∣ x-y → x=y) ∧
      spaced ((univ.biUnion U) ∪ univ.image t) (keys2 v (S v')) ∧
      c*N ≤ (m:ℝ)*root N^20 ∧
      ∃ z w : Var → ℕ, z ∈ grid Var T wheel ∧ w ∈ grid Var T wheel ∧
      v = sample (model T) z ∧ v' = sample (model T) w ∧
      (∀ i, U i ⊆ pool T z (idx i) ∩ pool T w (idx i)) ∧
      (∀ i, t i ∈ pool T z (pad i) ∩ pool T w (pad i)) ∧
      (∀ i, ∀ x ∈ U i, ∀ a ∈ arms v, ((x:ℤ)+a).toNat.Prime → a = D v i) ∧
      (∀ x ∈ U 0, okRow N v x (idx 0) ∧ okRow N v' x (idx 0) ∧
         109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ)) := by
  obtain ⟨k,hk,h⟩ := harv
  refine ⟨k/400000,by positivity,?_⟩
  filter_upwards [h,atScale.eventually (rare k hk),atScale.eventually (quant k hk),
    eventually_ge_atTop 1] with T hh hr hq ht hw
  intro N
  have hp := fun z => @play T z ht hw
  have hb := fun z => @bounds T wheel (model T) z
  specialize hh hw
  generalize grid Var T wheel = F at hh hp hb ⊢
  obtain ⟨z,w,hz,hw',he,hd,hn,hsep,hh⟩ := hh
  obtain ⟨m,hm,ha,hb',hc⟩ := hq
  let v := sample (model T) z
  let u := sample (model T) w
  let G := fun i => pool T z i ∩ pool T w i
  have hv : RangeData N v := place ht (fun i => (hb z hz i).1)
  have hu : RangeData N u := place ht (fun i => (hb w hw' i).1)
  have hr' (i : Fin 4) (x : ℕ) (hx : x ∈ G (idx i)) :
      okRow N v x (idx i) ∧ okRow N u x (idx i) ∧
      109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) := by
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    obtain ⟨a,b,c,_⟩ := hp z hz (idx i) x hx1
    exact ⟨a,(hp w hw' (idx i) x hx2).1,b,c⟩
  have ht' (i : Fin 4) : k*N ≤ ((G (idx i)).card:ℝ)*root N^20 := by
    have e : (idx i).val < 4 := i.isLt
    simpa only [ite_eq_left e] using hh (idx i)
  choose R hR hR' hs using fun i => hr v u hv hu he hd hn i _ (hr' i) (ht' i)
  have h₁ (i) := hc i _ (hh i)
  have h₂ (i) : 100000*m ≤ (R i).card := by
    have := hb' _ (ht' i)
    have := hR' i
    omega
  obtain ⟨U,t,h1,h2,h3,h4,h5,h6,h7⟩ := chooseMain v (S u) m (by omega) G R h₁ h₂
  have hsub : rest v ⊆ more v (S u) := (subset_insert _ _).trans (subset_insert _ _)
  have hsub' : rest u ⊆ more v (S u) := by
    have eq : arms u = arms v := by unfold arms; rw [show D u = D v from hd.symm]
    intro a hmem
    simp only [rest, mem_insert, eq] at hmem
    simp only [more, rest, mem_insert]
    rcases hmem with hmem | hmem | hmem
    · exact Or.inl hmem
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hmem)))
  exact ⟨m,v,u,U,t,⟨hv,hm,h2,h3,h5,h6,narrowKeys rfl hsub h7⟩,
    ⟨hu,hm,h2,h3,h5,h6,narrowKeys hd hsub' h7⟩,he,hd,hn,hsep,h7,ha,z,w,hz,hw',rfl,rfl,
    fun i => (h1 i).trans (hR i),h4,fun i x hx => hs i x (h1 i hx),
    fun x hx => hr' _ x (hR _ (h1 0 hx))⟩

end PairV
