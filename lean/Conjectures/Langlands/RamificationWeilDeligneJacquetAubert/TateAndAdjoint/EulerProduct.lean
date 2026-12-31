
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.GlobalIntegral
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Restricted tensor product Fubini. The valuation group is a direct sum,
so a rectangular truncation has two indices, places and valuations.
The proof also covers vanishing factors at the bad places. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

namespace Euler
open Classical

variable {ι : Type*}

open Classical in
def includePlaces (s : Finset ι) : (s → ℤ) ↪ (ι →₀ ℤ) where
  toFun x := Finsupp.onFinset s (fun i => if h : i ∈ s then x ⟨i, h⟩ else 0)
    (fun i h => by by_contra he; simp [he] at h)
  inj' := by
    intro x y h
    ext i
    have e := DFunLike.congr_fun h (i : ι)
    simpa [Finsupp.onFinset] using e

theorem include_here (s : Finset ι) (x : s → ℤ) (i : s) : includePlaces s x i = x i := by
  classical
  simp [includePlaces, Finsupp.onFinset]

theorem include_support (s : Finset ι) (x : s → ℤ) : (includePlaces s x).support ⊆ s := by
  classical
  intro i hi
  by_contra he
  apply (Finsupp.mem_support_iff.mp hi)
  simp [includePlaces, Finsupp.onFinset, he]

theorem exhaust (t : Finset (ι →₀ ℤ)) (s : Finset ι)
    (hs : ∀ x ∈ t, x.support ⊆ s) :
    ∀ᶠ r : Finset ℤ in atTop,
      t ⊆ (Fintype.piFinset (fun _ : s => r)).map (includePlaces s) := by
  classical
  filter_upwards [eventually_ge_atTop (t.biUnion fun x => s.image x)] with r hr
  intro x hx
  refine Finset.mem_map.mpr ⟨fun i => x i, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
  · exact hr (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x i.property⟩)
  ext i
  by_cases hi : i ∈ s
  · exact include_here s (fun j => x j) ⟨i, hi⟩
  have e : x i = 0 := by
    by_contra h
    exact hi (hs x hx (Finsupp.mem_support_iff.mpr h))
  simp [includePlaces, Finsupp.onFinset, hi, e]

/-- Local mass b v n is the integral on the valuation-n orbit at v,
including the local Mellin monomial. -/
structure Tensor (ι : Type*) where
  bad : Finset ι
  b : ι → ℤ → ℂ
  unitMass : ∀ i ∉ bad, b i 0 = 1

namespace Tensor
variable (T : Tensor ι)
open Classical in
def mass (x : ι →₀ ℤ) := ∏ i ∈ T.bad ∪ x.support, T.b i (x i)

theorem box (s : Finset ι) (hs : T.bad ⊆ s) (r : Finset ℤ) :
    ∏ i ∈ s, ∑ n ∈ r, T.b i n =
      ∑ x ∈ (Fintype.piFinset (fun _ : s => r)).map (includePlaces s), T.mass x := by
  classical
  rw [← s.prod_attach (fun i => ∑ n ∈ r, T.b i n), ← Finset.univ_eq_attach,
    Finset.prod_univ_sum (fun _ : s => r) (fun i n => T.b i n), Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mass]
  rw [Finset.prod_subset (Finset.union_subset hs (include_support s x)) (by
    intro i _ hi
    obtain ⟨hb, hx⟩ := not_or.mp (mt Finset.mem_union.mpr hi)
    rw [Finsupp.notMem_support_iff.mp hx, T.unitMass i hb])]
  rw [← s.prod_attach (fun i => T.b i (includePlaces s x i)), ← Finset.univ_eq_attach]
  simp only [include_here]

theorem factorization {Z : ℂ} (h : HasSum T.mass Z)
    {L : ι → ℂ} (hl : ∀ v, HasSum (T.b v) (L v)) :
    HasProd L Z := by
  classical
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, L i) atTop (𝓝 Z)
  change Tendsto (fun t : Finset (ι →₀ ℤ) => ∑ x ∈ t, T.mass x) atTop (𝓝 Z) at h
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε he
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h (ε/2) (half_pos he))
  filter_upwards [eventually_ge_atTop (T.bad ∪ t.biUnion Finsupp.support)] with s hs
  obtain ⟨hb, hx⟩ := Finset.union_subset_iff.mp hs
  have hp : Tendsto (fun r : Finset ℤ => ∏ i ∈ s, ∑ n ∈ r, T.b i n)
      atTop (𝓝 (∏ i ∈ s, L i)) :=
    tendsto_finsetProd (f := fun i (r : Finset ℤ) => ∑ n ∈ r, T.b i n) s (fun i _ => hl i)
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto (hp.dist (tendsto_const_nhds (x := Z)))
  filter_upwards [exhaust t s (fun x hxt => (Finset.subset_biUnion_of_mem _ hxt).trans hx)]
    with r hr
  rw [T.box s hb]
  exact (ht _ hr).le

theorem finite_times_unramified {Z : ℂ} (h : HasSum T.mass Z)
    {L : ι → ℂ} (hl : ∀ v, HasSum (T.b v) (L v)) {U : ℂ}
    (hu : HasProd (fun i : ↥((↑T.bad : Set ι)ᶜ) => L i) U) :
    Z = (∏ i ∈ T.bad, L i) * U :=
  (T.factorization h hl).unique ((T.bad.hasProd L).mul_compl hu)

end Tensor
end Euler

end LanglandsAutomorphic.TateAndAdjoint

