import Conjectures.EdgePublic.TothMarkedLongGaps.Traverse
import Conjectures.EdgePublic.TothMarkedLongGaps.BucketPerm
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorBase

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

variable {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
  {hT : Function.Injective T} {cut : ℕ} {a b : Fin m → Fin r}

lemma color_total {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) (w : ι → ℝ)
    (o : BOrd c) (j : Fin m) :
    ∑ i : Fin (BLen c j), w (o j i).val = bucket w c j.castSucc := by
  change (∑ i : Fin (BLen c j), (fun x : A c j.castSucc => w x.val) (o j i)) = _
  rw [Equiv.sum_comp (o j) (fun x : A c j.castSucc => w x.val), bucket]
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

lemma gap_error (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    {i j : Fin k} {s t : ℕ} (hs : s ≤ inLen σ T hT i) (ht : t ≤ inLen σ T hT j)
    {n : ℕ} (A : Fin n → Fin k) :
    |((s + (∑ u, inLen σ T hT (A u)) + t : ℕ) : ℝ) / V d l -
      (∑ u, segWeight σ T hT (A u))| ≤
      2 * Real.sqrt (∑ x : Fin k, (segWeight σ T hT x)^2) := by
  have hs' : (s:ℝ) / V d l ≤ segWeight σ T hT i :=
    div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have ht' : (t:ℝ) / V d l ≤ segWeight σ T hT j :=
    div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have he : ((s + (∑ u, inLen σ T hT (A u)) + t : ℕ) : ℝ) / V d l -
      (∑ u, segWeight σ T hT (A u)) = (s:ℝ) / V d l + (t:ℝ) / V d l := by
    simp only [Nat.cast_add, Nat.cast_sum, add_div, segWeight, Finset.sum_div]
    ring
  rw [he,abs_of_nonneg (by positivity),two_mul]
  exact add_le_add (hs'.trans (seg_sqrt σ T hT i)) (ht'.trans (seg_sqrt σ T hT j))

lemma gaps_aux (h : Safe root cut σ T) (he : event root cut a b σ)
    (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (hmark : ∀ j, j ∈ Set.range start ↔ Marked root σ T hT j)
    (hsx : ∀ i, root (a i) ∈ inArc σ T hT (start i))
    (htx : ∀ i, FirstIn root σ T hT (stop i) (b i))
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))
    (i : Fin m) :
    let π := encode start stop hs ht hr c γ o ρ
    let σ' := rejoin σ T hT π
    let w := fun x : U start => segWeight σ T hT x.val
    ends root σ' (a i) (b (γ i)) ∧
      |(gap root σ' (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤
        2 * Real.sqrt (∑ j : Fin k, (segWeight σ T hT j)^2) := by
  intro π σ' w
  let P (j : Fin (BLen c i)) := (o i j).val.val
  have hP (j : Fin (BLen c i)) : ¬ Marked root σ T hT (P j) :=
    fun hm => (o i j).val.property ((hmark _).mpr hm)
  have hi : cut < gap root σ (a i) := (he.1 _).mpr ⟨i,rfl⟩
  obtain ⟨s,hsi,hs'⟩ := clear_first h hi (hsx i) π
  have hv := clear_chain (π:=π) P (start i)
    (encode_in start stop hs ht hr c γ o ρ i) hP
  have hh : π ((π : Fin k → Fin k)^[BLen c i] (start i)) = stop (γ i) := by
    have hz := encode_hit start stop hs ht hr c γ o ρ i
    rw [Function.iterate_succ_apply'] at hz
    exact hz
  have hf : FirstIn root σ T hT (π ((π : Fin k → Fin k)^[BLen c i] (start i))) (b (γ i)) := by
    rw [hh]
    exact htx _
  obtain ⟨t,hti,hgap,hends⟩ := clear_last (hs'.comp hv) hf
  rw [hh] at hti
  refine ⟨hends,?_⟩
  change |(gap root (rejoin σ T hT π) (a i) : ℝ) / V d l - bucket w c i.castSucc| ≤ _
  rw [hgap, ← color_total c w o i]
  exact gap_error σ T hT hsi hti P

lemma match_ends (hroot : Function.Injective root) (hb : Function.Injective b)
    (γ : Perm (Fin m)) (h : ∀ i, ends root σ (a i) (b (γ i))) (τ : Perm (Fin m)) :
    (∀ i, ends root σ (a i) (b (τ i))) ↔ γ = τ := by
  constructor
  · intro hw
    apply Equiv.ext
    intro i
    exact hb (hroot ((h i).symm.trans (hw i)))
  · rintro rfl
    exact h

end
end Mark783
