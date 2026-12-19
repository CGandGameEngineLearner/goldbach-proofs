module

public import EHP.CenteredWeightSelection

@[expose] public section
noncomputable section

open Finset

namespace EHP

/-- Subtract the largest multiple that leaves all weights nonnegative.
At an index attaining the minimum ratio a previously positive weight vanishes. -/
private theorem exists_weight_scale {m : ℕ} (w v : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ i, 0≤v i) (hp : ∃ i, 0<v i)
    (hs : ∀ i, 0<v i → 0<w i) :
    ∃ t : ℝ, 0<t ∧ (∀ i, t*v i≤w i) ∧
      (univ.filter (fun i => 0<w i-t*v i)).card < (univ.filter (fun i => 0<w i)).card := by
  classical
  let s := univ.filter (fun i => 0<v i)
  have hmem (i : Fin m) : i∈s ↔ 0<v i := by simp [s]
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => w i/v i) ⟨i,(hmem i).mpr hi⟩
  let t := w j/v j
  have hvj := (hmem j).mp hj
  have ht : 0<t := div_pos (hs j hvj) hvj
  have he : t*v j=w j := div_mul_cancel₀ _ hvj.ne'
  refine ⟨t,ht,?_,?_⟩
  · intro k
    by_cases hk : 0<v k
    · exact (le_div_iff₀ hk).mp (hmin k ((hmem _).mpr hk))
    · simp [le_antisymm (not_lt.mp hk) (hv k),hw k]
  · apply Finset.card_lt_card
    have hsub : univ.filter (fun i => 0<w i-t*v i) ⊆ univ.filter (fun i => 0<w i) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨mem_univ _,by linarith [mul_nonneg ht.le (hv i)]⟩
    exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨j,by simp [hs j hvj],by simp [he]⟩

/-- Decompose a nonzero centered configuration into a centered positive
three-label measure and a centered remainder with strictly smaller support. -/
theorem exists_centered_weight_reduction {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hp : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (f : Fin 3 → Fin m) (a : Fin 3 → ℝ) (b : Fin m → ℝ),
      (∀ j, 0<w (f j)) ∧ (∀ j, 0<a j) ∧ (∑ j, a j • ξ (f j))=0 ∧
      (∀ i, 0≤b i) ∧ (∑ i, b i • ξ i)=0 ∧
      (∀ i, indexWeights f a i+b i=w i) ∧
      (univ.filter (fun i => 0<b i)).card < (univ.filter (fun i => 0<w i)).card := by
  classical
  obtain ⟨f,v,hf,hv,hm,hb⟩ := exists_centered_three_labels ξ w hw hp hc
  let q := indexWeights f v
  have hq (i) : 0≤q i := Finset.sum_nonneg (fun j _ => by
    split_ifs <;> first | exact (hv j).le | exact le_rfl)
  have hmass : ∑ i, q i=1 := by
    simpa only [smul_eq_mul,mul_one] using
      (indexWeights_smul_sum f v (fun _ => (1:ℝ))).trans (by simpa using hm)
  have hqpos : ∃ i, 0<q i := by
    by_contra! hh
    have hz i := le_antisymm (hh i) (hq i)
    simp [hz] at hmass
  have hsup (i) (hi : 0<q i) : 0<w i := by
    by_contra! hn
    have hne (j) : i≠f j := fun hj => (not_lt.mpr hn) (hj ▸ hf j)
    have hz : q i=0 := by simp [q,indexWeights,hne]
    linarith
  obtain ⟨t,ht,htw,hcard⟩ := exists_weight_scale w q hw hq hqpos hsup
  let a (j : Fin 3) := t*v j
  let b (i : Fin m) := w i-t*q i
  have hscale (i) : indexWeights f a i=t*q i := by
    unfold indexWeights
    change (∑ j, if i=f j then t*v j else 0) = t*∑ j, if i=f j then v j else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have ha : (∑ j, a j • ξ (f j))=0 := by simp only [a,mul_smul,←Finset.smul_sum,hb,smul_zero]
  have hqcenter : (∑ i, q i • ξ i)=0 := (indexWeights_smul_sum f v ξ).trans hb
  refine ⟨f,a,b,hf,fun j => mul_pos ht (hv j),ha,fun i => sub_nonneg.mpr (htw i),?_,?_,hcard⟩
  · simp only [b,sub_smul,Finset.sum_sub_distrib,mul_smul,←Finset.smul_sum,hc,hqcenter,smul_zero,sub_zero]
  · intro i
    simp only [hscale,b,add_sub_cancel]

end EHP
