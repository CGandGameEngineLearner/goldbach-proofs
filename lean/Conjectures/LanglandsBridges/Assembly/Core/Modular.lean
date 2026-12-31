import Conjectures.LanglandsBridges.Assembly.Core.BorelInverse
open MeasureTheory MeasureTheory.Measure
namespace LiuAssembly
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (K : Subgroup G)
    (μ : Measure G) [IsHaarMeasure μ]

def overlap (b : G) := {x | x ∈ K ∧ b⁻¹*x*b ∈ K}
def indexAt (b : G) := Nat.card (Set.range fun u : K => (↑(u.val * b) : G ⧸ K))

omit [MeasurableSpace G] [BorelSpace G] in
theorem open_overlap (ho : IsOpen (K : Set G)) (b : G) :
    IsOpen (overlap K b) :=
  ho.inter (ho.preimage (show Continuous (fun x => b⁻¹*x*b) by fun_prop))

theorem volume (ho : IsOpen (K : Set G)) (b : G) (hb : Small K b) :
    μ.real K = (indexAt K b : ℝ) * μ.real (overlap K b) := by
  classical
  let f (u : K) := (↑(u.val * b) : G ⧸ K)
  let :=  (show (Set.range f).Finite from hb).fintype
  choose r hr using fun i : Set.range f => i.property
  let S (i : Set.range f) := (fun x => (r i).val⁻¹*x) ⁻¹' overlap K b
  have mem (i : Set.range f) (x : G) :
      x ∈ S i ↔ x ∈ K ∧ (↑(x*b) : G ⧸ K) = i.val := by
    rw [← hr i]
    change ((r i).val⁻¹*x ∈ K ∧ b⁻¹*((r i).val⁻¹*x)*b ∈ K) ↔
      x ∈ K ∧ (↑(x*b) : G ⧸ K) = ↑((r i).val*b)
    rw [eq_comm (a := (↑(x*b) : G ⧸ K)),QuotientGroup.eq]
    simp only [mul_inv_rev,mul_assoc]
    exact and_congr_left fun _ => ⟨fun h => by simpa using K.mul_mem (r i).property h,
      fun h => K.mul_mem (K.inv_mem (r i).property) h⟩
  have cover : (⋃ i, S i) = K := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ => ((mem i x).mp h).1,
      fun h => ⟨⟨f ⟨x,h⟩,⟨⟨x,h⟩,rfl⟩⟩,(mem _ x).mpr ⟨h,rfl⟩⟩⟩
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext
      (((mem i x).mp hi).2.symm.trans ((mem j x).mp hj).2))
  have ms (i) : MeasurableSet (S i) :=
    (open_overlap K ho b).measurableSet.preimage (continuous_const.mul continuous_id).measurable
  have n (i) : μ (S i) = μ (overlap K b) :=
    measure_preimage_mul μ _ _
  have e := measure_iUnion dis ms (μ := μ)
  rw [cover,tsum_fintype] at e
  simp only [n,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  unfold Measure.real
  rw [e,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  simp [indexAt,Nat.card_eq_fintype_card,f]

variable [LocallyCompactSpace G] [InnerRegular μ]
theorem overlap_swap (ho : IsOpen (K : Set G)) (b : G) :
    μ.real (overlap K b) = (modularCharacterFun b : ℝ) * μ.real (overlap K b⁻¹) := by
  let S := (fun x => b⁻¹*x) ⁻¹' overlap K b⁻¹
  have hs : MeasurableSet S :=
    (open_overlap K ho _).measurableSet.preimage (continuous_const.mul continuous_id).measurable
  have h : (fun x => x*b) ⁻¹' S = overlap K b := by
    ext x
    simp [S,overlap, mul_assoc,and_comm]
  have he := congrArg (fun ν : Measure G => ν S) (map_right_mul_eq_modularCharacterFun_smul μ b)
  change (μ.map (· * b)) S = (modularCharacterFun b • μ) S at he
  rw [Measure.map_apply (show Measurable (fun x : G => x*b) from (continuous_id.mul continuous_const).measurable) hs,h,smul_apply,
    ENNReal.smul_def,smul_eq_mul] at he
  have hv : μ S = μ (overlap K b⁻¹) := measure_preimage_mul μ _ _
  unfold Measure.real
  rw [he,hv,ENNReal.toReal_mul]
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem index_modular [SecondCountableTopology G] (ho : IsOpen (K : Set G)) (hk : IsCompact (K : Set G)) (b : G) :
    (indexAt K b : ℝ) * (modularCharacterFun b : ℝ) = (indexAt K b⁻¹ : ℝ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haar
  have hp : ν.real K ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(ho.measure_pos ν ⟨1,K.one_mem⟩).ne',hk.measure_lt_top.ne⟩
  have h := volume K ν ho b (small K ho hk)
  have h' := volume K ν ho b⁻¹ (small K ho hk)
  rw [overlap_swap K ν ho,← mul_assoc] at h
  rw [h'] at hp
  exact mul_right_cancel₀ (right_ne_zero_of_mul hp) (h.symm.trans h')
section
variable {X : Type} [CommGroup X] {J : Subgroup G} (D : BorelData J X)
omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem BorelData.fromHaar [SecondCountableTopology D.B]
    (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hb : IsClosed (D.B : Set G))
    [LocallyCompactSpace D.B]
    (ht : ∀ b : D.B, (D.weight b).val ^ 2 = ((modularCharacterFun b : ℝ) : ℂ)) :
    D.HalfModulus := by
  intro b
  rw [ht]
  have hi := index_modular (J.subgroupOf D.B) (ho.preimage continuous_subtype_val)
    (hb.isClosedEmbedding_subtypeVal.isCompact_preimage hc) b
  change (indexAt (J.subgroupOf D.B) b : ℂ) * _ = (indexAt (J.subgroupOf D.B) b⁻¹ : ℂ)
  exact_mod_cast hi

def BorelData.Normalized : Prop :=
  D.HalfModulus ∨ (∃ (_ : SecondCountableTopology D.B) (_ : LocallyCompactSpace D.B),
    IsClosed (D.B : Set G) ∧
    ∀ b : D.B, (D.weight b).val ^ 2 = ((modularCharacterFun b : ℝ) : ℂ))

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
theorem BorelData.half_of_normalized (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G))
    (h : D.Normalized) : D.HalfModulus := by
  rcases h with h | ⟨_,_,hb,ht⟩
  · exact h
  · exact D.fromHaar ho hc hb ht
end
end
end LiuAssembly
#print axioms LiuAssembly.index_modular
#print axioms LiuAssembly.BorelData.fromHaar
#print axioms LiuAssembly.volume
#print axioms LiuAssembly.overlap_swap
