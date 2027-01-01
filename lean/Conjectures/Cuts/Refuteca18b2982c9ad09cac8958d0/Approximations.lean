import Mathlib

namespace TS
open Filter Topology
noncomputable section

variable {F E : Type} [Field F] [Field E] [TopologicalSpace E] [IsTopologicalDivisionRing E]
    [T1Space E] (f : F →+* E) (O : ValuationSubring E)

private theorem approx_unit (ho : IsOpen (O : Set E))
    (x : E) (hx : x ∈ closure (Set.range f)) (hn : x ≠ 0) :
    ∃ a : F, f a ≠ 0 ∧ x / f a ∈ O ∧ f a / x ∈ O := by
  have s : x / x ∈ O := by rw [div_self hn]; exact O.one_mem
  have hnear : ∀ᶠ y : E in 𝓝 x, y ≠ 0 ∧ x / y ∈ O ∧ y / x ∈ O := by
    apply Filter.Eventually.and (eventually_ne_nhds hn)
    apply Filter.Eventually.and
    · exact (continuousAt_const.div continuousAt_id hn) (ho.mem_nhds s)
    · exact (continuousAt_id.div continuousAt_const hn) (ho.mem_nhds s)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hnear).exists
  exact ⟨a,ha⟩

private theorem approx_mod (ho : IsOpen (O : Set E))
    (t : E) (ht : t ≠ 0) (x : E) (hx : x ∈ closure (Set.range f)) (hxO : x ∈ O) :
    ∃ a : F, f a ∈ O ∧ (x - f a) / t ∈ O := by
  have hs : (x - x) / t ∈ O := by rw [sub_self,zero_div]; exact O.zero_mem
  have hnear : ∀ᶠ y : E in 𝓝 x, y ∈ O ∧ (x - y) / t ∈ O := by
    apply Filter.Eventually.and (ho.mem_nhds hxO)
    exact ((continuousAt_const.sub continuousAt_id).div continuousAt_const ht) (ho.mem_nhds hs)
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hnear).exists
  exact ⟨a,ha⟩

private theorem lift_decomp (v : ValuationSubring F)
    (ho : IsOpen (O : Set E)) (hf : ∀ a, f a ∈ O ↔ a ∈ v)
    (π : F) (h4 : ∀ x : F, x ≠ 0 → ∃ a : ℤ, x / π ^ a ∈ v ∧ (x / π ^ a)⁻¹ ∈ v)
    (x : E) (hx : x ∈ closure (Set.range f)) (hn : x ≠ 0) :
    ∃ a : ℤ, x / (f π) ^ a ∈ O ∧ (x / (f π) ^ a)⁻¹ ∈ O := by
  obtain ⟨y,hy,h1,h2⟩ := approx_unit f O ho x hx hn
  obtain ⟨a,ha,hb⟩ := h4 y (fun e => hy (by rw [e,map_zero]))
  have hx1 := (hf _).mpr ha
  have hx2 := (hf _).mpr hb
  rw [map_div₀,map_zpow₀] at hx1
  rw [map_inv₀,map_div₀,map_zpow₀] at hx2
  refine ⟨a,?_,?_⟩
  · simpa only [div_mul_div_cancel₀ hy] using O.mul_mem _ _ h1 hx1
  · rw [inv_div]
    rw [inv_div] at hx2
    simpa only [div_mul_div_cancel₀ hy] using O.mul_mem _ _ hx2 h2

private theorem lift_divisor (v : ValuationSubring F)
    (ho : IsOpen (O : Set E)) (hf : ∀ a, f a ∈ O ↔ a ∈ v)
    (π : F) (h5 : ∀ a : F, a ∈ v → a⁻¹ ∉ v → a / π ∈ v)
    (x : E) (hx : x ∈ closure (Set.range f)) (hxO : x ∈ O) (hn : x ≠ 0) (hu : x⁻¹ ∉ O) :
    x / f π ∈ O := by
  obtain ⟨y,hy,h1,h2⟩ := approx_unit f O ho x hx hn
  have hyO : f y ∈ O := by simpa only [div_mul_cancel₀ _ hn] using O.mul_mem _ _ h2 hxO
  have hyi : y⁻¹ ∉ v := by
    intro he
    have hh := (hf _).mpr he
    rw [map_inv₀] at hh
    apply hu
    simpa only [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hy,one_mul] using O.mul_mem _ _ hh h2
  have hq := (hf _).mpr (h5 y ((hf _).mp hyO) hyi)
  rw [map_div₀] at hq
  simpa only [div_mul_div_cancel₀ hy] using O.mul_mem _ _ h1 hq

private theorem lift_code (v : ValuationSubring F) [Finite (IsLocalRing.ResidueField v)]
    (ho : IsOpen (O : Set E)) (hf : ∀ a, f a ∈ O ↔ a ∈ v)
    (π : F) (ht : f π ≠ 0) (h5 : ∀ a : F, a ∈ v → a⁻¹ ∉ v → a / π ∈ v) :
    ∃ (ι : Type) (_ : Finite ι) (code : E → ι), ∀ x ∈ closure (Set.range f), x ∈ O →
      ∀ y ∈ closure (Set.range f), y ∈ O → code x = code y → (x-y) / f π ∈ O := by
  classical
  have hs (x : E) : ∃ a : v, x ∈ closure (Set.range f) → x ∈ O → (x-f a.val) / f π ∈ O := by
    by_cases h : x ∈ closure (Set.range f) ∧ x ∈ O
    · obtain ⟨a,ha,hd⟩ := approx_mod f O ho (f π) ht x h.1 h.2
      exact ⟨⟨a,(hf _).mp ha⟩,fun _ _ => hd⟩
    · exact ⟨0,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose a ha using hs
  refine ⟨IsLocalRing.ResidueField v,inferInstance,fun x => IsLocalRing.residue v (a x),?_⟩
  intro x hx hxo y hy hyo he
  have hi : (a x - a y).val ∈ v.nonunits := by
    rw [ValuationSubring.coe_mem_nonunits_iff,← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero]
    exact he
  have hd : (a x - a y).val / π ∈ v := by
    rcases v.mem_nonunits_iff_or.mp hi with hz|hu
    · rw [hz,zero_div]
      exact v.zero_mem
    · exact h5 _ (a x - a y).property hu
  have hg := (hf _).mpr hd
  change f ((↑(a x) - ↑(a y)) / π) ∈ O at hg
  rw [map_div₀,map_sub] at hg
  have hall := O.toSubring.sub_mem (O.toSubring.add_mem (ha x hx hxo) hg) (ha y hy hyo)
  rw [← add_div,← sub_div,sub_add_sub_cancel,sub_sub_sub_cancel_right] at hall
  exact hall

set_option maxHeartbeats 400000 in
theorem approx {F : Type} [Field F] (v : ValuationSubring F)
    [Finite (IsLocalRing.ResidueField v)] (V : ValuationSubring (AlgebraicClosure F))
    (π : F) (hV : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (h1 : π ∈ v) (h2 : π ≠ 0) (h3 : π⁻¹ ∉ v)
    (h4 : ∀ x : F, x ≠ 0 → ∃ a : ℤ, x / π ^ a ∈ v ∧ (x / π ^ a)⁻¹ ∈ v)
    (h5 : ∀ x : F, x ∈ v → x⁻¹ ∉ v → x / π ∈ v) : (by
  classical
  exact
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x: B => (↑(WithVal.toVal V.valuation x): E)
    let base := closure (Set.range fun x: F => inc (algebraMap F B x))
    ∃ t : E, t∈base ∧ t ≠ 0 ∧ t∈O ∧ t⁻¹ ∉ O ∧
      (∀ x∈base,(x∈O ∧ (x=0 ∨ x⁻¹ ∉ O)) ↔ ∃ y∈base, y∈O ∧ x=t*y) ∧
      (∀ x ∈ base, x ≠ 0 → ∃ a : ℤ, x / t ^ a ∈ O ∧ (x / t ^ a)⁻¹ ∈ O) ∧
      ∃ (ι : Type) (_ : Finite ι) (code : E → ι), ∀ x ∈ base, x ∈ O →
        ∀ y ∈ base, y ∈ O → code x = code y → (x-y)/t ∈ O) := by
  classical
  intro B E O inc base
  let f : F →+* E := UniformSpace.Completion.coeRingHom.comp
    ((WithVal.equiv V.valuation).symm.toRingHom.comp (algebraMap F B))
  have hf (a : F) : f a ∈ O ↔ a ∈ v := by
    change Valued.v (↑(WithVal.toVal V.valuation (algebraMap F B a)) : E) ≤ 1 ↔ a ∈ v
    rw [Valued.valuedCompletion_apply,WithVal.valued_toVal,V.valuation_le_one_iff,← hV]
    rfl
  have ho : IsOpen (O : Set E) := Valued.isOpen_valuationSubring E
  have ht : f π ≠ 0 := fun he => h2 (f.injective (he.trans (map_zero f).symm))
  have hn : (f π)⁻¹ ∉ O := by rw [← map_inv₀,hf]; exact h3
  have hb : f π ∈ base := subset_closure ⟨π,rfl⟩
  refine ⟨f π,hb,ht,(hf _).mpr h1,hn,?_,lift_decomp f O v ho hf π h4,lift_code f O v ho hf π ht h5⟩
  intro x hx
  constructor
  · rintro ⟨hxO,h⟩
    refine ⟨x / f π, f.fieldRange.topologicalClosure.div_mem hx hb,?_,(mul_div_cancel₀ x ht).symm⟩
    by_cases hz : x = 0
    · rw [hz,zero_div]
      exact O.zero_mem
    exact lift_divisor f O v ho hf π h5 x hx hxO hz (h.resolve_left hz)
  · rintro ⟨y,hy,hyO,rfl⟩
    refine ⟨O.mul_mem _ _ ((hf _).mpr h1) hyO,?_⟩
    by_cases hz : y = 0
    · exact Or.inl (by rw [hz,mul_zero])
    right
    intro h
    apply hn
    simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hz,one_mul] using O.mul_mem _ _ hyO h

end
end TS
