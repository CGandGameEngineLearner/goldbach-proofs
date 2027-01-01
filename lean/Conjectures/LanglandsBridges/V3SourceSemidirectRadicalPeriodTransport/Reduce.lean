import Mathlib

namespace SD

private theorem reduceOpen {E A : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [TopologicalSpace A] (Ξ : Subgroup E) (P : A → E)
    (ho : IsOpenMap P)
    (hu : ∀ z w, P z * (P w)⁻¹ ∈ Ξ → z = w)
    (hex : ∀ x, ∃ z, x * (P z)⁻¹ ∈ Ξ) :
    Function.Injective P ∧ ∃ R : E → A, Continuous R ∧ (∀ z, R (P z) = z) ∧
      (∀ x, x * (P (R x))⁻¹ ∈ Ξ) ∧ (∀ x y, R x = R y ↔ x*y⁻¹ ∈ Ξ) := by
  classical
  choose R hr using hex
  have hrp (z) : R (P z) = z := (hu _ _ (hr (P z))).symm
  have iffR (x y) : R x = R y ↔ x * y⁻¹ ∈ Ξ := by
    constructor
    · intro h
      have hx := hr x
      rw [h] at hx
      have e := Ξ.mul_mem hx (Ξ.inv_mem (hr y))
      rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at e
    · intro h
      apply hu
      have e := Ξ.mul_mem (Ξ.inv_mem (hr x)) (Ξ.mul_mem h (hr y))
      rwa [mul_inv_rev,inv_inv,mul_assoc x,inv_mul_cancel_left,← mul_assoc,inv_mul_cancel_right] at e
  refine ⟨Function.LeftInverse.injective hrp,R,continuous_def.mpr ?_,hrp,hr,iffR⟩
  intro S hS
  have eq : R ⁻¹' S = ⋃ t : Ξ, (fun x => t.val⁻¹ * x) ⁻¹' (P '' S) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion.mpr ⟨⟨_,hr x⟩, R x,hx,?_⟩
      change P (R x) = (x * (P (R x))⁻¹)⁻¹ * x
      group
    · intro hx
      obtain ⟨t,z,hz,e⟩ := Set.mem_iUnion.mp hx
      have h : R x = z := by
        rw [← hrp z]
        apply (iffR _ _).mpr
        change P z = t.val⁻¹ * x at e
        rw [e,mul_inv_rev,inv_inv,mul_inv_cancel_left]
        exact t.property
      exact show R x ∈ S from h.symm ▸ hz
  rw [eq]
  exact isOpen_iUnion fun t => (ho S hS).preimage (continuous_const.mul continuous_id)

set_option maxHeartbeats 400000 in
theorem reduce : (by
  classical
  exact
    ∀ (N H E : Type) [Group N] [Group H] [Group E]
      [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N] [LocallyCompactSpace N]
      [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
      [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (Γ U : Subgroup N) (Λ V : Subgroup H) (Ξ : Subgroup E) (C : Set N) (F : Set H)
      (m : MeasureTheory.Measure N) (n : MeasureTheory.Measure H)
      [MeasureTheory.Measure.IsHaarMeasure m] [MeasureTheory.Measure.IsMulRightInvariant m]
      [MeasureTheory.Measure.IsHaarMeasure n] [MeasureTheory.Measure.IsMulRightInvariant n]
      (i : N →* E) (j : H →* E) (e : N × H ≃ₜ E),
    let chart := fun {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      (L : Subgroup G) (D : Set G) (r : G → D) (μ : MeasureTheory.Measure D) =>
      IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ d : D, r d.val = d) ∧
      (∀ x, x * (r x).val⁻¹ ∈ L) ∧ (∀ x y, r x = r y ↔ x*y⁻¹ ∈ L) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ a : G, MeasureTheory.MeasurePreserving (fun d : D => r (d.val*a)) μ μ
    IsClosed (Γ : Set N) → IsOpen (U : Set N) → IsCompact (U : Set N) → Γ ⊓ U = ⊥ →
    IsCompact C → (∀ x : N, ∃ γ ∈ Γ, ∃ c ∈ C, x = γ*c) →
    IsClosed (Λ : Set H) → IsOpen (V : Set H) → IsCompact (V : Set H) → Λ ⊓ V = ⊥ →
    IsCompact F → (∀ y : H, ∃ l₀ ∈ Λ, ∃ c ∈ F, y = l₀*c) →
    (∀ x y, e (x,y) = i x * j y) →
    (∀ y x, ∃ z, j y * i x * (j y)⁻¹ = i z) →
    (∀ x y, i x * j y ∈ Ξ ↔ x ∈ Γ ∧ y ∈ Λ) →
    ∀ (D : Set N) (r : N → D) (μ : MeasureTheory.Measure D)
      (B : Set H) (s : H → B) (ν : MeasureTheory.Measure B),
      chart Γ D r μ → chart Λ B s ν →
      let P := fun z : ↥D × ↥B => i z.1.val * j z.2.val
      IsOpen (Set.range P) ∧ IsCompact (Set.range P) ∧ Function.Injective P ∧
      ∃ R : E → (↥D × ↥B), Continuous R ∧ (∀ z, R (P z) = z) ∧
        (∀ x, x * (P (R x))⁻¹ ∈ Ξ) ∧ (∀ x y, R x = R y ↔ x*y⁻¹ ∈ Ξ)) := by
  classical
  intro N H E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ U Λ V Ξ C F m n _ _ _ _
    i j e chart _ _ _ _ _ _ _ _ _ _ _ _ he hn hΞ D r μ B s ν hD hB P
  obtain ⟨od,cd,_,rd,rdm,rdq,_⟩ := hD
  obtain ⟨ob,cb,_,sb,sbm,sbq,_⟩ := hB
  have ep : P = e ∘ Prod.map (fun z : ↥D => z.val) (fun u : ↥B => u.val) :=
    funext fun z => (he z.1.val z.2.val).symm
  have op : IsOpenMap P := by
    rw [ep]
    exact e.isOpenMap.comp (od.isOpenMap_subtype_val.prodMap ob.isOpenMap_subtype_val)
  have cp : Continuous P := by
    rw [ep]
    exact e.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp cd
  letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp cb
  refine ⟨op.isOpen_range,isCompact_range cp,reduceOpen Ξ P op ?_ ?_⟩
  · rintro ⟨x,y⟩ ⟨w,v⟩ h
    change i x.val * j y.val * (i w.val * j v.val)⁻¹ ∈ Ξ at h
    obtain ⟨u,hu⟩ := hn (y.val * v.val⁻¹) w.val⁻¹
    have hh : i (x.val * u) * j (y.val * v.val⁻¹) ∈ Ξ := by
      rw [map_mul,← hu]
      rw [map_mul j,map_inv j,map_inv i]
      convert h using 1
      group
    have hyv : y = v := by
      have hh' := (sbq y.val v.val).mpr ((hΞ _ _).mp hh).2
      rwa [sb,sb] at hh'
    subst v
    have hxx : i (x.val * w.val⁻¹) * j 1 ∈ Ξ := by
      rw [map_mul,map_inv,map_one,mul_one]
      rwa [mul_inv_rev,mul_assoc,mul_inv_cancel_left] at h
    have hx := (rdq x.val w.val).mpr ((hΞ _ _).mp hxx).1
    rw [rd,rd] at hx
    rw [hx]
  intro x
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  let l := b * (s b).val⁻¹
  obtain ⟨u,hu⟩ := hn l⁻¹ a
  rw [map_inv,inv_inv] at hu
  refine ⟨(r u,s b),?_⟩
  have hj : j l ∈ Ξ := by
    simpa using (hΞ 1 l).mpr ⟨Γ.one_mem,sbm b⟩
  have hi : i (u * (r u).val⁻¹) ∈ Ξ := by
    simpa using (hΞ _ 1).mpr ⟨rdm u,Λ.one_mem⟩
  change e (a,b) * (i (r u).val * j (s b).val)⁻¹ ∈ Ξ
  rw [he]
  have hprod := Ξ.mul_mem hj hi
  rw [map_mul i,map_inv i,← hu] at hprod
  dsimp only [l] at hprod
  rw [map_mul j,map_inv j] at hprod
  convert hprod using 1
  group

end SD

