import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV2CentralCoverCuspidalDescent : (by
  classical
  exact
    ∀ (E G : Type) [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
      [IsTopologicalGroup E] [IsTopologicalGroup G]
      (p : E →* G) (Γ K : Subgroup E) (D J : Subgroup G)
      (S : Set E) (f : E → ℂ),
    Function.Surjective p → Topology.IsQuotientMap p →
    Γ.map p = D → K.map p = J → p.ker ≤ Subgroup.center E →
    p.ker ≤ (Subgroup.closure
      (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S)).topologicalClosure →
    f ≠ 0 → IsLocallyConstant f →
    (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) →
    (∀ k ∈ K, ∀ x, f (x*k) = f x) →
    (∀ z ∈ S, ∀ x, f (x*z) = f x) →
    ∃ h : G → ℂ, h ≠ 0 ∧ IsLocallyConstant h ∧ h ∘ p = f ∧
      (∀ a ∈ D, ∀ x, h (a*x) = h x) ∧
      (∀ j ∈ J, ∀ x, h (x*j) = h x) ∧
      (∀ (n : ℕ) (r : Fin n → E) (c : Fin n → ℂ) (b : ℂ),
        (∀ x, ∑ i, c i * f (x*r i) = b * f x) ↔
        (∀ x, ∑ i, c i * h (x*p (r i)) = b * h x)) ∧
      (∀ (A B : Type) [MeasurableSpace A] [MeasurableSpace B]
        (μ : MeasureTheory.Measure A) (ν : MeasureTheory.Measure B)
        (q : A → B) (u : A → E) (v : B → G),
        MeasureTheory.MeasurePreserving q μ ν →
        (∀ a, p (u a) = v (q a)) →
        (∀ x, MeasureTheory.Integrable (fun b => h (v b*x)) ν) →
        ((∀ x, (∫ a, f (u a*x) ∂μ) = 0) ↔
        (∀ x, (∫ b, h (v b*x) ∂ν) = 0))) ∧
      (∀ g : G → ℂ, g ∘ p = f → g = h)) := by
  classical
  intro E G _ _ _ _ _ _ p Γ K D J S f hs hq hΓ hK hZ hcl hf hlc hfΓ hfK hfS
  let H : Subgroup E :=
    { carrier := {z | ∀ x, f (x*z) = f x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha x => by
        have h1 := ha (x * a⁻¹)
        rw [inv_mul_cancel_right] at h1
        exact h1.symm }
  have hHc : IsClosed (H : Set E) := by
    have h1 : (H : Set E) = ⋂ x, (fun z => x * z) ⁻¹' (f ⁻¹' {f x}) := by
      ext z
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [h1]
    exact isClosed_iInter fun x => (hlc.isClosed_fiber (f x)).preimage (continuous_const_mul x)
  have hker : p.ker ≤ H := by
    refine hcl.trans (Subgroup.topologicalClosure_minimal _ ?_ hHc)
    rw [Subgroup.closure_le]
    rintro z ((hz | hz) | hz)
    · intro x
      rw [Subgroup.mem_center_iff.1 (hZ hz.2) x]
      exact hfΓ z hz.1 x
    · exact hfK z hz
    · exact hfS z hz
  choose s hsp using hs
  let h : G → ℂ := fun g => f (s g)
  have hh : ∀ x, h (p x) = f x := by
    intro x
    have h1 : x⁻¹ * s (p x) ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsp, inv_mul_cancel]
    have h2 := hker h1 x
    rw [mul_inv_cancel_left] at h2
    exact h2
  have hhp : h ∘ p = f := funext hh
  refine ⟨h, ?_, ?_, hhp, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hf
    rw [← hhp, h0]
    rfl
  · intro A
    rw [← hq.isOpen_preimage, ← Set.preimage_comp, hhp]
    exact hlc A
  · intro a ha x
    rw [← hΓ] at ha
    obtain ⟨γ, hγ, rfl⟩ := ha
    obtain ⟨y, rfl⟩ : ∃ y, p y = x := ⟨_, hsp x⟩
    show h (p γ * p y) = _
    rw [← map_mul, hh, hh, hfΓ γ hγ]
  · intro a ha x
    rw [← hK] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    obtain ⟨y, rfl⟩ : ∃ y, p y = x := ⟨_, hsp x⟩
    show h (p y * p k) = _
    rw [← map_mul, hh, hh, hfK k hk]
  · intro n r c b
    have h1 : ∀ x, (∑ i, c i * h (p x * p (r i))) = ∑ i, c i * f (x * r i) := fun x =>
      Finset.sum_congr rfl fun i _ => by rw [← map_mul, hh]
    constructor
    · intro h2 x
      obtain ⟨y, rfl⟩ : ∃ y, p y = x := ⟨_, hsp x⟩
      rw [h1, hh, h2]
    · intro h2 x
      rw [← h1, ← hh, h2]
  · intro A B _ _ μ ν q u v hqm huv hint
    have h1 : ∀ x, (∫ a, f (u a * x) ∂μ) = ∫ b, h (v b * p x) ∂ν := by
      intro x
      have h2 := MeasureTheory.integral_map (μ := μ) hqm.measurable.aemeasurable
        (f := fun b => h (v b * p x)) (by
          rw [hqm.map_eq]
          exact (hint (p x)).aestronglyMeasurable)
      rw [hqm.map_eq] at h2
      rw [h2]
      congr 1
      funext a
      rw [← huv, ← map_mul, hh]
    constructor
    · intro h2 x
      obtain ⟨y, rfl⟩ : ∃ y, p y = x := ⟨_, hsp x⟩
      rw [← h1, h2]
    · intro h2 x
      rw [h1, h2]
  · intro g hg
    funext x
    obtain ⟨y, rfl⟩ : ∃ y, p y = x := ⟨_, hsp x⟩
    rw [hh, ← hg]
    rfl
