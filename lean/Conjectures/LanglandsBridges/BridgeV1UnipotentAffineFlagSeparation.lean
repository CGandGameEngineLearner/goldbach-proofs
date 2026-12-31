import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV1UnipotentAffineFlagSeparation : (by
  classical
  exact
    ∀ (G N A V : Type) [Group G] [Group N] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace N] [CommRing A] [IsReduced A] [AddCommGroup V] [Module A V]
      [TopologicalSpace V] [T2Space V] (p : ℕ) [Fact p.Prime] [CharP A p]
      (P Γ : Subgroup G) (Λ : Subgroup N) (e : N →* G)
      (ρ : Representation A G V) (v : V) (S : Set V),
      Function.Injective (fun c : A => c • v) →
      (∀ g : G, g ∈ P ↔ ∃ c : A, ρ g v = c • v) →
      Continuous (fun g => ρ g v) → Continuous e →
      (∀ n : N, ∃ k : ℕ, e n ^ (p^k) = 1) →
      (∀ n ∈ Λ, e n ∈ Γ) → IsClosed S → IsDiscrete S → (∀ g ∈ Γ, ρ g v ∈ S) →
      (∀ g : G, ∀ n : N, ∀ c : A, ρ (g * e n * g⁻¹) v = c • v → c = 1) ∧
      ∀ w : ↥Γ,
        let f := fun x : N => ρ (e x * w.val⁻¹) v
        Continuous f ∧ (∀ x y, f x = f y ↔ w.val * e (x⁻¹*y) * w.val⁻¹ ∈ P) ∧
        (∀ x ∈ Λ, f x ∈ S) ∧
        ∀ C : Set N, IsCompact C → (S ∩ f '' C).Finite) := by
  classical
  intro G N A V _ _ _ _ _ _ _ _ _ _ _ p _ _ P Γ Λ e ρ v S inj hp cr ce un hΛ cl ds hs
  have fix (g : G) (n : N) (c : A) (h : ρ (g * e n * g⁻¹) v = c • v) : c = 1 := by
    obtain ⟨k,hk⟩ := un n
    have pow (m : ℕ) : ρ ((g * e n * g⁻¹)^m) v = c^m • v := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ,map_mul,Module.End.mul_apply,h,map_smul,ih,smul_smul,pow_succ']
    apply iterateFrobenius_inj A p k
    apply inj
    have t := pow (p^k)
    simpa [conj_pow,hk,iterateFrobenius_def] using t.symm
  refine ⟨fix,?_⟩
  intro w f
  have cf : Continuous f := cr.comp (ce.mul continuous_const)
  refine ⟨cf,?_,fun x hx => hs _ (Γ.mul_mem (hΛ x hx) (Γ.inv_mem w.property)),?_⟩
  · intro x y
    let a := e x * w.val⁻¹
    let b := e y * w.val⁻¹
    have eq : w.val * e (x⁻¹*y) * w.val⁻¹ = a⁻¹*b := by
      simp [a,b,mul_assoc]
    rw [hp]
    constructor
    · intro h
      refine ⟨1,?_⟩
      change ρ a v = ρ b v at h
      rw [eq,map_mul,Module.End.mul_apply,← h,← Module.End.mul_apply,← map_mul,inv_mul_cancel]
      simp
    · rintro ⟨c,h⟩
      rw [fix _ _ _ h,one_smul,eq] at h
      change ρ a v = ρ b v
      have q := congrArg (ρ a) h
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at q
      exact q.symm
  · intro C hc
    exact ((hc.image cf).inter_left cl).finite (ds.mono Set.inter_subset_left)
