import Conjectures.LanglandsBridges.Assembly.FinitePlaces
open IsDedekindDomain Filter
namespace DanusWeil
namespace Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
attribute [local instance] Subgroup.is_normal_topologicalClosure

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable (J : Type) [Finite J] (u : J → ValuationSubring (AlgebraicClosure F))
noncomputable def place : HeightOneSpectrum R ⊕ J → ValuationSubring (AlgebraicClosure F) :=
  Sum.elim (above F R) u
theorem poles (x : F) : ∀ᶠ i in cofinite,
    (place F R J u i).valuation (algebraMap F _ x) ≤ 1 := by
  have h := finite_poles F R x
  rw [eventually_cofinite] at h ⊢
  apply ((h.image (Sum.inl : HeightOneSpectrum R → HeightOneSpectrum R ⊕ J)).union
    (Set.finite_range (Sum.inr : J → HeightOneSpectrum R ⊕ J))).subset
  rintro (i|j) hi
  · exact Or.inl ⟨i,hi,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

theorem places_transfer : (by
  classical
  exact
    ∀ (A B C D : Type)
      (full : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
      [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set (HeightOneSpectrum R ⊕ J))
      (r : (W k F) →* A) (a : (W k F) →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (H : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B) (φ : (HeightOneSpectrum R ⊕ J) → (W k F)) (s : (HeightOneSpectrum R ⊕ J) → A),
      let I := inertia k F (fun i => (place F R J u i).valuation)
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
      let N := (Subgroup.normalClosure {w : W k F | ∃ v ∈ U, w ∈ I v}).topologicalClosure
      let π := QuotientGroup.mk' N
      let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
        ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
          (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
      (Sᶜ).Finite → S ⊆ Uπ →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      Continuous a → Continuous r → Continuous f →
      (∀ v ∈ Uπ, I v ≤ r.ker) →
      (∀ w, p (r w) = q (b w)) →
      (∀ x, q (f x) = 1) →
      Monotone H → (∀ y, ∃ n, y ∈ H n) →
      (∃ n, ∀ w, r w ∈ E n) → (∀ n, ∃ m, ∀ x ∈ E n, f x ∈ H m) →
      (∀ w, pair w ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red (L.map (MonoidHom.fst A B)) Ua →
      b (Classical.choose (weil_degree k F full).2) ∈ T →
      (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
      (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
        ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
      (∀ w, tt (b w) = b w) →
      (∀ h : ↥L →* B, (∀ x, h x = eval x.val) →
        ∀ x : ↥L, tt (h x) = eval (ss x.val.1,tt x.val.2)) →
      (∀ v ∈ Uπ, ss (r (φ v)) = s v) →
      (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' ((deg k F).ker : Set (W k F))).Finite ∧
      red L (Ua ×ˢ Ub) ∧
      ∃ (c ρ : ((W k F) ⧸ N) →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ H n ∧ ρ y ∈ H n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, tt (ρ (π (φ v))) = f (s v) * c (π (φ v)))) := by
  classical
  intro A B C D full _ _ _ _ _ _ _ _ _ _ _ S Uπ r a ι p q f L T Ua Ub E H ss tt φ s I b pair ev U N π red
    hS hU hC ha hr hf hin hcomp hq hH hB he hbound hL hmul hred hT hpow hcover htt heval hss
  exact arithmetic_transfer k F _ A B C D full S Uπ _ (fun i => (place F R J u i).valuation) r a ι p q f L T Ua Ub E H ss tt φ s
    hS hU (poles F R J u) hC ha hr hf hin hcomp hq hH hB he hbound
    hL hmul hred hT hpow hcover htt heval hss
#print axioms places_transfer
end Places
end DanusWeil
