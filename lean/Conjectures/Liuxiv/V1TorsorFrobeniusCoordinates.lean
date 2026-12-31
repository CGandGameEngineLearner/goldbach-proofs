import Mathlib

theorem Conjectures.Liuxiv.V1TorsorFrobeniusCoordinates : (∀ (K Ω A G : Type) [Field K] [Fintype K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [Group G] [Fintype G] [DecidableEq G]
    (ρ : G →* (A ≃ₐ[K] A)),
  Module.finrank K A = Fintype.card G →
  (∃ (n : ℕ) (x y : Fin n → A), ∀ g : G,
    (∑ i, x i * ρ g (y i)) = if g = 1 then 1 else 0) →
  let q := Fintype.card K
  let X := A →ₐ[K] Ω
  let fr := fun (φ : X) (s : G) => ∀ a, φ a ^ q = φ (ρ s a)
  Nonempty X ∧
  ∀ φ : X,
    (∀ θ : X, ∃! g : G, ∀ a, θ a = φ (ρ g a)) ∧
    ∃! s : G, fr φ s ∧
      (∀ u : G → Ω, (∀ g, u g ^ q = u (s*g)) →
        ∃! a : A, ∀ g, φ (ρ g a) = u g) ∧
      ∀ θ : X, ∀ g : G, (∀ a, θ a = φ (ρ g a)) → fr θ (g⁻¹*s*g)) := by
  classical
  intro K Ω A G _ _ _ _ _ _ _ _ _ _ _ ρ hdim hxy q X fr
  obtain ⟨n, x, y, hxy⟩ := hxy
  have hq : 1 < q := Fintype.one_lt_card
  have hor : ∀ (φ : X) (h g : G), ∑ i, φ (ρ h (x i)) * φ (ρ g (y i)) = if h = g then 1 else 0 := by
    intro φ h g
    have h1 := congrArg (fun z => φ (ρ h z)) (hxy (h⁻¹ * g))
    simp only [map_sum, map_mul] at h1
    have h2 : ∀ z, ρ h ((ρ h⁻¹ * ρ g) z) = ρ g z := by
      intro z
      rw [← map_mul, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
    simp only [h2] at h1
    rw [h1]
    by_cases e : h = g
    · subst e; simp
    · have : h⁻¹ * g ≠ 1 := fun h' => e (inv_mul_eq_one.1 h')
      simp [e, this]
  have hinj : ∀ (φ : X) (h g : G), (∀ a, φ (ρ h a) = φ (ρ g a)) → h = g := by
    intro φ h g hh
    by_contra hne
    have h1 := hor φ h g
    have h2 := hor φ g g
    rw [if_neg hne] at h1
    rw [if_pos rfl] at h2
    simp only [hh] at h1
    exact zero_ne_one (h1.symm.trans h2)
  have hnt : Nontrivial A := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [hdim]; exact Fintype.card_pos
  have hne : Nonempty X := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    exact ⟨(IsAlgClosed.lift (R := K) (S := A ⧸ m) (M := Ω)).comp (Ideal.Quotient.mkₐ K m)⟩
  refine ⟨hne, ?_⟩
  intro φ
  have hφK : ∀ k : K, φ (algebraMap K A k) = algebraMap K Ω k := fun k =>
    AlgHom.commutes (show A →ₐ[K] Ω from φ) k
  have hsurj : ∀ θ : X, ∃ g : G, ∀ a, θ a = φ (ρ g a) := by
    have hfin : Finite X := (linearIndependent_algHom_toLinearMap K A Ω).finite
    let F : G → X := fun g => φ.comp (ρ g).toAlgHom
    have hF : Function.Injective F := fun h g e => hinj φ h g fun a => DFunLike.congr_fun e a
    have hc : Nat.card X ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card (α := G), ← hdim]
      exact card_algHom_le_finrank K A Ω
    have hb : Function.Bijective F := hF.bijective_of_nat_card_le hc
    intro θ
    obtain ⟨g, hg⟩ := hb.2 θ
    exact ⟨g, fun a => (DFunLike.congr_fun hg a).symm⟩
  refine ⟨fun θ => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hsurj θ
    exact ⟨g, hg, fun h hh => hinj φ h g fun a => (hh a).symm.trans (hg a)⟩
  obtain ⟨s, hs⟩ := hsurj ((FiniteField.frobeniusAlgHom K Ω).comp φ)
  have hs' : ∀ a, φ a ^ q = φ (ρ s a) := hs
  refine ⟨s, ⟨hs', ?_, ?_⟩, fun t ht => hinj φ t s fun a => (ht.1 a).symm.trans (hs' a)⟩
  · intro u hu
    let e : Module.Basis G K A :=
      (Module.finBasis K A).reindex ((finCongr hdim).trans (Fintype.equivFin G).symm)
    let P : Matrix G G Ω := fun g j => φ (ρ g (e j))
    let Q : Matrix G G Ω := fun j g => ∑ i, algebraMap K Ω (e.repr (x i) j) * φ (ρ g (y i))
    have hexp : ∀ (g : G) (a : A), ∑ j, φ (ρ g (e j)) * algebraMap K Ω (e.repr a j) = φ (ρ g a) := by
      intro g a
      conv_rhs => rw [← e.sum_repr a]
      simp only [map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes, hφK]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hPQ : P * Q = 1 := by
      ext h g
      rw [Matrix.mul_apply, Matrix.one_apply, ← hor φ h g]
      simp only [P, Q, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hexp h (x i), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
    have hPinj : ∀ c d : G → Ω, P.mulVec c = P.mulVec d → c = d := by
      intro c d h
      have := congrArg Q.mulVec h
      simpa [Matrix.mulVec_mulVec, hQP] using this
    let c : G → Ω := Q.mulVec u
    have hc : P.mulVec c = u := by simp [c, Matrix.mulVec_mulVec, hPQ]
    have hcq : (fun j => c j ^ q) = c := by
      apply hPinj
      have key : ∀ g, P.mulVec (fun j => c j ^ q) (s * g) = P.mulVec c (s * g) := by
        intro g
        rw [hc, ← hu g, ← hc]
        have h1 := map_sum (FiniteField.frobeniusAlgHom K Ω) (fun j => P g j * c j) Finset.univ
        have h2 : (∑ j, P g j * c j) ^ q = ∑ j, (P g j * c j) ^ q := h1
        simp only [Matrix.mulVec, dotProduct]
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        congr 1
        simp only [P]
        rw [hs', ← AlgEquiv.mul_apply, ← map_mul]
      funext g
      have := key (s⁻¹ * g)
      rwa [mul_inv_cancel_left] at this
    have hK : ∀ z : Ω, z ^ q = z → ∃ k : K, algebraMap K Ω k = z := by
      intro z hz
      let p : Polynomial Ω := Polynomial.X ^ q - Polynomial.X
      have hp : p.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq hq
      have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero hq
      have hroot : ∀ w : Ω, w ^ q = w → w ∈ p.roots.toFinset := by
        intro w hw
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        simp [p, Polynomial.IsRoot, hw]
      have hsub : Finset.univ.image (algebraMap K Ω) ⊆ p.roots.toFinset := by
        intro w hw
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
        exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
      have hcard : p.roots.toFinset.card ≤ (Finset.univ.image (algebraMap K Ω)).card := by
        rw [Finset.card_image_of_injective _ (algebraMap K Ω).injective, Finset.card_univ]
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hp.le)
      have := Finset.eq_of_subset_of_card_le hsub hcard
      have h3 := hroot z hz
      rw [← this] at h3
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h3
      exact ⟨k, hk⟩
    choose κ hκ using fun j => hK (c j) (congrFun hcq j)
    have hval : ∀ g, φ (ρ g (∑ j, κ j • e j)) = u g := by
      intro g
      rw [← congrFun hc g]
      simp only [map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes, hφK, hκ, Matrix.mulVec, dotProduct, P]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    refine ⟨∑ j, κ j • e j, hval, ?_⟩
    intro a ha
    apply e.repr.injective
    ext j
    apply (algebraMap K Ω).injective
    refine congrFun (hPinj (fun j => algebraMap K Ω (e.repr a j))
      (fun j => algebraMap K Ω (e.repr (∑ j, κ j • e j) j)) ?_) j
    funext g
    exact (hexp g a).trans ((ha g).trans ((hval g).symm.trans (hexp g _).symm))
  · intro θ g hg a
    rw [hg, hg, hs', ← AlgEquiv.mul_apply, ← map_mul, ← AlgEquiv.mul_apply, ← map_mul]
    congr 3
    group
