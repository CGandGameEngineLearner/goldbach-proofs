import Mathlib

theorem sk_avg {M X ι : Type} [Group M] [MulAction M X] (K : Subgroup M) (S : Finset X)
    (hS : ∀ k ∈ K, ∀ x ∈ S, k • x ∈ S) [Fintype ι] (c : ι → ℂ) (x : ι → X) (hx : ∀ j, x j ∈ S) :
    ∃ w : X →₀ ℂ, (∀ k ∈ K, ∀ y, w (k • y) = w y) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : X → V) (R : V),
        (∀ k ∈ K, ∑ j, c j • H (k • x j) = R) → Finsupp.linearCombination ℂ H w = R := by
  classical
  let act : MulAction K {x // x ∈ S} :=
    { smul := fun k y => ⟨k.1 • y.1, hS k.1 k.2 y.1 y.2⟩
      one_smul := fun y => Subtype.ext (one_smul M y.1)
      mul_smul := fun a b y => Subtype.ext (mul_smul a.1 b.1 y.1) }
  let φ : K →* Equiv.Perm {x // x ∈ S} := MulAction.toPermHom K {x // x ∈ S}
  have hφ : ∀ k y, ((φ k) y).1 = k.1 • y.1 := fun k y => rfl
  let G := φ.range
  have hG : Fintype G := Fintype.ofFinite G
  let N : ℂ := (Fintype.card G : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let w : X →₀ ℂ := ∑ s : G, ∑ j, Finsupp.single ((s.1 ⟨x j, hx j⟩ : {x // x ∈ S}).1) (N⁻¹ * c j)
  refine ⟨w, ?_, ?_⟩
  · intro k hk y
    have e : ∀ z, w z = ∑ s : G, ∑ j,
        if (s.1 ⟨x j, hx j⟩ : {x // x ∈ S}).1 = z then N⁻¹ * c j else 0 := by
      intro z
      change Finsupp.applyAddHom z w = _
      simp only [w, map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    rw [e, e]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨φ ⟨k, hk⟩, ⟨_, rfl⟩⟩ : G)) _ _ fun s => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (((Equiv.mulLeft (⟨φ ⟨k, hk⟩, ⟨_, rfl⟩⟩ : G)) s).1 ⟨x j, hx j⟩ : {x // x ∈ S}).1 =
        k • (s.1 ⟨x j, hx j⟩ : {x // x ∈ S}).1 := rfl
    rw [h1]
    simp only [smul_left_cancel_iff]
  · intro V _ _ H R hR
    have h1 : ∀ s : G, ∑ j, (N⁻¹ * c j) • H ((s.1 ⟨x j, hx j⟩ : {x // x ∈ S}).1) = N⁻¹ • R := by
      rintro ⟨_, k, rfl⟩
      rw [← hR k.1 k.2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    simp only [w, map_sum, Finsupp.linearCombination_single, h1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    show (N * N⁻¹) • R = R
    rw [mul_inv_cancel₀ hN, one_smul]

theorem sk_zero {X D Λ : Type} (cell : D → Finset X) (ht : D → ℕ) (lead : D → Λ)
    (ψ : X → MonoidAlgebra ℂ Λ) (dd : X → D) (hdd : ∀ x d, x ∈ cell d ↔ dd x = d)
    (hl : ∀ d, (∑ x ∈ cell d, ψ x).coeff (lead d) ≠ 0)
    (hlt : ∀ d e, ht e ≤ ht d → e ≠ d → (∑ x ∈ cell e, ψ x).coeff (lead d) = 0)
    (w : X →₀ ℂ) (hw : ∀ x y, dd x = dd y → w x = w y)
    (h0 : ∑ x ∈ w.support, w x • ψ x = 0) : w = 0 := by
  classical
  by_contra hne
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image w.support (fun x => ht (dd x))
    (Finsupp.support_nonempty_iff.2 hne)
  let co : MonoidAlgebra ℂ Λ →+ ℂ :=
    { toFun := fun f => f.coeff (lead (dd x0))
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have hco : ∀ f : MonoidAlgebra ℂ Λ, co f = f.coeff (lead (dd x0)) := fun f => rfl
  have hsm : ∀ (a : ℂ) f, co (a • f) = a * co f := fun a f => rfl
  have h1 : ∑ x ∈ w.support, w x * co (ψ x) = 0 := by
    have := congrArg co h0
    rwa [map_sum, map_zero] at this
  rw [← Finset.sum_fiberwise_of_maps_to (t := w.support.image dd)
    (fun x hx => Finset.mem_image_of_mem dd hx)] at h1
  have hfib : ∀ y ∈ w.support, ∑ x ∈ w.support with dd x = dd y, w x * co (ψ x) =
      w y * co (∑ x ∈ cell (dd y), ψ x) := by
    intro y hy
    have h2 : (w.support.filter fun x => dd x = dd y) = cell (dd y) := by
      ext x
      rw [Finset.mem_filter, hdd]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [Finsupp.mem_support_iff, hw x y h]
      exact Finsupp.mem_support_iff.1 hy
    rw [h2, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hw x y ((hdd _ _).1 hx)]
  rw [Finset.sum_eq_single (dd x0)] at h1
  · rw [hfib x0 hx0] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hx0) (hl (dd x0)) h1
  · intro e he hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    rw [hfib y hy, hco, hlt _ _ (hmax y hy) hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_image_of_mem dd hx0) h

theorem Conjectures.LanglandsBridges.BridgeV1SatakeOrbitKernelDescent : (by
  classical
  exact
    ∀ (M X D Λ I B Y : Type) [Group M] [MulAction M X] [CommGroup Λ]
      (o : X) (K : Subgroup M) (cell : D → Finset X)
      (ht : D → ℕ) (lead : D → Λ)
      (ψ : X → MonoidAlgebra ℂ Λ)
      (n : I → ℕ) (a : ∀ i, Fin (n i) → M)
      (p : I → MonoidAlgebra ℂ Λ) (u : B → X → Y)
      (A : I → Module.End ℂ (Y → ℂ)),
    let polynomial := fun d => ∑ x ∈ cell d, ψ x
    (∀ k ∈ K, k • o = o) →
    (∀ x, ∃! d, x ∈ cell d) →
    (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) →
    (∀ d, (polynomial d).coeff (lead d) ≠ 0) →
    (∀ d e, ht e ≤ ht d → e ≠ d → (polynomial e).coeff (lead d) = 0) →
    (∀ i, ∀ k ∈ K, ∃ τ : Equiv.Perm (Fin (n i)),
      ∀ j, k • (a i j • o) = a i (τ j) • o) →
    (∀ i m, (∑ j, ψ ((m * a i j) • o)) = ψ (m • o) * p i) →
    (∀ y, ∃ b, ∃ m : M, u b (m • o) = y) →
    (∀ i (F : Y → ℂ) b (m : M), A i F (u b (m • o)) =
      ∑ j, F (u b ((m * a i j) • o))) →
    ∀ (t : MonoidAlgebra ℂ Λ) (U : Module.End ℂ (Y → ℂ)),
      (t,U) ∈ Algebra.adjoin ℂ (Set.range (fun i => (p i,A i))) →
      ∃ w : X →₀ ℂ,
        (∀ k ∈ K, ∀ x, w (k • x) = w x) ∧
        (∑ x ∈ w.support, w x • ψ x) = ψ o * t ∧
        (∀ F b (m : M), U F (u b (m • o)) =
          ∑ x ∈ w.support, w x * F (u b (m • x))) ∧
        (t = 0 → w = 0 ∧ U = 0)) := by
  classical
  intro M X D Λ I B Y _ _ _ o K cell ht lead ψ n a p u A polynomial hKo hcell horb hl hlt _ hψ hu hA t U htU
  have key : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (g : ι → M),
      (∀ m : M, ∑ j, c j • ψ ((m * g j) • o) = ψ (m • o) * t) ∧
      (∀ F b (m : M), U F (u b (m • o)) = ∑ j, c j * F (u b ((m * g j) • o))) := by
    have gen : ∀ z ∈ Algebra.adjoin ℂ (Set.range (fun i => (p i, A i))),
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (g : ι → M),
        (∀ m : M, ∑ j, c j • ψ ((m * g j) • o) = ψ (m • o) * z.1) ∧
        (∀ F b (m : M), z.2 F (u b (m • o)) = ∑ j, c j * F (u b ((m * g j) • o))) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        refine ⟨Fin (n i), inferInstance, fun _ => 1, a i, fun m => ?_, fun F b m => ?_⟩
        · simp only [one_smul]
          exact hψ i m
        · simp only [one_mul]
          exact hA i F b m
      | algebraMap r =>
        refine ⟨Unit, inferInstance, fun _ => r, fun _ => 1, fun m => ?_, fun F b m => ?_⟩
        · rw [Fintype.sum_unique, mul_one]
          show _ = ψ (m • o) * algebraMap ℂ (MonoidAlgebra ℂ Λ) r
          rw [Algebra.smul_def, mul_comm]
        · rw [Fintype.sum_unique, mul_one]
          rfl
      | add y z _ _ hy hz =>
        obtain ⟨ι, _, c, g, h1, h2⟩ := hy
        obtain ⟨κ, _, d, h, h3, h4⟩ := hz
        refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim g h, fun m => ?_, fun F b m => ?_⟩
        · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h1, h3]
          exact (mul_add _ _ _).symm
        · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← h2, ← h4]
          rfl
      | mul y z _ _ hy hz =>
        obtain ⟨ι, _, c, g, h1, h2⟩ := hy
        obtain ⟨κ, _, d, h, h3, h4⟩ := hz
        refine ⟨ι × κ, inferInstance, fun q => c q.1 * d q.2, fun q => g q.1 * h q.2,
          fun m => ?_, fun F b m => ?_⟩
        · simp only [Fintype.sum_prod_type, mul_smul (c _) (d _), ← mul_assoc m]
          simp only [← Finset.smul_sum, h3, ← smul_mul_assoc]
          rw [← Finset.sum_mul, h1, mul_assoc]
          rfl
        · simp only [Fintype.sum_prod_type, mul_assoc (c _), ← mul_assoc m]
          simp only [← Finset.mul_sum, ← h4, ← h2]
          rfl
    exact gen (t,U) htU
  obtain ⟨ι, _, c, g, h1, h2⟩ := key
  choose dd hd1 hd2 using hcell
  have hdd : ∀ x d, x ∈ cell d ↔ dd x = d :=
    fun x d => ⟨fun h => (hd2 x d h).symm, fun h => h ▸ hd1 x⟩
  have hinvd : ∀ k ∈ K, ∀ x, dd (k • x) = dd x := fun k hk x =>
    (hdd _ _).1 ((horb (dd x) x (k • x) (hd1 x)).2 ⟨k, hk, rfl⟩)
  let S : Finset X := Finset.univ.biUnion fun j => cell (dd (g j • o))
  obtain ⟨w, hw, hwH⟩ := sk_avg K S (by
    intro k hk x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hx
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩
    rw [hdd] at hj ⊢
    rw [hinvd k hk, hj]) c (fun j => g j • o)
    (fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hd1 _⟩)
  have r1 : ∑ x ∈ w.support, w x • ψ x = ψ o * t := by
    refine hwH _ ψ _ fun k hk => ?_
    have := h1 k
    rw [hKo k hk] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
  have r2 : ∀ F b (m : M), U F (u b (m • o)) = ∑ x ∈ w.support, w x * F (u b (m • x)) := by
    intro F b m
    refine (hwH ℂ (fun x => F (u b (m • x))) _ fun k hk => ?_).symm
    have := h2 F b (m * k)
    rw [mul_smul, hKo k hk] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_smul, mul_smul]
  refine ⟨w, hw, r1, r2, fun h0 => ?_⟩
  have hw0 : w = 0 := by
    refine sk_zero cell ht lead ψ dd hdd hl hlt w ?_ (by rw [r1, h0, mul_zero])
    intro x y hxy
    obtain ⟨k, hk, rfl⟩ := (horb (dd x) x y (hd1 x)).1 ((hdd _ _).2 hxy.symm)
    exact (hw k hk x).symm
  refine ⟨hw0, ?_⟩
  ext F y
  obtain ⟨b, m, rfl⟩ := hu y
  rw [r2, hw0]
  simp
