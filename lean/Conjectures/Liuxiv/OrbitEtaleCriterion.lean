import Conjectures.Liuxiv.HenselEtaleInertia
noncomputable section
namespace Liuxiv.OrbitEtaleCriterion
open scoped TensorProduct Pointwise

variable {A B S G : Type} [CommRing A] [CommRing B] [CommRing S]
    [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [Algebra A B] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S]
    [Group G] [Finite G] [MulSemiringAction G S] (H : Subgroup G)

def trivialAt (P : Ideal S) : Prop :=
  ∀ g ∈ P.inertia G, ∀ j : G ⧸ H, g • j = j

/-! ### Step 1: Group-theoretic characterization of `trivialAt` -/

omit [IsDedekindDomain S] in
private theorem mem_inertia_iff' {G₀ : Type*} [Group G₀] [MulSemiringAction G₀ S]
    (P : Ideal S) (g : G₀) :
    g ∈ P.inertia G₀ ↔ ∀ s : S, g • s - s ∈ P := Iff.rfl

omit [IsDedekindDomain S] in
private theorem smul_ideal_eq_map {G₀ : Type*} [Group G₀] [MulSemiringAction G₀ S]
    (g : G₀) (P : Ideal S) :
    g • P = P.map (MulSemiringAction.toRingEquiv G₀ S g).toRingHom := by
  ext s
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_map_iff_of_surjective (MulSemiringAction.toRingEquiv G₀ S g).toRingHom
      (MulSemiringAction.toRingEquiv G₀ S g).surjective]
  constructor
  · intro hs
    refine ⟨g⁻¹ • s, hs, ?_⟩
    change g • (g⁻¹ • s) = s
    exact smul_inv_smul g s
  · rintro ⟨t, ht, hts⟩
    have h1 : t = g⁻¹ • s := by
      have : g • t = s := hts
      rw [← this, inv_smul_smul]
    exact h1 ▸ ht

omit [IsDedekindDomain S] in
private theorem isPrime_smul {G₀ : Type*} [Group G₀] [MulSemiringAction G₀ S]
    (g : G₀) (P : Ideal S) [P.IsPrime] : (g • P).IsPrime := by
  rw [smul_ideal_eq_map]
  exact Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G₀ S g)

omit [IsDedekindDomain S] in
private theorem isMaximal_smul {G₀ : Type*} [Group G₀] [MulSemiringAction G₀ S]
    (g : G₀) (P : Ideal S) [P.IsMaximal] : (g • P).IsMaximal := by
  rw [smul_ideal_eq_map]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G₀ S g)

omit [IsDedekindDomain S] [Finite G] in
private theorem trivialAt_iff_forall_le (P : Ideal S) :
    trivialAt H P ↔ ∀ g : G, (g⁻¹ • P).inertia G ≤ H := by
  constructor
  · intro htriv g σ hσ
    have hconj : g * σ * g⁻¹ ∈ P.inertia G := by
      rw [mem_inertia_iff'] at hσ ⊢
      intro s
      have h1 := hσ (g⁻¹ • s)
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at h1
      simpa only [smul_sub, mul_smul, smul_inv_smul] using h1
    have hfix := htriv (g * σ * g⁻¹) hconj (QuotientGroup.mk g)
    have heq : QuotientGroup.mk (g * σ * g⁻¹ * g) = (QuotientGroup.mk g : G ⧸ H) := hfix
    rw [QuotientGroup.eq] at heq
    have hinv : σ⁻¹ ∈ H := by
      have : (g * σ * g⁻¹ * g)⁻¹ * g = σ⁻¹ := by group
      rwa [this] at heq
    exact inv_inv σ ▸ H.inv_mem hinv
  · intro hle σ hσ j
    refine Quotient.inductionOn j (fun g => ?_)
    have hconj : g⁻¹ * σ⁻¹ * g ∈ (g⁻¹ • P).inertia G := by
      have hσinv : σ⁻¹ ∈ P.inertia G := Subgroup.inv_mem _ hσ
      rw [mem_inertia_iff'] at hσinv ⊢
      intro s
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have h1 := hσinv (g • s)
      simpa only [smul_sub, mul_smul, smul_inv_smul] using h1
    have hmem : g⁻¹ * σ⁻¹ * g ∈ H := hle g hconj
    change QuotientGroup.mk (σ * g) = (QuotientGroup.mk g : G ⧸ H)
    rw [QuotientGroup.eq]
    have : (σ * g)⁻¹ * g = g⁻¹ * σ⁻¹ * g := by group
    rwa [this]

omit [IsDedekindDomain S] [Finite G] in
private theorem inertia_inter_H (P : Ideal S) :
    (P.inertia H).map H.subtype = P.inertia G ⊓ H := by
  ext g
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_inf]
  constructor
  · rintro ⟨⟨h, hh⟩, hmem, rfl⟩
    exact ⟨fun s => hmem s, hh⟩
  · rintro ⟨hmem, hh⟩
    exact ⟨⟨g, hh⟩, fun s => hmem s, rfl⟩

/-! ### Step 2: Ramification index and inertia group comparison -/

omit [FaithfulSMul A S] in
private theorem card_inertia_eq_ramIdx [IsGaloisGroup G A S]
    (P : Ideal S) [P.IsPrime]
    (sepAS : Algebra.HasSeparableResidueFieldsAt A S (P.under A)) :
    Nat.card (P.inertia G) = P.ramificationIdx A := by
  have : (P.under A).IsPrime := Ideal.IsPrime.under A P
  have : P.LiesOver (P.under A) := ⟨rfl⟩
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := G) (P.under A) P
  have h2 := Ideal.ramificationIdxIn_eq_ramificationIdx (P.under A) P G
  exact h1.trans h2

omit [FaithfulSMul B S] in
private theorem card_inertia_H_eq_ramIdx [IsGaloisGroup H B S]
    (P : Ideal S) [P.IsPrime]
    (sepBS : Algebra.HasSeparableResidueFieldsAt B S (P.under B)) :
    Nat.card (P.inertia H) = P.ramificationIdx B := by
  have : (P.under B).IsPrime := Ideal.IsPrime.under B P
  have : P.LiesOver (P.under B) := ⟨rfl⟩
  have h1 := Ideal.card_inertia_eq_ramificationIdxIn (G := H) (P.under B) P
  have h2 := Ideal.ramificationIdxIn_eq_ramificationIdx (P.under B) P H
  exact h1.trans h2

omit [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S] [Module.Finite A B] [Module.Flat A B] in
private theorem inertia_le_H_iff_ramIdx_eq_one [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (P : Ideal S) [P.IsPrime]
    (sepAS : Algebra.HasSeparableResidueFieldsAt A S (P.under A))
    (sepBS : Algebra.HasSeparableResidueFieldsAt B S (P.under B)) :
    P.inertia G ≤ H ↔ (P.under B).ramificationIdx A = 1 := by
  have : (P.under A).IsPrime := Ideal.IsPrime.under A P
  have : (P.under B).IsPrime := Ideal.IsPrime.under B P
  have : P.LiesOver (P.under B) := ⟨rfl⟩
  have : (P.under B).LiesOver (P.under A) := ⟨by rw [Ideal.under_under]⟩
  have htower : P.ramificationIdx A = (P.under B).ramificationIdx A * P.ramificationIdx B := by
    rw [Ideal.ramificationIdx_tower (R := A) (S := B) (T := S) (q := P.under B) (r := P), mul_comm]
  have hG : Nat.card (P.inertia G) = P.ramificationIdx A := card_inertia_eq_ramIdx P sepAS
  have hH : Nat.card (P.inertia H) = P.ramificationIdx B := card_inertia_H_eq_ramIdx H P sepBS
  have hposB : 0 < P.ramificationIdx B := by
    rw [← hH]
    exact Nat.card_pos
  have hmap_card : Nat.card ((P.inertia H).map H.subtype : Set G) = Nat.card (P.inertia H) :=
    Nat.card_congr (Equiv.Set.image H.subtype (P.inertia H) Subtype.val_injective).symm
  have hinf_card : Nat.card (P.inertia G ⊓ H : Subgroup G) = Nat.card (P.inertia H) := by
    rw [← inertia_inter_H H P]
    exact hmap_card
  constructor
  · intro hle
    have hinf_eq : P.inertia G ⊓ H = P.inertia G := inf_eq_left.mpr hle
    have hcard_eq : P.ramificationIdx A = P.ramificationIdx B := by
      rw [← hG, ← hH, ← hinf_card, hinf_eq]
    rw [htower] at hcard_eq
    exact mul_right_cancel₀ hposB.ne' (hcard_eq.trans (one_mul _).symm)
  · intro h1
    have hcard_eq : Nat.card (P.inertia G ⊓ H : Subgroup G) = Nat.card (P.inertia G) := by
      rw [hinf_card, hH, hG, htower, h1, one_mul]
    have hsub : (P.inertia G ⊓ H : Subgroup G) ≤ P.inertia G := inf_le_left
    have heq : (P.inertia G ⊓ H : Subgroup G) = P.inertia G :=
      Subgroup.eq_of_le_of_card_ge hsub hcard_eq.ge
    rw [← heq]
    exact inf_le_right

omit [IsDedekindDomain S] in
private theorem smul_algebraMap_eq {R₀ G₀ : Type*} [CommRing R₀] [Algebra R₀ S]
    [Group G₀] [MulSemiringAction G₀ S] [SMulCommClass G₀ R₀ S] (g : G₀) (r : R₀) :
    g • algebraMap R₀ S r = algebraMap R₀ S r := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

omit [FaithfulSMul A B] [FaithfulSMul A S] [Module.Finite A B] [Module.Flat A B] in
private theorem trivialAt_iff_ramIdx [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A S p)
    (sepBS : ∀ (q : Ideal B) [q.IsPrime], Algebra.HasSeparableResidueFieldsAt B S q)
    (P : Ideal S) [P.IsPrime] :
    trivialAt H P ↔
      ∀ (q : Ideal B) [q.IsPrime], q.under A = P.under A → q.ramificationIdx A = 1 := by
  have : (P.under A).IsPrime := Ideal.IsPrime.under A P
  have : P.LiesOver (P.under A) := ⟨rfl⟩
  rw [trivialAt_iff_forall_le]
  constructor
  · intro hle q hq hqu
    have : Algebra.IsIntegral B S := Algebra.IsIntegral.of_finite B S
    obtain ⟨Q, -, hQ_prime, hQ_under⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := B)
      (S := S) q ⊥ (by rw [Ideal.under_bot]; exact bot_le)
    have : Q.IsPrime := hQ_prime
    have : Q.LiesOver q := ⟨hQ_under.symm⟩
    have : Q.LiesOver (P.under A) := ⟨by rw [← hqu, ← hQ_under, Ideal.under_under]⟩
    have hQmem : Q ∈ (P.under A).primesOver S := ⟨hQ_prime, inferInstance⟩
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A S G (P.under A) P] at hQmem
    obtain ⟨g, rfl⟩ := hQmem
    have : (g • P).IsPrime := hQ_prime
    have hle' : (g • P).inertia G ≤ H := by
      simpa only [inv_inv] using hle g⁻¹
    rw [← hQ_under]
    exact (inertia_le_H_iff_ramIdx_eq_one H (g • P) (sepAS _) (sepBS _)).mp hle'
  · intro hqall g
    have : (g⁻¹ • P).IsPrime := isPrime_smul g⁻¹ P
    have : ((g⁻¹ • P).under B).IsPrime := Ideal.IsPrime.under B (g⁻¹ • P)
    have hunder : ((g⁻¹ • P).under B).under A = P.under A := by
      rw [Ideal.under_under]
      ext a
      simp only [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
        smul_algebraMap_eq]
    have h1 := hqall ((g⁻¹ • P).under B) hunder
    exact (inertia_le_H_iff_ramIdx_eq_one H (g⁻¹ • P) (sepAS _) (sepBS _)).mpr h1

/-! ### Step 3: Equivalence with `IsUnramifiedAt` and `Algebra.Etale A B` -/

omit [FaithfulSMul A B] [FaithfulSMul A S] [Module.Flat A B] in
private theorem trivialAt_iff_unramifiedAt [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A S p)
    (sepBS : ∀ (q : Ideal B) [q.IsPrime], Algebra.HasSeparableResidueFieldsAt B S q)
    (sepAB : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A B p)
    (P : Ideal S) [P.IsPrime] :
    trivialAt H P ↔
      ∀ (q : Ideal B) [q.IsPrime], q.under A = P.under A → Algebra.IsUnramifiedAt A q := by
  rw [trivialAt_iff_ramIdx H sepAS sepBS P]
  constructor <;> intro h q hq hqu
  · have : (q.under A).IsPrime := Ideal.IsPrime.under A q
    have : Algebra.HasSeparableResidueFieldsAt A B (q.under A) := sepAB (q.under A)
    exact (Ideal.ramificationIdx_eq_one_iff (q := q) (R := A)).mp (h q hqu)
  · have : (q.under A).IsPrime := Ideal.IsPrime.under A q
    have : Algebra.HasSeparableResidueFieldsAt A B (q.under A) := sepAB (q.under A)
    exact (Ideal.ramificationIdx_eq_one_iff (q := q) (R := A)).mpr (h q hqu)

omit [FaithfulSMul A B] [FaithfulSMul A S] in
private theorem forall_trivialAt_iff_etale [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A S p)
    (sepBS : ∀ (q : Ideal B) [q.IsPrime], Algebra.HasSeparableResidueFieldsAt B S q)
    (sepAB : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A B p) :
    (∀ P : Ideal S, P.IsPrime → trivialAt H P) ↔ Algebra.Etale A B := by
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  constructor
  · intro hall
    have : Algebra.Unramified A B := by
      rw [Algebra.unramified_iff_forall]
      intro q
      have : q.asIdeal.IsPrime := q.isPrime
      have : Algebra.IsIntegral B S := Algebra.IsIntegral.of_finite B S
      obtain ⟨P, -, hP, hPunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := B) (S := S)
        q.asIdeal ⊥ (by rw [Ideal.under_bot]; exact bot_le)
      have : P.IsPrime := hP
      have hPu : q.asIdeal.under A = P.under A := by rw [← hPunder, Ideal.under_under]
      exact (trivialAt_iff_unramifiedAt H sepAS sepBS sepAB P).mp (hall P hP) q.asIdeal hPu
    exact Algebra.Etale.of_formallyUnramified_of_flat
  · intro het P hP
    rw [trivialAt_iff_unramifiedAt H sepAS sepBS sepAB P]
    intro q hq _
    have : Algebra.Unramified A B := inferInstance
    exact (Algebra.unramified_iff_forall (R := A) (A := B)).mp inferInstance ⟨q, hq⟩

/-! ### Step 4: Canonical `S`-algebra map `S ⊗[A] B → ((G ⧸ H) → S)` -/

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] [Finite G] in
private def cosetAlgHom [IsGaloisGroup G A S] [IsGaloisGroup H B S] (j : G ⧸ H) : B →ₐ[A] S :=
  Quotient.liftOn j
    (fun g => (MulSemiringAction.toAlgHom A S g).comp (IsScalarTower.toAlgHom A B S))
    (by
      intro g₁ g₂ hrel
      have hrel' : QuotientGroup.leftRel H g₁ g₂ := hrel
      rw [QuotientGroup.leftRel_apply] at hrel'
      apply AlgHom.ext
      intro b
      change g₁ • algebraMap B S b = g₂ • algebraMap B S b
      have hfix : (⟨g₁⁻¹ * g₂, hrel'⟩ : H) • algebraMap B S b = algebraMap B S b :=
        smul_algebraMap_eq (⟨g₁⁻¹ * g₂, hrel'⟩ : H) b
      have hfix' : (g₁⁻¹ * g₂) • algebraMap B S b = algebraMap B S b := hfix
      calc g₁ • algebraMap B S b
          = g₁ • ((g₁⁻¹ * g₂) • algebraMap B S b) := by rw [hfix']
        _ = g₂ • algebraMap B S b := by rw [← mul_smul, mul_inv_cancel_left])

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] [Finite G] in
private theorem cosetAlgHom_mk [IsGaloisGroup G A S] [IsGaloisGroup H B S] (g : G) (b : B) :
    cosetAlgHom (A := A) (B := B) (S := S) H (g : G ⧸ H) b = g • algebraMap B S b := rfl

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] [Finite G] in
private def canonicalMap [IsGaloisGroup G A S] [IsGaloisGroup H B S] :
    (S ⊗[A] B) →ₐ[S] ((G ⧸ H) → S) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId S ((G ⧸ H) → S))
    (AlgHom.pi (cosetAlgHom (A := A) (B := B) (S := S) H))
    (fun _ _ => Commute.all _ _)

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] [Finite G] in
private theorem canonicalMap_tmul [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (s : S) (b : B) (g : G) :
    canonicalMap (A := A) (B := B) (S := S) H (s ⊗ₜ[A] b) (g : G ⧸ H) =
      s * (g • algebraMap B S b) := rfl

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Finite B S]
    [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] [Finite G] in
private theorem canonicalMap_equivariant [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (g : G) (f : S →ₐ[A] S) (hf : ∀ s, f s = g • s) (z : S ⊗[A] B) (j : G ⧸ H) :
    canonicalMap (A := A) (B := B) (S := S) H
        (Algebra.TensorProduct.map f (AlgHom.id A B) z) (g • j) =
      g • canonicalMap (A := A) (B := B) (S := S) H z j := by
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    refine Quotient.inductionOn j (fun g' => ?_)
    have hg : g • (QuotientGroup.mk g' : G ⧸ H) = QuotientGroup.mk (g * g') := rfl
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hg,
      canonicalMap_tmul, canonicalMap_tmul, hf s, smul_mul', mul_smul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, smul_add, hx, hy]

/-! ### Step 5: Rank computation and local bijectivity of `canonicalMap` -/

private theorem under_ne_bot_of_ne_bot {R₀ T₀ : Type} [CommRing R₀] [CommRing T₀]
    [IsDomain R₀] [IsDomain T₀] [Algebra R₀ T₀] [FaithfulSMul R₀ T₀] [Algebra.IsIntegral R₀ T₀]
    {Q : Ideal T₀} (hQ : Q ≠ ⊥) : Q.under R₀ ≠ ⊥ := by
  classical
  obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hint : IsIntegral R₀ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  let P_ex : ∃ n, ∃ q : Polynomial R₀, q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = n :=
    ⟨p.natDegree, p, hp_monic.ne_zero, hp_eval, rfl⟩
  let d := Nat.find P_ex
  obtain ⟨q, hq0, hqeval, hqdeg⟩ := Nat.find_spec P_ex
  have hq_c0_ne : q.coeff 0 ≠ 0 := by
    intro hc0
    have hdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨r, hr⟩ := hdvd
    have hr0 : r ≠ 0 := fun h0 => hq0 (by rw [hr, h0, mul_zero])
    have hreval : Polynomial.aeval x r = 0 := by
      have h1 : Polynomial.aeval x (Polynomial.X * r) = 0 := hr ▸ hqeval
      rw [map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.mp h1).resolve_left hx0
    have hrdeg : r.natDegree < d := by
      change r.natDegree < Nat.find P_ex
      rw [← hqdeg, hr, Polynomial.natDegree_X_mul hr0]
      exact Nat.lt_succ_self _
    exact Nat.find_min P_ex hrdeg ⟨r, hr0, hreval, rfl⟩
  have hc0_mem : q.coeff 0 ∈ Q.under R₀ := by
    rw [Ideal.mem_under]
    have hsplit : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
      rw [add_comm]
      exact (Polynomial.X_mul_divX_add q).symm
    have h0 := congrArg (Polynomial.aeval x) hsplit
    rw [hqeval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h0
    have hmem_mul : x * Polynomial.aeval x q.divX ∈ Q := Q.mul_mem_right _ hxQ
    have hneg : algebraMap R₀ T₀ (q.coeff 0) = -(x * Polynomial.aeval x q.divX) :=
      eq_neg_of_add_eq_zero_left h0.symm
    rw [hneg]
    exact Q.neg_mem hmem_mul
  intro hbot
  rw [hbot, Ideal.mem_bot] at hc0_mem
  exact hq_c0_ne hc0_mem

private theorem finrank_frac_eq_card {R₀ T₀ G₀ : Type} [CommRing R₀] [CommRing T₀]
    [IsDedekindDomain R₀] [IsDedekindDomain T₀] [Algebra R₀ T₀] [FaithfulSMul R₀ T₀]
    [Module.Finite R₀ T₀] [Module.Flat R₀ T₀]
    [Group G₀] [Finite G₀] [MulSemiringAction G₀ T₀] [hG : IsGaloisGroup G₀ R₀ T₀]
    (sep : Algebra.HasSeparableResidueFieldsAt R₀ T₀ ⊥)
    [Algebra (FractionRing R₀) (FractionRing T₀)]
    [IsScalarTower R₀ (FractionRing R₀) (FractionRing T₀)]
    [IsScalarTower R₀ T₀ (FractionRing T₀)] :
    Module.finrank (FractionRing R₀) (FractionRing T₀) = Nat.card G₀ := by
  have : (⊥ : Ideal R₀).IsPrime := inferInstance
  have : (⊥ : Ideal T₀).IsPrime := inferInstance
  have : (⊥ : Ideal T₀).LiesOver (⊥ : Ideal R₀) := ⟨by rw [Ideal.under_bot]⟩
  have h1 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G₀) (⊥ : Ideal R₀) (⊥ : Ideal T₀)
  have hprimes : ((⊥ : Ideal R₀).primesOver T₀).ncard = 1 := by
    have heq : (⊥ : Ideal R₀).primesOver T₀ = {⊥} := by
      ext Q
      simp only [Ideal.primesOver, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hQ, hQover⟩
        by_contra hne
        have : Algebra.IsIntegral R₀ T₀ := Algebra.IsIntegral.of_finite R₀ T₀
        exact under_ne_bot_of_ne_bot hne hQover.over.symm
      · rintro rfl
        exact ⟨inferInstance, ⟨by rw [Ideal.under_bot]⟩⟩
    rw [heq, Set.ncard_singleton]
  have hinert : Nat.card ((⊥ : Ideal T₀).inertia G₀) = 1 := by
    have hbot : (⊥ : Ideal T₀).inertia G₀ = ⊥ := by
      have : FaithfulSMul G₀ T₀ := hG.faithful
      ext g
      simp only [Subgroup.mem_bot]
      change (∀ s : T₀, g • s - s ∈ (⊥ : Ideal T₀)) ↔ g = 1
      simp only [Ideal.mem_bot, sub_eq_zero]
      constructor
      · intro hg
        exact eq_of_smul_eq_smul (α := T₀) (fun s => (hg s).trans (one_smul G₀ s).symm)
      · rintro rfl s
        exact one_smul G₀ s
    rw [hbot]
    exact Nat.card_unique
  have hdeg : (⊥ : Ideal T₀).inertiaDeg R₀ = Module.finrank (FractionRing R₀) (FractionRing T₀) := by
    rw [Ideal.inertiaDeg_bot_eq_finrank,
      IsFractionRing.finrank_eq R₀ (FractionRing R₀) T₀ (FractionRing T₀)]
  rw [hprimes, hinert, one_mul, one_mul, hdeg] at h1
  exact h1

private def fracTensorEquiv {R₀ T₀ : Type} [CommRing R₀] [CommRing T₀]
    [IsDomain R₀] [IsDomain T₀] [Algebra R₀ T₀] [FaithfulSMul R₀ T₀] [Module.Finite R₀ T₀]
    [Algebra (FractionRing R₀) (FractionRing T₀)]
    [IsScalarTower R₀ (FractionRing R₀) (FractionRing T₀)]
    [IsScalarTower R₀ T₀ (FractionRing T₀)] :
    ((FractionRing R₀) ⊗[R₀] T₀) ≃ₗ[FractionRing R₀] FractionRing T₀ := by
  let f : ((FractionRing R₀) ⊗[R₀] T₀) →ₗ[FractionRing R₀] FractionRing T₀ :=
    Algebra.TensorProduct.lift
      (Algebra.ofId (FractionRing R₀) (FractionRing T₀))
      (IsScalarTower.toAlgHom R₀ T₀ (FractionRing T₀))
      (fun _ _ => Commute.all _ _) |>.toLinearMap
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors T₀) y
    have hs0 : s.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    have : Algebra.IsIntegral R₀ T₀ := Algebra.IsIntegral.of_finite R₀ T₀
    have hne : Ideal.span ({s.val} : Set T₀) ≠ ⊥ := by
      intro hbot
      have : s.val ∈ (⊥ : Ideal T₀) := hbot ▸ Ideal.subset_span (Set.mem_singleton s.val)
      exact hs0 (Ideal.mem_bot.mp this)
    obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot_of_ne_bot (R₀ := R₀) hne)
    rw [Ideal.mem_under, Ideal.mem_span_singleton] at ha_mem
    obtain ⟨c, hc⟩ := ha_mem
    have ha_nzd : a ∈ nonZeroDivisors R₀ := mem_nonZeroDivisors_iff_ne_zero.mpr ha0
    refine ⟨IsLocalization.mk' (FractionRing R₀) 1 ⟨a, ha_nzd⟩ ⊗ₜ[R₀] (t * c), ?_⟩
    change algebraMap (FractionRing R₀) (FractionRing T₀) (IsLocalization.mk' (FractionRing R₀) 1 ⟨a, ha_nzd⟩) *
        algebraMap T₀ (FractionRing T₀) (t * c) = IsLocalization.mk' (FractionRing T₀) t s
    have h1 : algebraMap (FractionRing R₀) (FractionRing T₀)
        (IsLocalization.mk' (FractionRing R₀) 1 ⟨a, ha_nzd⟩) *
        algebraMap R₀ (FractionRing T₀) a = 1 := by
      rw [IsScalarTower.algebraMap_apply R₀ (FractionRing R₀) (FractionRing T₀), ← map_mul,
        IsLocalization.mk'_spec (FractionRing R₀) 1 ⟨a, ha_nzd⟩, map_one, map_one]
    have h2 : algebraMap T₀ (FractionRing T₀) s.val ≠ 0 := by
      intro h0
      exact hs0 (IsFractionRing.injective T₀ (FractionRing T₀) (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ h2
    rw [IsLocalization.mk'_spec (FractionRing T₀) t s, mul_assoc, ← map_mul,
      show t * c * s.val = t * (s.val * c) by ring, ← hc, map_mul,
      ← mul_assoc, mul_comm _ (algebraMap T₀ (FractionRing T₀) t), mul_assoc,
      ← IsScalarTower.algebraMap_apply R₀ T₀ (FractionRing T₀), h1, mul_one]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hex : ∃ (a : nonZeroDivisors R₀) (t : T₀),
        z = IsLocalization.mk' (FractionRing R₀) 1 a ⊗ₜ[R₀] t := by
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul x t =>
        obtain ⟨⟨r, a⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) x
        dsimp only
        refine ⟨a, r • t, ?_⟩
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
      | add u v hu hv =>
        obtain ⟨a₁, t₁, rfl⟩ := hu
        obtain ⟨a₂, t₂, rfl⟩ := hv
        refine ⟨a₁ * a₂, a₂.val • t₁ + a₁.val • t₂, ?_⟩
        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        congr 1
        · congr 1
          rw [Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one]
          apply IsLocalization.mk'_eq_of_eq
          simp only [Submonoid.coe_mul, mul_one]
        · congr 1
          rw [Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one]
          apply IsLocalization.mk'_eq_of_eq
          simp only [Submonoid.coe_mul, mul_one]
          ring
    obtain ⟨a, t, rfl⟩ := hex
    have hfa : algebraMap (FractionRing R₀) (FractionRing T₀)
        (IsLocalization.mk' (FractionRing R₀) 1 a) ≠ 0 := by
      have hne1 : IsLocalization.mk' (FractionRing R₀) 1 a ≠ 0 := by
        intro h0
        have := congrArg (· * algebraMap R₀ (FractionRing R₀) a.val) h0
        rw [zero_mul, IsLocalization.mk'_spec (FractionRing R₀) 1 a, map_one] at this
        exact one_ne_zero this
      exact (map_ne_zero _).mpr hne1
    change algebraMap (FractionRing R₀) (FractionRing T₀)
        (IsLocalization.mk' (FractionRing R₀) 1 a) * algebraMap T₀ (FractionRing T₀) t = 0 at hz
    have ht0 : algebraMap T₀ (FractionRing T₀) t = 0 := (mul_eq_zero.mp hz).resolve_left hfa
    have ht : t = 0 := IsFractionRing.injective T₀ (FractionRing T₀) (ht0.trans (map_zero _).symm)
    rw [ht, TensorProduct.tmul_zero]
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

private theorem finrank_loc_eq_card_quot [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : Algebra.HasSeparableResidueFieldsAt A S ⊥)
    (sepBS : Algebra.HasSeparableResidueFieldsAt B S ⊥)
    (P : Ideal S) [P.IsMaximal] :
    Module.finrank (Localization.AtPrime P) ((Localization.AtPrime P) ⊗[A] B) = Nat.card (G ⧸ H) := by
  let S_P := Localization.AtPrime P
  have : Module.Finite S_P (S_P ⊗[A] B) := inferInstance
  have : Module.Flat S_P (S_P ⊗[A] B) := inferInstance
  have : Module.Free S_P (S_P ⊗[A] B) := Module.free_of_flat_of_isLocalRing
  let fAB : FractionRing A →+* FractionRing B :=
    IsLocalization.map (M := nonZeroDivisors A) (T := nonZeroDivisors B) (FractionRing B)
      (algebraMap A B) (fun a ha => by
        change algebraMap A B a ∈ nonZeroDivisors B
        rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
        exact (map_ne_zero_iff (algebraMap A B) (FaithfulSMul.algebraMap_injective A B)).mpr ha)
  let fAS : FractionRing A →+* FractionRing S :=
    IsLocalization.map (M := nonZeroDivisors A) (T := nonZeroDivisors S) (FractionRing S)
      (algebraMap A S) (fun a ha => by
        change algebraMap A S a ∈ nonZeroDivisors S
        rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
        exact (map_ne_zero_iff (algebraMap A S) (FaithfulSMul.algebraMap_injective A S)).mpr ha)
  let fBS : FractionRing B →+* FractionRing S :=
    IsLocalization.map (M := nonZeroDivisors B) (T := nonZeroDivisors S) (FractionRing S)
      (algebraMap B S) (fun b hb => by
        change algebraMap B S b ∈ nonZeroDivisors S
        rw [mem_nonZeroDivisors_iff_ne_zero] at hb ⊢
        exact (map_ne_zero_iff (algebraMap B S) (FaithfulSMul.algebraMap_injective B S)).mpr hb)
  let fSP : S_P →+* FractionRing S :=
    IsLocalization.map (M := P.primeCompl) (T := nonZeroDivisors S) (FractionRing S)
      (RingHom.id S) (fun s hs => by
        change s ∈ nonZeroDivisors S
        rw [mem_nonZeroDivisors_iff_ne_zero]
        exact fun h0 => hs (h0 ▸ P.zero_mem))
  let : Algebra (FractionRing A) (FractionRing B) := fAB.toAlgebra
  let : Algebra (FractionRing A) (FractionRing S) := fAS.toAlgebra
  let : Algebra (FractionRing B) (FractionRing S) := fBS.toAlgebra
  let : Algebra S_P (FractionRing S) := fSP.toAlgebra
  have : IsScalarTower A (FractionRing A) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
      exact (IsLocalization.map_eq _ a).symm
  have : IsScalarTower A (FractionRing A) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A S (FractionRing S)]
      exact (IsLocalization.map_eq _ a).symm
  have : IsScalarTower B (FractionRing B) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun b => by
      rw [IsScalarTower.algebraMap_apply B S (FractionRing S)]
      exact (IsLocalization.map_eq _ b).symm
  have : IsScalarTower S S_P (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun s => by
      change algebraMap S (FractionRing S) s = fSP (algebraMap S S_P s)
      simp only [fSP, IsLocalization.map_eq, RingHom.id_apply]
  have : IsScalarTower A S_P (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A S (FractionRing S),
        IsScalarTower.algebraMap_apply S S_P (FractionRing S),
        ← IsScalarTower.algebraMap_apply A S S_P]
  have : IsScalarTower (FractionRing A) (FractionRing B) (FractionRing S) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.algebraMap_toAlgebra,
      fAB, fAS, fBS, IsLocalization.map_eq]
    rw [← IsScalarTower.algebraMap_apply A B S]
  have hAS : Module.finrank (FractionRing A) (FractionRing S) = Nat.card G :=
    finrank_frac_eq_card sepAS
  have hBS : Module.finrank (FractionRing B) (FractionRing S) = Nat.card H :=
    finrank_frac_eq_card sepBS
  have hB : Module.finrank (FractionRing A) (FractionRing B) = Nat.card (G ⧸ H) := by
    have hmul := Module.finrank_mul_finrank (FractionRing A) (FractionRing B) (FractionRing S)
    have hlag : Nat.card (G ⧸ H) * Nat.card H = Nat.card G := by
      simpa only [Subgroup.index_eq_card] using H.index_mul_card
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hmul' : Module.finrank (FractionRing A) (FractionRing B) * Nat.card H =
        Nat.card (G ⧸ H) * Nat.card H := by
      rw [← hBS, hmul, hAS, ← hlag, hBS]
    exact mul_right_cancel₀ hpos.ne' hmul'
  have h1 : Module.finrank S_P (S_P ⊗[A] B) =
      Module.finrank (FractionRing S) ((FractionRing S) ⊗[S_P] (S_P ⊗[A] B)) := by
    symm
    exact Module.finrank_baseChange
  let e1 : ((FractionRing S) ⊗[S_P] (S_P ⊗[A] B)) ≃ₗ[FractionRing S] ((FractionRing S) ⊗[A] B) :=
    Algebra.TensorProduct.cancelBaseChange A S_P (FractionRing S) (FractionRing S) B
  let e2 : ((FractionRing S) ⊗[FractionRing A] ((FractionRing A) ⊗[A] B)) ≃ₗ[FractionRing S]
      ((FractionRing S) ⊗[A] B) :=
    Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing S) (FractionRing S) B
  let e3 : ((FractionRing S) ⊗[FractionRing A] ((FractionRing A) ⊗[A] B)) ≃ₗ[FractionRing S]
      ((FractionRing S) ⊗[FractionRing A] FractionRing B) :=
    LinearEquiv.baseChange (FractionRing A) (FractionRing S) _ _ (fracTensorEquiv (R₀ := A) (T₀ := B))
  rw [h1, e1.finrank_eq, ← e2.finrank_eq, e3.finrank_eq, Module.finrank_baseChange, hB]

omit [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain S]
    [Algebra A B] [IsScalarTower A B S]
    [FaithfulSMul A B] [FaithfulSMul A S] [FaithfulSMul B S]
    [Module.Finite A B] [Module.Finite A S] [Module.Flat A B] [Module.Flat A S] [Module.Flat B S] in
private theorem separation_mod_max [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (hall : ∀ P : Ideal S, P.IsPrime → trivialAt H P)
    (P : Ideal S) [P.IsMaximal] (g₁ g₂ : G)
    (hne : (g₁ : G ⧸ H) ≠ (g₂ : G ⧸ H)) :
    ∃ b : B, g₁ • algebraMap B S b - g₂ • algebraMap B S b ∉ P := by
  by_contra h
  push Not at h
  let P₁ : Ideal S := g₁⁻¹ • P
  let P₂ : Ideal S := g₂⁻¹ • P
  have hP₁ : P₁.IsPrime := isPrime_smul g₁⁻¹ P
  have hP₂ : P₂.IsPrime := isPrime_smul g₂⁻¹ P
  have hP₁_max : P₁.IsMaximal := isMaximal_smul g₁⁻¹ P
  have hunder : P₁.under B = P₂.under B := by
    ext b
    simp only [Ideal.mem_under, P₁, P₂, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    constructor
    · intro hb
      have := P.sub_mem hb (h b)
      simpa only [sub_sub_cancel] using this
    · intro hb
      have := P.add_mem (h b) hb
      simpa only [sub_add_cancel] using this
  let q : Ideal B := P₁.under B
  have : q.IsPrime := Ideal.IsPrime.under B P₁
  have : P₁.LiesOver q := ⟨rfl⟩
  have : P₂.LiesOver q := ⟨hunder⟩
  have : Algebra.IsIntegral B S := Algebra.IsIntegral.of_finite B S
  have : q.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hinj : Function.Injective (algebraMap (B ⧸ q) (S ⧸ P₁)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hx' : Ideal.Quotient.mk P₁ (algebraMap B S b) = 0 := hx
      have hbP : algebraMap B S b ∈ P₁ := Ideal.Quotient.eq_zero_iff_mem.mp hx'
      exact hbP
    have : IsField (S ⧸ P₁) := Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp hP₁_max
    exact (Algebra.IsIntegral.isField_iff_isField hinj).mpr this
  have hP₂_mem : P₂ ∈ q.primesOver S := ⟨hP₂, inferInstance⟩
  rw [← Algebra.IsInvariant.orbit_eq_primesOver B S H q P₁] at hP₂_mem
  obtain ⟨⟨h_el, hh⟩, h_eq⟩ := hP₂_mem
  let τ : G := g₁⁻¹ * g₂ * h_el
  have hτ_stab : τ • P₁ = P₁ := by
    have h1 : h_el • P₁ = P₂ := h_eq
    change (g₁⁻¹ * g₂ * h_el) • P₁ = P₁
    rw [mul_smul, h1]
    simp only [P₁, P₂, mul_smul, smul_inv_smul]
  have hτ_mem : ∀ s : S, s ∈ P₁ ↔ τ • s ∈ P₁ := by
    intro s
    constructor
    · intro hs
      rw [← hτ_stab]
      exact Ideal.smul_mem_pointwise_smul τ s P₁ hs
    · intro hs
      have hinv : τ⁻¹ • P₁ = P₁ := by
        calc τ⁻¹ • P₁ = τ⁻¹ • (τ • P₁) := by rw [hτ_stab]
          _ = P₁ := inv_smul_smul τ P₁
      rw [← hinv]
      have := Ideal.smul_mem_pointwise_smul τ⁻¹ (τ • s) P₁ hs
      rwa [inv_smul_smul] at this
  let := Ideal.Quotient.field q
  let := Ideal.Quotient.field P₁
  have hτ_fix_B : ∀ b : B, τ • algebraMap B S b - algebraMap B S b ∈ P₁ := by
    intro b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    have hcalc : g₁ • (τ • algebraMap B S b - algebraMap B S b) =
        -(g₁ • algebraMap B S b - g₂ • algebraMap B S b) := by
      have hfix_h : h_el • algebraMap B S b = algebraMap B S b :=
        smul_algebraMap_eq (⟨h_el, hh⟩ : H) b
      rw [smul_sub, ← mul_smul]
      have hgτ : g₁ * τ = g₂ * h_el := by simp only [τ, mul_assoc, mul_inv_cancel_left]
      rw [hgτ, mul_smul, hfix_h, neg_sub]
    rw [hcalc]
    exact P.neg_mem (h b)
  let fτ : (S ⧸ P₁) →+* (S ⧸ P₁) :=
    Ideal.Quotient.lift P₁ ((Ideal.Quotient.mk P₁).comp (MulSemiringAction.toRingHom G S τ))
      (fun s hs => Ideal.Quotient.eq_zero_iff_mem.mpr ((hτ_mem s).mp hs))
  let fτ_inv : (S ⧸ P₁) →+* (S ⧸ P₁) :=
    Ideal.Quotient.lift P₁ ((Ideal.Quotient.mk P₁).comp (MulSemiringAction.toRingHom G S τ⁻¹))
      (fun s hs => Ideal.Quotient.eq_zero_iff_mem.mpr (by
        have h1 : τ • (τ⁻¹ • s) ∈ P₁ := by rwa [smul_inv_smul]
        exact (hτ_mem (τ⁻¹ • s)).mpr h1))
  let σ_quot : (S ⧸ P₁) ≃ₐ[B ⧸ q] (S ⧸ P₁) :=
    { toFun := fτ
      invFun := fτ_inv
      left_inv := fun x => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk P₁ (τ⁻¹ • (τ • s)) = Ideal.Quotient.mk P₁ s
        rw [inv_smul_smul]
      right_inv := fun x => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk P₁ (τ • (τ⁻¹ • s)) = Ideal.Quotient.mk P₁ s
        rw [smul_inv_smul]
      map_mul' := fτ.map_mul
      map_add' := fτ.map_add
      commutes' := fun x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk P₁ (τ • algebraMap B S b) =
          Ideal.Quotient.mk P₁ (algebraMap B S b)
        exact Ideal.Quotient.eq.mpr (hτ_fix_B b) }
  obtain ⟨⟨h', hh'_mem⟩, hh'_eq⟩ := Ideal.Quotient.stabilizerHom_surjective H q P₁ σ_quot
  have hinert : (h' : G)⁻¹ * τ ∈ P₁.inertia G := by
    rw [mem_inertia_iff']
    intro s
    have hact := DFunLike.congr_fun hh'_eq (Ideal.Quotient.mk P₁ s)
    have h1 : Ideal.Quotient.mk P₁ ((h' : G) • s) = Ideal.Quotient.mk P₁ (τ • s) := hact
    have h2 : (h' : G) • s - τ • s ∈ P₁ := Ideal.Quotient.eq.mp h1
    have hstab_h' : (h' : G)⁻¹ • P₁ = P₁ := by
      have : (h' : G) • P₁ = P₁ := hh'_mem
      calc (h' : G)⁻¹ • P₁ = (h' : G)⁻¹ • ((h' : G) • P₁) := by rw [this]
        _ = P₁ := inv_smul_smul _ _
    have h3 : (h' : G)⁻¹ • ((h' : G) • s - τ • s) ∈ P₁ := by
      rw [← hstab_h']
      exact Ideal.smul_mem_pointwise_smul _ _ _ h2
    have h4 : (h' : G)⁻¹ • ((h' : G) • s - τ • s) = -(((h' : G)⁻¹ * τ) • s - s) := by
      rw [smul_sub, inv_smul_smul, ← mul_smul, neg_sub]
    rw [h4] at h3
    exact P₁.neg_mem_iff.mp h3
  have htriv := hall P₁ hP₁ ((h' : G)⁻¹ * τ) hinert (QuotientGroup.mk 1)
  change QuotientGroup.mk (((h' : G)⁻¹ * τ) * 1) = (QuotientGroup.mk 1 : G ⧸ H) at htriv
  rw [mul_one, QuotientGroup.eq] at htriv
  have htriv' : ((h' : G)⁻¹ * τ)⁻¹ ∈ H := by simpa only [mul_one] using htriv
  have htriv'' : (h' : G)⁻¹ * τ ∈ H := by simpa only [inv_inv] using H.inv_mem htriv'
  have hτH : τ ∈ H := by
    have := H.mul_mem h'.property htriv''
    simpa only [mul_inv_cancel_left] using this
  have hg12 : g₁⁻¹ * g₂ ∈ H := by
    have := H.mul_mem hτH (H.inv_mem hh)
    simpa only [τ, mul_inv_cancel_right] using this
  exact hne (QuotientGroup.eq.mpr hg12)

private theorem canonicalMap_bijective [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : Algebra.HasSeparableResidueFieldsAt A S ⊥)
    (sepBS : Algebra.HasSeparableResidueFieldsAt B S ⊥)
    (hall : ∀ P : Ideal S, P.IsPrime → trivialAt H P) :
    Function.Bijective (canonicalMap (A := A) (B := B) (S := S) H) := by
  let Φ := canonicalMap (A := A) (B := B) (S := S) H
  have hloc_bij : ∀ (P : Ideal S) [P.IsMaximal],
      let S_P := Localization.AtPrime P
      let Φ_P : (S_P ⊗[A] B) →ₐ[S_P] ((G ⧸ H) → S_P) :=
        Algebra.TensorProduct.lift
          (Algebra.ofId S_P ((G ⧸ H) → S_P))
          (AlgHom.pi (fun j => (IsScalarTower.toAlgHom A S S_P).comp
            (cosetAlgHom (A := A) (B := B) (S := S) H j)))
          (fun _ _ => Commute.all _ _)
      Function.Bijective Φ_P := by
    intro P hP S_P Φ_P
    classical
    let _ := Fintype.ofFinite (G ⧸ H)
    have hsurj : Function.Surjective Φ_P := by
      apply HE.interpolate Φ_P
      intro i j hij
      refine Quotient.inductionOn₂ i j (fun g₁ g₂ hne => ?_) hij
      obtain ⟨b, hb⟩ := separation_mod_max (A := A) (B := B) (S := S) H hall P g₁ g₂ hne
      refine ⟨1 ⊗ₜ[A] b, ?_⟩
      change IsUnit (1 * algebraMap S S_P (g₁ • algebraMap B S b) -
        1 * algebraMap S S_P (g₂ • algebraMap B S b))
      rw [one_mul, one_mul, ← map_sub]
      exact IsLocalization.map_units S_P (⟨_, hb⟩ : P.primeCompl)
    have : Module.Finite S_P (S_P ⊗[A] B) := inferInstance
    have : Module.Flat S_P (S_P ⊗[A] B) := inferInstance
    have : Module.Free S_P (S_P ⊗[A] B) := Module.free_of_flat_of_isLocalRing
    have hfr : Module.finrank S_P (S_P ⊗[A] B) = Nat.card (G ⧸ H) :=
      finrank_loc_eq_card_quot H sepAS sepBS P
    have hrank_le : Module.finrank S_P (S_P ⊗[A] B) ≤ Module.finrank S_P ((G ⧸ H) → S_P) := by
      rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, hfr]
    exact OrzechProperty.bijective_of_surjective_of_finrank_le Φ_P.toLinearMap hsurj hrank_le
  have hcomm_at : ∀ (P : Ideal S) [P.IsMaximal] (z : S ⊗[A] B) (j : G ⧸ H),
      let S_P := Localization.AtPrime P
      let Φ_P : (S_P ⊗[A] B) →ₐ[S_P] ((G ⧸ H) → S_P) :=
        Algebra.TensorProduct.lift
          (Algebra.ofId S_P ((G ⧸ H) → S_P))
          (AlgHom.pi (fun j => (IsScalarTower.toAlgHom A S S_P).comp
            (cosetAlgHom (A := A) (B := B) (S := S) H j)))
          (fun _ _ => Commute.all _ _)
      Φ_P (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S S_P) (AlgHom.id A B) z) j =
        algebraMap S S_P (Φ z j) := by
    intro P _ z j S_P Φ_P
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      refine Quotient.inductionOn j (fun g => ?_)
      change algebraMap S S_P s * algebraMap S S_P (g • algebraMap B S b) =
        algebraMap S S_P (s * (g • algebraMap B S b))
      rw [map_mul]
    | add u v hu hv =>
      simp only [map_add, Pi.add_apply, hu, hv]
  constructor
  · -- Injectivity: localize at any maximal ideal P; flat base change preserves injectivity
    obtain ⟨P, hP_max⟩ := Ideal.exists_maximal S
    have := hP_max
    let S_P := Localization.AtPrime P
    have hinj_loc : Function.Injective (algebraMap S S_P) :=
      IsLocalization.injective S_P P.primeCompl_le_nonZeroDivisors
    have hinj_tensor : Function.Injective
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S S_P) (AlgHom.id A B)) :=
      Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom A S S_P).toLinearMap hinj_loc
    intro x y hxy
    apply hinj_tensor
    apply (hloc_bij P).1
    funext j
    rw [hcomm_at P x j, hcomm_at P y j, hxy]
  · -- Surjectivity: clear denominators at every maximal ideal P
    intro f
    let R_sub : Submodule S ((G ⧸ H) → S) := Φ.toLinearMap.range
    suffices hf : f ∈ R_sub by
      obtain ⟨z, hz⟩ := hf
      exact ⟨z, hz⟩
    let I : Ideal S := {
      carrier := {s : S | s • f ∈ R_sub},
      zero_mem' := by simp only [Set.mem_ofPred_eq, zero_smul, Submodule.zero_mem], add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_smul]
        exact R_sub.add_mem ha hb,
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul]
        exact R_sub.smul_mem c ha
    }
    by_contra hnot
    have hI_ne : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : S) ∈ I := htop.symm ▸ Submodule.mem_top
      exact hnot (by simpa only [I, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, one_smul] using h1)
    obtain ⟨P, hP_max, hIP⟩ := Ideal.exists_le_maximal I hI_ne
    have := hP_max
    let S_P := Localization.AtPrime P
    let ι_P : (S ⊗[A] B) →ₐ[A] (S_P ⊗[A] B) :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S S_P) (AlgHom.id A B)
    obtain ⟨z_P, hz_P⟩ := (hloc_bij P).2 (fun j => algebraMap S S_P (f j))
    have hclear : ∃ (s : P.primeCompl) (z : S ⊗[A] B),
        (algebraMap S S_P s.val) • z_P = ι_P z := by
      clear hz_P
      induction z_P using TensorProduct.inductionOn with
      | tmul r b =>
        obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
        refine ⟨s, x ⊗ₜ[A] b, ?_⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, IsLocalization.mk'_spec S_P x s]
        rfl
      | add u v hu hv =>
        obtain ⟨s₁, z₁, h1⟩ := hu
        obtain ⟨s₂, z₂, h2⟩ := hv
        refine ⟨s₁ * s₂, s₂.val • z₁ + s₁.val • z₂, ?_⟩
        have hι_smul : ∀ (c : S) (w : S ⊗[A] B), ι_P (c • w) = (algebraMap S S_P c) • ι_P w := by
          intro c w
          induction w using TensorProduct.inductionOn with
          | tmul s b =>
            change (algebraMap S S_P (c * s)) ⊗ₜ[A] b = (algebraMap S S_P c) • ((algebraMap S S_P s) ⊗ₜ[A] b)
            rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
          | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
        rw [Submonoid.coe_mul, map_mul, smul_add, map_add, hι_smul, hι_smul, ← h1, ← h2,
          mul_smul, mul_smul, smul_comm (algebraMap S S_P s₁.val) (algebraMap S S_P s₂.val)]
    obtain ⟨s, z, hsz⟩ := hclear
    have hfz : Φ z = s.val • f := by
      funext j
      apply IsLocalization.injective S_P P.primeCompl_le_nonZeroDivisors
      rw [← hcomm_at P z j, ← hsz, map_smul, Pi.smul_apply, hz_P]
      change algebraMap S S_P s.val * algebraMap S S_P (f j) = algebraMap S S_P (s.val * f j)
      rw [map_mul]
    exact s.property (hIP ⟨z, hfz⟩)

/-! ### Step 6: Main theorem -/

theorem criterion [IsGaloisGroup G A S] [IsGaloisGroup H B S]
    (sepAS : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A S p)
    (sepBS : ∀ (q : Ideal B) [q.IsPrime], Algebra.HasSeparableResidueFieldsAt B S q)
    (sepAB : ∀ (p : Ideal A) [p.IsPrime], Algebra.HasSeparableResidueFieldsAt A B p) :
    (∀ (P : Ideal S) (_ : P.IsPrime),
      (trivialAt H P ↔ ∀ (q : Ideal B) [q.IsPrime], q.under A = P.under A →
        q.ramificationIdx A = 1) ∧
      (trivialAt H P ↔ ∀ (q : Ideal B) [q.IsPrime], q.under A = P.under A →
        Algebra.IsUnramifiedAt A q)) ∧
    ((∀ P : Ideal S, P.IsPrime → trivialAt H P) ↔ Algebra.Etale A B) ∧
    (Algebra.Etale A B ↔
      ∃ e : (S ⊗[A] B) ≃ₐ[S] ((G ⧸ H) → S),
        (∀ s b (g : G), e (s ⊗ₜ[A] b) (g : G ⧸ H) =
          s * (g • algebraMap B S b)) ∧
        ∀ (g : G) (f : S →ₐ[A] S), (∀ s, f s = g • s) →
          ∀ (z : S ⊗[A] B) (j : G ⧸ H),
            e (Algebra.TensorProduct.map f (AlgHom.id A B) z) (g • j) =
              g • e z j) := by
  have _ : True := (fun (_ : Module.Finite B S) (_ : Module.Flat A S) => trivial)
    inferInstance inferInstance
  refine ⟨fun P hP => ⟨trivialAt_iff_ramIdx H sepAS sepBS P,
      trivialAt_iff_unramifiedAt H sepAS sepBS sepAB P⟩,
    forall_trivialAt_iff_etale H sepAS sepBS sepAB, ?_⟩
  constructor
  · intro het
    have hall : ∀ P : Ideal S, P.IsPrime → trivialAt H P :=
      (forall_trivialAt_iff_etale H sepAS sepBS sepAB).mpr het
    have hbij := canonicalMap_bijective H (sepAS ⊥) (sepBS ⊥) hall
    refine ⟨AlgEquiv.ofBijective (canonicalMap (A := A) (B := B) (S := S) H) hbij,
      canonicalMap_tmul H, canonicalMap_equivariant H⟩
  · rintro ⟨e, _, _⟩
    have : Algebra.Etale S ((G ⧸ H) → S) := inferInstance
    have : Algebra.Etale S (S ⊗[A] B) := Algebra.Etale.of_equiv e.symm
    have : Module.FaithfullyFlat A S := by
      rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
      refine ⟨inferInstance, fun m hm => ?_⟩
      obtain ⟨M, hM_max, hmM⟩ := Ideal.exists_le_maximal m hm
      have : M.IsPrime := hM_max.isPrime
      have : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
      obtain ⟨P, -, hP, hPunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := S) M
        ⊥ (by rw [Ideal.under_bot]; exact bot_le)
      intro htop
      have hle : Ideal.map (algebraMap A S) m ≤ P := by
        rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, hPunder]
        exact hmM
      have hmap_top : Ideal.map (algebraMap A S) m = ⊤ := by
        have h1 : (1 : S) ∈ m • (⊤ : Submodule A S) := htop.symm ▸ Submodule.mem_top
        rw [Ideal.smul_top_eq_map] at h1
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
      rw [hmap_top] at hle
      exact hP.ne_top (top_le_iff.mp hle)
    exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S

end Liuxiv.OrbitEtaleCriterion
end
