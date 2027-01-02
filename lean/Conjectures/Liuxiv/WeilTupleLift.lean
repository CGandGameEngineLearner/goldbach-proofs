import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ExtendCore
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Tensor

noncomputable section
namespace Liuxiv.WeilTupleLift
open IntermediateField
open scoped TensorProduct

variable {k Ω I : Type} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Fintype I] (x : I → Ω) (K : I → IntermediateField k Ω)

private lemma frac_of_adjoin {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (A : Subalgebra k Ω) (S : Set Ω) (hSA : S ⊆ (A : Set Ω)) :
    ∀ r : adjoin k S, ∃ a b : A, b ≠ 0 ∧ r.val * b.val = a.val := by
  let S_frac : IntermediateField k Ω :=
    { carrier := {y : Ω | ∃ a b : A, b ≠ 0 ∧ y * b.val = a.val}, add_mem' := by
        rintro y₁ y₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (y₁ + y₂) * (b₁.val * b₂.val) = a₁.val * b₂.val + a₂.val * b₁.val
        linear_combination b₂.val * h₁ + b₁.val * h₂
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro y₁ y₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (y₁ * y₂) * (b₁.val * b₂.val) = a₁.val * a₂.val
        calc y₁ * y₂ * (b₁.val * b₂.val) = (y₁ * b₁.val) * (y₂ * b₂.val) := by ring
          _ = a₁.val * a₂.val := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro y ⟨a, b, hb, h⟩
        by_cases hy : y = 0
        · subst hy; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            intro ha0
            have h1 : y * b.val = 0 := by rw [h, ha0]; rfl
            have hb0 : b.val ≠ 0 := fun h0 => hb (Subtype.ext h0)
            exact (mul_eq_zero.mp h1).elim hy hb0
          refine ⟨b, a, ha, ?_⟩
          calc y⁻¹ * a.val = y⁻¹ * (y * b.val) := by rw [← h]
            _ = b.val := inv_mul_cancel_left₀ hy b.val
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, one_ne_zero, by simp⟩ }
  have hle : adjoin k S ≤ S_frac := by
    rw [adjoin_le_iff]
    intro y hy
    exact ⟨⟨y, hSA hy⟩, 1, one_ne_zero, by simp⟩
  intro r
  exact hle r.2

private lemma isAlgebraic_of_frac {R₀ Ω : Type} [CommRing R₀] [IsDomain R₀] [Field Ω]
    [Algebra R₀ Ω] {F : Type} [Field F] [Algebra F Ω]
    (hfrac : ∀ r : F, ∃ a b : R₀, b ≠ 0 ∧ algebraMap F Ω r * algebraMap R₀ Ω b = algebraMap R₀ Ω a)
    (hinjR : Function.Injective (algebraMap R₀ Ω))
    {z : Ω} (hz : IsAlgebraic F z) : IsAlgebraic R₀ z := by
  classical
  obtain ⟨p, hp_ne, hp_eval⟩ := hz
  choose num den hden_ne hfr using fun n => hfrac (p.coeff n)
  let B : R₀ := ∏ n ∈ p.support, den n
  have hB_ne : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hden_ne n
  have hB_val_ne : algebraMap R₀ Ω B ≠ 0 := fun h0 => hB_ne (hinjR (h0.trans (map_zero _).symm))
  have hmul : ∀ n ∈ p.support, ∃ c : R₀, algebraMap R₀ Ω c = algebraMap R₀ Ω B * algebraMap F Ω (p.coeff n) := by
    intro n hn
    let B' : R₀ := ∏ m ∈ p.support.erase n, den m
    have hB_eq : B = den n * B' := (Finset.mul_prod_erase p.support den hn).symm
    refine ⟨num n * B', ?_⟩
    rw [map_mul, hB_eq, map_mul]
    calc algebraMap R₀ Ω (num n) * algebraMap R₀ Ω B'
        = (algebraMap F Ω (p.coeff n) * algebraMap R₀ Ω (den n)) * algebraMap R₀ Ω B' := by rw [← hfr n]
      _ = algebraMap R₀ Ω (den n) * algebraMap R₀ Ω B' * algebraMap F Ω (p.coeff n) := by ring
  let q : Polynomial R₀ :=
    ∑ n ∈ p.support,
      Polynomial.C (if hn : n ∈ p.support then Classical.choose (hmul n hn) else 0) * Polynomial.X ^ n
  have hq_ne : q ≠ 0 := by
    obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp_ne
    intro h0
    have hc0 : q.coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [← Polynomial.lcoeff_apply, map_sum] at hc0
    rw [Finset.sum_eq_single n] at hc0
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one, hn, ↓reduceDIte] at hc0
      have hval := Classical.choose_spec (hmul n hn)
      rw [hc0, map_zero] at hval
      have hcn : algebraMap F Ω (p.coeff n) ≠ 0 :=
        (map_ne_zero _).mpr (Polynomial.mem_support_iff.mp hn)
      exact (mul_eq_zero.mp hval.symm).elim hB_val_ne hcn
    · intro m _ hmn
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        hmn.symm, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd hn hnot
  have hq_eval : Polynomial.aeval z q = 0 := by
    rw [map_sum]
    have hterm : ∀ n ∈ p.support,
        Polynomial.aeval z
          (Polynomial.C (if hn : n ∈ p.support then Classical.choose (hmul n hn) else 0) * Polynomial.X ^ n) =
          algebraMap R₀ Ω B * (algebraMap F Ω (p.coeff n) * z ^ n) := by
      intro n hn
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hn, ↓reduceDIte]
      rw [Classical.choose_spec (hmul n hn), mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h1 := hp_eval
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
    rw [h1, mul_zero]
  exact ⟨q, hq_ne, hq_eval⟩

private lemma isAlgebraic_inv_field {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {y : Ω} (hy : IsAlgebraic F y) : IsAlgebraic F y⁻¹ := by
  by_cases h0 : y = 0
  · subst h0; simp [isAlgebraic_zero]
  · obtain ⟨p, hp_ne, hp_eval⟩ := hy
    let q : Polynomial F := p.reverse
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h1 := congrArg Polynomial.natTrailingDegree hq0
      exact hp_ne (Polynomial.reverse_eq_zero.mp hq0)
    -- Simpler: use IsIntegral since F is a field!
    -- Actually, Polynomial.aeval y⁻¹ (p.reverse) = (y⁻¹)^p.natDegree * aeval y p? Wait: reverse uses natDegree + natTrailingDegree!
    -- Even simpler: direct sum ∑ n ∈ p.support, C (p.coeff n) * X ^ (p.natDegree - n)!
    let r : Polynomial F :=
      ∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ (p.natDegree - n)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hdeg_mem : p.natDegree ∈ p.support := Polynomial.natDegree_mem_support_of_ne_zero hp_ne
      have hc0 : r.coeff 0 = 0 := by rw [hr0, Polynomial.coeff_zero]
      rw [← Polynomial.lcoeff_apply, map_sum] at hc0
      rw [Finset.sum_eq_single p.natDegree] at hc0
      · simp only [Polynomial.lcoeff_apply, Nat.sub_self, pow_zero, mul_one,
          Polynomial.coeff_C_zero] at hc0
        exact (Polynomial.mem_support_iff.mp hdeg_mem) hc0
      · intro n hn hne
        have hlt : n < p.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp n hn) hne
        have hpos : p.natDegree - n ≠ 0 := by omega
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          hpos.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hdeg_mem hnot
    have hr_eval : Polynomial.aeval y⁻¹ r = 0 := by
      rw [map_sum]
      have hterm : ∀ n ∈ p.support,
          Polynomial.aeval y⁻¹ (Polynomial.C (p.coeff n) * Polynomial.X ^ (p.natDegree - n)) =
            (y⁻¹) ^ p.natDegree * (algebraMap F Ω (p.coeff n) * y ^ n) := by
        intro n hn
        have hle : n ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hy_pow : (y⁻¹) ^ (p.natDegree - n) = (y⁻¹) ^ p.natDegree * y ^ n := by
          have h1 : y ^ n * (y⁻¹) ^ (p.natDegree - n) = y ^ n * ((y⁻¹) ^ p.natDegree * y ^ n) := by
            have : (y⁻¹) ^ p.natDegree * y ^ n = (y⁻¹) ^ (p.natDegree - n) := by
              calc (y⁻¹) ^ p.natDegree * y ^ n
                  = (y⁻¹) ^ (p.natDegree - n + n) * y ^ n := by rw [Nat.sub_add_cancel hle]
                _ = (y⁻¹) ^ (p.natDegree - n) * ((y⁻¹) ^ n * y ^ n) := by rw [pow_add, mul_assoc]
                _ = (y⁻¹) ^ (p.natDegree - n) * (y⁻¹ * y) ^ n := by rw [mul_pow]
                _ = (y⁻¹) ^ (p.natDegree - n) := by rw [inv_mul_cancel₀ h0, one_pow, mul_one]
            rw [this]
          exact mul_left_cancel₀ (pow_ne_zero n h0) h1
        rw [hy_pow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h1 := hp_eval
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
      rw [h1, mul_zero]
    exact ⟨r, hr_ne, hr_eval⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [Fintype I] in
private lemma transcendental_over_others
    (ind : AlgebraicIndependent k x)
    (mem : ∀ i, x i ∈ K i)
    (alg : ∀ i, ∀ z : K i, IsAlgebraic (adjoin k ({x i} : Set Ω)) z.val)
    (i : I) :
    Transcendental ↥(⨆ j : {j // j ≠ i}, K j.val : IntermediateField k Ω) (x i) := by
  classical
  let D : IntermediateField k Ω := ⨆ j : {j // j ≠ i}, K j.val
  let R : IntermediateField k Ω := adjoin k (Set.range (fun j : {j // j ≠ i} => x j.val))
  have hR_le_D : R ≤ D := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact le_iSup (fun j : {j // j ≠ i} => K j.val) j (mem j.val)
  -- Every element of D is algebraic over R
  let AlgR : IntermediateField k Ω :=
    { carrier := {y : Ω | IsAlgebraic R y}, add_mem' := fun {y₁ y₂} h₁ h₂ =>
        (h₁.isIntegral.add h₂.isIntegral).isAlgebraic
      zero_mem' := isAlgebraic_zero
      mul_mem' := fun {y₁ y₂} h₁ h₂ => (h₁.isIntegral.mul h₂.isIntegral).isAlgebraic
      one_mem' := isAlgebraic_one
      inv_mem' := fun {y} hy => isAlgebraic_inv_field hy
      algebraMap_mem' := fun c =>
        show IsAlgebraic R (algebraMap R Ω (algebraMap k R c)) from isAlgebraic_algebraMap _ }
  have hD_le_AlgR : D ≤ AlgR := by
    refine iSup_le fun j z hz => ?_
    have hsub : adjoin k ({x j.val} : Set Ω) ≤ R := by
      rw [adjoin_le_iff]
      rintro _ rfl
      exact subset_adjoin k _ ⟨j, rfl⟩
    let incl : adjoin k ({x j.val} : Set Ω) →+* R :=
      (Subalgebra.inclusion (show (adjoin k ({x j.val} : Set Ω)).toSubalgebra ≤ R.toSubalgebra
        from hsub)).toRingHom
    have halg_z : IsAlgebraic (adjoin k ({x j.val} : Set Ω)) z := alg j.val ⟨z, hz⟩
    obtain ⟨p, hp_ne, hp_eval⟩ := halg_z
    refine ⟨p.map incl, Polynomial.map_ne_zero hp_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp_eval
  -- x i is transcendental over A = Algebra.adjoin k (Set.range (fun j ≠ i => x j))
  let eSub : {j // j ≠ i} → Ω := fun j => x j.val
  let A : Subalgebra k Ω := Algebra.adjoin k (Set.range eSub)
  have hxi_trans_A : Transcendental A (x i) := by
    intro halgA
    obtain ⟨p, hp_ne, hp_eval⟩ := halgA
    have hA_sub : A ≤ (MvPolynomial.aeval eSub : MvPolynomial {j // j ≠ i} k →ₐ[k] Ω).range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j, by simp [eSub]⟩
    have hex_lift : ∀ a : A, ∃ q : MvPolynomial {j // j ≠ i} k, MvPolynomial.aeval eSub q = a.val :=
      fun a => hA_sub a.2
    choose liftCoeff hliftCoeff using hex_lift
    let incl : MvPolynomial {j // j ≠ i} k →ₐ[k] MvPolynomial I k :=
      MvPolynomial.rename Subtype.val
    let Q : MvPolynomial I k :=
      ∑ n ∈ p.support, incl (liftCoeff (p.coeff n)) * (MvPolynomial.X i) ^ n
    have hQ_eval : MvPolynomial.aeval x Q = 0 := by
      rw [map_sum]
      have hterm : ∀ n ∈ p.support,
          MvPolynomial.aeval x (incl (liftCoeff (p.coeff n)) * (MvPolynomial.X i) ^ n) =
            (p.coeff n).val * (x i) ^ n := by
        intro n _
        rw [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
        congr 1
        exact hliftCoeff (p.coeff n)
      rw [Finset.sum_congr rfl hterm]
      have h1 := hp_eval
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
      exact h1
    have hQ_zero : Q = 0 := (algebraicIndependent_iff.mp ind) Q hQ_eval
    obtain ⟨n, hn_supp⟩ := Polynomial.support_nonempty.mpr hp_ne
    have hcn_ne : p.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn_supp
    let splitHom : MvPolynomial I k →ₐ[k] Polynomial (MvPolynomial {j // j ≠ i} k) :=
      MvPolynomial.aeval fun j =>
        if hji : j = i then Polynomial.X
        else Polynomial.C (MvPolynomial.X ⟨j, hji⟩)
    have hsplit_incl : ∀ q : MvPolynomial {j // j ≠ i} k,
        splitHom (incl q) = Polynomial.C q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [splitHom, incl]
      | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X q j hq =>
        simp only [map_mul, hq, incl, MvPolynomial.rename_X, splitHom, MvPolynomial.aeval_X,
          j.2, ↓reduceDIte]
    have hsplit_Q : splitHom Q = ∑ m ∈ p.support, Polynomial.C (liftCoeff (p.coeff m)) * Polynomial.X ^ m := by
      simp only [Q, map_sum, map_mul, map_pow, hsplit_incl]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [splitHom]
    have hsplit_0 : splitHom Q = 0 := by rw [hQ_zero, map_zero]
    have hcoeff_n : (splitHom Q).coeff n = liftCoeff (p.coeff n) := by
      rw [hsplit_Q, ← Polynomial.lcoeff_apply, map_sum]
      rw [Finset.sum_eq_single n]
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro m _ hmn
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          hmn.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hn_supp hnot
    have hlift_0 : liftCoeff (p.coeff n) = 0 := by
      rw [← hcoeff_n, hsplit_0, Polynomial.coeff_zero]
    have hval_0 : (p.coeff n).val = 0 := by
      rw [← hliftCoeff (p.coeff n), hlift_0, map_zero]
    exact hcn_ne (Subtype.ext hval_0)
  have hxi_trans_R : Transcendental R (x i) := fun halgR =>
    hxi_trans_A (isAlgebraic_of_frac (frac_of_adjoin A (Set.range eSub) Algebra.subset_adjoin)
      Subtype.val_injective halgR)
  intro halgD
  let : Algebra R D := RingHom.toAlgebra (Subalgebra.inclusion (show R.toSubalgebra ≤ D.toSubalgebra from hR_le_D)).toRingHom
  have : IsScalarTower R D Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral R D := ⟨fun d =>
    isIntegral_algebraMap_iff.mp (hD_le_AlgR d.2).isIntegral⟩
  have hxi_int : IsIntegral R (x i) := isIntegral_trans (R := R) (A := D) (B := Ω) (x := x i) halgD.isIntegral
  exact hxi_trans_R hxi_int.isAlgebraic

omit [IsAlgClosed k] [IsAlgClosed Ω] [Fintype I] in
private lemma isAlgebraic_K_over_adjoin
    (mem : ∀ i, x i ∈ K i)
    (alg : ∀ i, ∀ z : K i, IsAlgebraic (adjoin k ({x i} : Set Ω)) z.val)
    (i : I) (a : K i) :
    IsAlgebraic (Algebra.adjoin k ({(⟨x i, mem i⟩ : K i)} : Set (K i))) a := by
  let S₀ : Subalgebra k (K i) := Algebra.adjoin k ({(⟨x i, mem i⟩ : K i)} : Set (K i))
  let A₀ : Subalgebra k Ω := S₀.map (K i).val
  have hfracA : ∀ r : adjoin k ({x i} : Set Ω), ∃ p q : A₀, q ≠ 0 ∧ r.val * q.val = p.val :=
    frac_of_adjoin A₀ {x i} (by
      rintro _ rfl
      exact ⟨⟨x i, mem i⟩, Algebra.subset_adjoin rfl, rfl⟩)
  have hfracS : ∀ r : adjoin k ({x i} : Set Ω), ∃ p q : S₀, q ≠ 0 ∧ r.val * q.val.val = p.val.val := by
    intro r
    rcases hfracA r with ⟨⟨_, p, hp, rfl⟩, ⟨_, q, hq, rfl⟩, hqne, heq⟩
    refine ⟨⟨p, hp⟩, ⟨q, hq⟩, fun h0 => hqne (Subtype.ext (congrArg (fun u : S₀ => u.val.val) h0)), heq⟩
  have halgΩ : IsAlgebraic S₀ a.val := by
    let : Algebra S₀ Ω := RingHom.toAlgebra ((K i).val.toRingHom.comp S₀.val.toRingHom)
    exact isAlgebraic_of_frac (R₀ := S₀) (F := adjoin k ({x i} : Set Ω))
      hfracS (fun u v h => Subtype.ext (Subtype.ext h)) (alg i a)
  obtain ⟨p, hp_ne, hp_eval⟩ := halgΩ
  refine ⟨p, hp_ne, ?_⟩
  apply Subtype.ext
  have h1 : (Polynomial.aeval a p).val = Polynomial.aeval a.val p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def, Polynomial.sum_def]
    change (K i).val (∑ n ∈ p.support, (p.coeff n).val * a ^ n) = _
    rw [map_sum]
    rfl
  rw [h1]
  exact hp_eval

private lemma liftEquiv_injective_of_trans {C D L Ω : Type} [Field C] [IsAlgClosed C]
    [Field D] [Field L] [Field Ω] [Algebra C D] [Algebra C L] [Algebra C Ω] [Algebra D Ω]
    [IsScalarTower C D Ω] (u : L →ₐ[C] Ω) (t : L) (htrans : Transcendental D (u t))
    (hL : ∀ a : L, IsAlgebraic (Algebra.adjoin C ({t} : Set L)) a) :
    Function.Injective (AlgHom.liftEquiv C D L Ω u) := by
  have : IsDomain (D ⊗[C] L) := GD.tensorDomain C D L
  let χ : L →ₐ[C] D ⊗[C] L := Algebra.TensorProduct.includeRight
  let φ : D ⊗[C] L →ₐ[D] Ω := AlgHom.liftEquiv C D L Ω u
  have he (a : L) : φ (χ a) = u a := by
    change (1 : D) • u a = u a
    rw [one_smul]
  refine GD.inj φ (χ t) (by rwa [he]) ?_
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ hp hq => exact hp.add hq
  | tmul d a =>
    let A := Algebra.adjoin D ({χ t} : Set (D ⊗[C] L))
    let d' : A := ⟨algebraMap D (D ⊗[C] L) d, A.algebraMap_mem d⟩
    have hd : (d ⊗ₜ[C] a) = algebraMap A (D ⊗[C] L) d' * χ a := by
      change (d ⊗ₜ[C] a) = (d ⊗ₜ[C] (1 : L)) * ((1 : D) ⊗ₜ[C] a)
      simp
    rw [hd]
    exact (isAlgebraic_algebraMap d').mul (GD.transfer χ (D := D) (hL a))

private lemma linearDisjoint_of_trans {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    (D L : IntermediateField k Ω) (t : L) (htrans : Transcendental D t.val)
    (hL : ∀ a : L, IsAlgebraic (Algebra.adjoin k ({t} : Set L)) a) :
    L.LinearDisjoint D := by
  have hφ_inj : Function.Injective (AlgHom.liftEquiv k D L Ω L.val) :=
    liftEquiv_injective_of_trans (C := k) (D := D) (L := L) (Ω := Ω) L.val t htrans hL
  rw [IntermediateField.linearDisjoint_comm, IntermediateField.linearDisjoint_iff',
    Subalgebra.linearDisjoint_iff, Submodule.linearDisjoint_iff]
  have hmul_eq : ∀ y : D ⊗[k] L,
      (Subalgebra.toSubmodule D.toSubalgebra).mulMap (Subalgebra.toSubmodule L.toSubalgebra) y =
        AlgHom.liftEquiv k D L Ω L.val y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | tmul d a => rfl
  intro y₁ y₂ h
  apply hφ_inj
  rwa [← hmul_eq y₁, ← hmul_eq y₂]

omit [IsAlgClosed Ω] [Fintype I] in
private lemma linearDisjoint_others
    (ind : AlgebraicIndependent k x)
    (mem : ∀ i, x i ∈ K i)
    (alg : ∀ i, ∀ z : K i, IsAlgebraic (adjoin k ({x i} : Set Ω)) z.val)
    (i : I) :
    (K i).LinearDisjoint ↥(⨆ j : {j // j ≠ i}, K j.val : IntermediateField k Ω) :=
  linearDisjoint_of_trans (⨆ j : {j // j ≠ i}, K j.val) (K i) ⟨x i, mem i⟩
    (transcendental_over_others x K ind mem alg i)
    (isAlgebraic_K_over_adjoin x K mem alg i)

theorem simultaneous (ind : AlgebraicIndependent k x)
    (gen : ∀ z : Ω, IsAlgebraic (adjoin k (Set.range x)) z)
    (mem : ∀ i, x i ∈ K i)
    (alg : ∀ i, ∀ z : K i, IsAlgebraic (adjoin k ({x i} : Set Ω)) z.val) :
    (∀ i, (K i).LinearDisjoint ↥(⨆ j : {j // j ≠ i}, K j.val : IntermediateField k Ω)) ∧
    ∀ f : ∀ i, K i ≃ₐ[k] K i, ∃ ε : Ω ≃ₐ[k] Ω,
      ∀ i (z : K i), ε z.val = (f i z).val := by
  classical
  refine ⟨fun i => linearDisjoint_others x K ind mem alg i, fun f => ?_⟩
  have hsingle : ∀ i : I, ∃ g : Ω ≃ₐ[k] Ω,
      (∀ z : K i, g z.val = (f i z).val) ∧
      (∀ j : I, j ≠ i → ∀ z : K j, g z.val = z.val) := by
    intro i
    let D : IntermediateField k Ω := ⨆ j : {j // j ≠ i}, K j.val
    have htrans : Transcendental D (x i) := transcendental_over_others x K ind mem alg i
    have : IsDomain (D ⊗[k] K i) := GD.tensorDomain k D (K i)
    have hL : ∀ a : K i, IsAlgebraic (Algebra.adjoin k ({(⟨x i, mem i⟩ : K i)} : Set (K i))) a :=
      isAlgebraic_K_over_adjoin x K mem alg i
    have hΩ : ∀ z : Ω, IsAlgebraic (Algebra.adjoin D ({x i} : Set Ω)) z := by
      intro z
      let A := Algebra.adjoin D ({x i} : Set Ω)
      let A_k : Subalgebra k Ω := A.restrictScalars k
      have hfracA : ∀ r : adjoin k (Set.range x), ∃ p q : A_k, q ≠ 0 ∧ r.val * q.val = p.val :=
        frac_of_adjoin A_k (Set.range x) (by
          rintro _ ⟨j, rfl⟩
          by_cases hji : j = i
          · subst hji; exact Algebra.subset_adjoin rfl
          · have hxjD : x j ∈ D := le_iSup (fun m : {m // m ≠ i} => K m.val) ⟨j, hji⟩ (mem j)
            exact A.algebraMap_mem ⟨x j, hxjD⟩)
      exact isAlgebraic_of_frac (R₀ := A) (F := adjoin k (Set.range x))
        hfracA Subtype.val_injective (gen z)
    obtain ⟨g, hg⟩ := GD.lift_one (C := k) (D := D) (L := K i) (Ω := Ω) (K i).val ⟨x i, mem i⟩ hL htrans hΩ (f i)
    refine ⟨g.restrictScalars k, fun z => hg z, fun j hji z => ?_⟩
    have hzD : z.val ∈ D := le_iSup (fun m : {m // m ≠ i} => K m.val) ⟨j, hji⟩ z.2
    exact g.commutes ⟨z.val, hzD⟩
  choose g hg_self hg_other using hsingle
  have hcomp : ∀ s : Finset I, ∃ ε : Ω ≃ₐ[k] Ω,
      (∀ i ∈ s, ∀ z : K i, ε z.val = (f i z).val) ∧
      (∀ i ∉ s, ∀ z : K i, ε z.val = z.val) := by
    intro s
    refine Finset.induction_on s ⟨AlgEquiv.refl, by simp, fun _ _ _ => rfl⟩ ?_
    intro a s ha ih
    obtain ⟨ε₀, hε₀_in, hε₀_out⟩ := ih
    refine ⟨ε₀.trans (g a), ?_, ?_⟩
    · intro i hi z
      rw [AlgEquiv.trans_apply]
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hε₀_out i ha z, hg_self i z]
      · have hia : i ≠ a := fun h => ha (h ▸ his)
        rw [hε₀_in i his z, hg_other a i hia (f i z)]
    · intro i hi z
      rw [AlgEquiv.trans_apply]
      have hia : i ≠ a := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
      have his : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
      rw [hε₀_out i his z, hg_other a i hia z]
  obtain ⟨ε, hε, _⟩ := hcomp Finset.univ
  exact ⟨ε, fun i z => hε i (Finset.mem_univ i) z⟩

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]

def phi (m : ℤ) : Ω ≃+* Ω := (frobeniusEquiv Ω p) ^ m

theorem liftTuple (ind : AlgebraicIndependent k x)
    (gen : ∀ z : Ω, IsAlgebraic (adjoin k (Set.range x)) z)
    (mem : ∀ i, x i ∈ K i)
    (alg : ∀ i, ∀ z : K i, IsAlgebraic (adjoin k ({x i} : Set Ω)) z.val)
    (perfect : ∀ i (z : Ω), z ^ p ∈ K i → z ∈ K i)
    (e a : ℕ) (he : 0 < e) (ha : 0 < a) (n : I → ℤ)
    (γ : ∀ i, K i ≃+* K i)
    (constants : ∀ i (c : k),
      (γ i (algebraMap k (K i) c)).val =
        phi p (-((e : ℤ) * a * n i)) (algebraMap k Ω c)) :
    ∃ ε : Ω ≃ₐ[k] Ω,
      (∀ i (z : K i), ε z.val = phi p ((e : ℤ) * a * n i) (γ i z).val) ∧
      (∀ i (z : K i),
        phi p (-((e : ℤ) * ((a : ℤ) * n i))) (ε z.val) = (γ i z).val) ∧
      (∀ i (z : K i) (m : ℕ), γ i (z ^ (p ^ m)) = z ^ (p ^ m) →
        ε z.val = phi p ((e : ℤ) * a * n i) z.val) ∧
      ∀ η : Ω ≃ₐ[k] Ω,
        (∀ i (z : K i), η z.val = phi p ((e : ℤ) * a * n i) (γ i z).val) ↔
        ∀ z ∈ (⨆ i, K i : IntermediateField k Ω), (ε⁻¹ * η) z = z := by
  classical
  have _ : True := (fun (_ : 0 < e) (_ : 0 < a) => trivial) he ha
  have hphi_mem : ∀ (i : I) (m : ℤ) (z : Ω), z ∈ K i → phi p m z ∈ K i := by
    intro i m
    have hpos : ∀ (r : ℕ) (z : Ω), z ∈ K i → ((frobeniusEquiv Ω p) ^ r) z ∈ K i := by
      intro r
      induction r with
      | zero => intro z hz; exact hz
      | succ r ih =>
        intro z hz
        rw [pow_succ']
        change ((frobeniusEquiv Ω p ^ r) z) ^ p ∈ K i
        exact (K i).toSubalgebra.pow_mem (ih z hz) p
    have hneg : ∀ (r : ℕ) (z : Ω), z ∈ K i → (((frobeniusEquiv Ω p)⁻¹) ^ r) z ∈ K i := by
      intro r
      induction r with
      | zero => intro z hz; exact hz
      | succ r ih =>
        intro z hz
        rw [pow_succ']
        apply perfect i
        change (frobeniusEquiv Ω p) ((frobeniusEquiv Ω p).symm ((((frobeniusEquiv Ω p)⁻¹) ^ r) z)) ∈ K i
        rw [RingEquiv.apply_symm_apply]
        exact ih z hz
    rcases m with r | r
    · intro z hz
      change ((frobeniusEquiv Ω p) ^ (r : ℤ)) z ∈ K i
      rw [zpow_natCast]
      exact hpos r z hz
    · intro z hz
      change ((frobeniusEquiv Ω p) ^ Int.negSucc r) z ∈ K i
      rw [zpow_negSucc, ← inv_pow]
      exact hneg (r + 1) z hz
  have hphi_add : ∀ (m₁ m₂ : ℤ) (z : Ω), phi p m₁ (phi p m₂ z) = phi p (m₁ + m₂) z := by
    intro m₁ m₂ z
    change ((frobeniusEquiv Ω p) ^ m₁ * (frobeniusEquiv Ω p) ^ m₂) z = ((frobeniusEquiv Ω p) ^ (m₁ + m₂)) z
    rw [← zpow_add]
  let f : ∀ i : I, K i ≃ₐ[k] K i := fun i =>
    { toFun := fun z => ⟨phi p ((e : ℤ) * a * n i) (γ i z).val, hphi_mem i _ _ (γ i z).2⟩
      invFun := fun z => (γ i).symm ⟨phi p (-((e : ℤ) * a * n i)) z.val, hphi_mem i _ _ z.2⟩
      left_inv := fun z => by
        have h1 : (⟨phi p (-((e : ℤ) * a * n i)) (phi p ((e : ℤ) * a * n i) (γ i z).val),
            hphi_mem i _ _ (hphi_mem i _ _ (γ i z).2)⟩ : K i) = γ i z := by
          apply Subtype.ext
          change phi p (-((e : ℤ) * a * n i)) (phi p ((e : ℤ) * a * n i) (γ i z).val) = (γ i z).val
          rw [hphi_add, neg_add_cancel]
          rfl
        dsimp only
        rw [h1, RingEquiv.symm_apply_apply]
      right_inv := fun z => by
        apply Subtype.ext
        change phi p ((e : ℤ) * a * n i) (γ i ((γ i).symm ⟨phi p (-((e : ℤ) * a * n i)) z.val, hphi_mem i _ _ z.2⟩)).val = z.val
        rw [RingEquiv.apply_symm_apply]
        change phi p ((e : ℤ) * a * n i) (phi p (-((e : ℤ) * a * n i)) z.val) = z.val
        rw [hphi_add, add_neg_cancel]
        rfl
      map_mul' := fun z₁ z₂ => by
        apply Subtype.ext
        change phi p _ (γ i (z₁ * z₂)).val = phi p _ (γ i z₁).val * phi p _ (γ i z₂).val
        rw [map_mul]
        change phi p _ ((γ i z₁).val * (γ i z₂).val) = _
        rw [map_mul]
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        change phi p _ (γ i (z₁ + z₂)).val = phi p _ (γ i z₁).val + phi p _ (γ i z₂).val
        rw [map_add]
        change phi p _ ((γ i z₁).val + (γ i z₂).val) = _
        rw [map_add]
      commutes' := fun c => by
        apply Subtype.ext
        change phi p ((e : ℤ) * a * n i) (γ i (algebraMap k (K i) c)).val = algebraMap k Ω c
        rw [constants i c, hphi_add, add_neg_cancel]
        rfl }
  obtain ⟨ε, hε₀⟩ := (simultaneous x K ind gen mem alg).2 f
  have hε : ∀ i (z : K i), ε z.val = phi p ((e : ℤ) * a * n i) (γ i z).val := hε₀
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro i z
    rw [hε i z, ← mul_assoc, hphi_add, neg_add_cancel]
    rfl
  · intro i z m hpow
    have hγz : γ i z = z := by
      have h1 : (γ i z) ^ (p ^ m) = z ^ (p ^ m) := by
        rw [← map_pow, hpow]
      have hval : ((γ i z).val) ^ (p ^ m) = (z.val) ^ (p ^ m) := by
        simpa using congrArg Subtype.val h1
      have hinj : ∀ m : ℕ, Function.Injective (fun y : Ω => y ^ (p ^ m)) := by
        intro m
        induction m with
        | zero => intro y₁ y₂ h; simpa using h
        | succ m ihm =>
          intro y₁ y₂ h
          dsimp only at h
          rw [pow_succ, pow_mul, pow_mul] at h
          have h2 : y₁ ^ p ^ m = y₂ ^ p ^ m := (frobeniusEquiv Ω p).injective h
          exact ihm h2
      exact Subtype.ext (hinj m hval)
    rw [hε i z, hγz]
  · intro η
    constructor
    · intro hη z hz
      let Fix : IntermediateField k Ω :=
        { carrier := {y : Ω | (ε⁻¹ * η) y = y}, add_mem' := fun {y₁ y₂} h₁ h₂ => by
            change (ε⁻¹ * η) (y₁ + y₂) = y₁ + y₂
            rw [map_add, h₁, h₂]
          zero_mem' := map_zero _
          mul_mem' := fun {y₁ y₂} h₁ h₂ => by
            change (ε⁻¹ * η) (y₁ * y₂) = y₁ * y₂
            rw [map_mul, h₁, h₂]
          one_mem' := map_one _
          inv_mem' := fun {y} hy => by
            change (ε⁻¹ * η) y⁻¹ = y⁻¹
            rw [map_inv₀, hy]
          algebraMap_mem' := fun c => (ε⁻¹ * η).commutes c }
      have hle : (⨆ i, K i : IntermediateField k Ω) ≤ Fix := by
        refine iSup_le fun i y hy => ?_
        change ε.symm (η y) = y
        rw [hη i ⟨y, hy⟩, ← hε i ⟨y, hy⟩, AlgEquiv.symm_apply_apply]
      exact hle hz
    · intro hfix i z
      have hz_sup : z.val ∈ (⨆ j, K j : IntermediateField k Ω) :=
        le_iSup K i z.2
      have h1 : ε.symm (η z.val) = z.val := hfix z.val hz_sup
      have h2 := congrArg ε h1
      rw [AlgEquiv.apply_symm_apply] at h2
      rw [h2, hε i z]

end Liuxiv.WeilTupleLift
end
