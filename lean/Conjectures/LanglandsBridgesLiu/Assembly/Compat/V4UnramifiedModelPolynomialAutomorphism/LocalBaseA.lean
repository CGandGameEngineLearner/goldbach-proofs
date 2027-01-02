-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.LocalBaseA.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 1fac27cb05fe108e89a47ff9cec6f800008b46989b9e150175d60dc432d74098.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.NewtonAndSmooth

namespace V4UMPA
noncomputable section
open IsLocalRing Filter Topology

/-- The finite subfield `{c ∈ K | c ^ (p ^ m) = c}` of a field `K` of characteristic `p`. -/
def finSubfieldA (K : Type) [Field K] (p m : ℕ) [Fact p.Prime] [CharP K p] : Subfield K :=
  { carrier := {c : K | c ^ (p ^ m) = c}, add_mem' := by
      intro a b ha hb
      change (a + b) ^ (p ^ m) = a + b
      rw [add_pow_char_pow, ha, hb]
    zero_mem' := zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    one_mem' := one_pow _
    neg_mem' := by
      intro a ha
      change (-a) ^ (p ^ m) = -a
      by_cases hp : p = 2
      · subst hp
        have : (-a) = a := by
          have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          linear_combination -h2 * a
        rw [this, ha]
      · have hodd : Odd (p ^ m) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
        rw [hodd.neg_pow, ha]
    mul_mem' := by
      intro a b ha hb
      change (a * b) ^ (p ^ m) = a * b
      rw [mul_pow, ha, hb]
    inv_mem' := by
      intro a ha
      change a⁻¹ ^ (p ^ m) = a⁻¹
      rw [inv_pow, ha] }

lemma card_finSubfieldA (K : Type) [Field K] [IsAlgClosed K] (p m : ℕ) [Fact p.Prime] [CharP K p]
    (hm : 0 < m) : Nat.card (finSubfieldA K p m) = p ^ m := by
  classical
  let q := p ^ m
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun f : Polynomial K => f.coeff 1) h0
    simp [P, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ q by omega] at this
  have hP_sep : P.Separable := by
    have hd : P.derivative = -1 := by
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hq0 : (q : K) = 0 := (CharP.cast_eq_zero_iff K p q).mpr (dvd_pow_self p hm.ne')
      simp [hq0]
    exact ⟨0, -1, by rw [hd]; ring⟩
  have hroots_eq : (P.roots.toFinset : Set K) = (finSubfieldA K p m : Set K) := by
    ext x
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    rfl
  have hdeg : P.natDegree = q := by
    have h1 : (Polynomial.X ^ q : Polynomial K).natDegree = q := Polynomial.natDegree_X_pow q
    have h2 : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X, h1]; exact hq
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2).trans h1
  have hcard_roots : P.roots.card = q := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hdeg]
  have hcard_fs : P.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep), hcard_roots]
  have hce : Nat.card (finSubfieldA K p m) = Nat.card P.roots.toFinset :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1, by
          have hx : x.1 ∈ (finSubfieldA K p m : Set K) := x.2
          rw [← hroots_eq] at hx; exact Finset.mem_coe.mp hx⟩
        invFun := fun x => ⟨x.1, by
          have hx : x.1 ∈ (P.roots.toFinset : Set K) := Finset.mem_coe.mpr x.2
          rw [hroots_eq] at hx; exact hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hce, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_fs]

lemma finSubfieldA_mono (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {a b : ℕ} (hab : a ∣ b) : finSubfieldA K p a ≤ finSubfieldA K p b := by
  obtain ⟨d, rfl⟩ := hab
  intro x hx
  change x ^ (p ^ (a * d)) = x
  rw [pow_mul]
  exact IAN.pow_fixed hx d

/-- Given a finite set `F ⊆ k` of elements algebraic over a finite field `κ` and `d₀ > 0`,
there exists `d > 0` with `d₀ ∣ d` such that `∀ z ∈ F, z ^ (Nat.card κ ^ d) = z`. -/
lemma exists_mult_d_pow_eqA {κ k : Type} [Field κ] [Field k] [Algebra κ k]
    (hκ_fin : Finite κ) (d₀ : ℕ) (hd₀ : 0 < d₀)
    (F : Finset k) (hF_alg : ∀ z ∈ F, IsAlgebraic κ z) :
    ∃ d : ℕ, 0 < d ∧ d₀ ∣ d ∧ ∀ z ∈ F, z ^ (Nat.card κ ^ d) = z := by
  classical
  haveI : Finite κ := hκ_fin
  letI : Fintype κ := Fintype.ofFinite κ
  have hsingle : ∀ z ∈ F, ∃ m : ℕ, 0 < m ∧ z ^ (Nat.card κ ^ m) = z := by
    intro z hz
    let Lz := IntermediateField.adjoin κ ({z} : Set k)
    haveI : FiniteDimensional κ Lz :=
      IntermediateField.adjoin.finiteDimensional (hF_alg z hz).isIntegral
    haveI : Finite Lz := Module.finite_of_finite κ
    letI : Fintype Lz := Fintype.ofFinite Lz
    let m := Module.finrank κ Lz
    have hm_pos : 0 < m := Module.finrank_pos
    have hcard_Lz : Fintype.card Lz = Nat.card κ ^ m := by
      have := Module.card_eq_pow_finrank (K := κ) (V := Lz)
      simpa [m, Nat.card_eq_fintype_card] using this
    let zL : Lz := ⟨z, IntermediateField.mem_adjoin_simple_self κ z⟩
    have hz_pow : zL ^ Fintype.card Lz = zL := FiniteField.pow_card zL
    rw [hcard_Lz] at hz_pow
    exact ⟨m, hm_pos, congrArg Subtype.val hz_pow⟩
  choose mf hmf using fun z (hz : z ∈ F) => hsingle z hz
  let d := d₀ * ∏ z ∈ F.attach, mf z.1 z.2
  have hd_pos : 0 < d :=
    Nat.mul_pos hd₀ (Finset.prod_pos fun z _ => (hmf z.1 z.2).1)
  refine ⟨d, hd_pos, dvd_mul_right d₀ _, fun z hz => ?_⟩
  have hdvd : mf z hz ∣ d :=
    dvd_trans (Finset.dvd_prod_of_mem (fun w : {x // x ∈ F} => mf w.1 w.2)
      (Finset.mem_attach F ⟨z, hz⟩)) (dvd_mul_left _ d₀)
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, pow_mul]
  exact IAN.pow_fixed (hmf z hz).2 t

/-- Closure of a subfield inside a valued field is a subfield. -/
private lemma closure_range_eq_subfield {F E : Type} [Field F] [Field E]
    [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E] [ContinuousInv₀ E]
    (f : F →+* E) :
    Subfield.closure (closure (Set.range f)) = closure (Set.range f) := by
  let S : Subfield E :=
    { carrier := closure (Set.range f), add_mem' := fun {a b} ha hb => by
        have hsub : Set.range f ×ˢ Set.range f ⊆ (fun p : E × E => p.1 + p.2) ⁻¹'
            closure (Set.range f) := by
          rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
          exact subset_closure ⟨x + y, f.map_add x y⟩
        have hcl := closure_minimal hsub (isClosed_closure.preimage continuous_add)
        have hab : (a, b) ∈ closure (Set.range f) ×ˢ closure (Set.range f) := ⟨ha, hb⟩
        rw [← closure_prod_eq] at hab
        exact hcl hab
      zero_mem' := subset_closure ⟨0, f.map_zero⟩
      one_mem' := subset_closure ⟨1, f.map_one⟩
      neg_mem' := fun {a} ha => by
        have hsub : Set.range f ⊆ Neg.neg ⁻¹' closure (Set.range f) := by
          rintro _ ⟨x, rfl⟩; exact subset_closure ⟨-x, f.map_neg x⟩
        exact closure_minimal hsub (isClosed_closure.preimage continuous_neg) ha
      mul_mem' := fun {a b} ha hb => by
        have hsub : Set.range f ×ˢ Set.range f ⊆ (fun p : E × E => p.1 * p.2) ⁻¹'
            closure (Set.range f) := by
          rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
          exact subset_closure ⟨x * y, f.map_mul x y⟩
        have hcl := closure_minimal hsub (isClosed_closure.preimage continuous_mul)
        have hab : (a, b) ∈ closure (Set.range f) ×ˢ closure (Set.range f) := ⟨ha, hb⟩
        rw [← closure_prod_eq] at hab
        exact hcl hab
      inv_mem' := fun {a} ha => by
        by_cases h0 : a = 0
        · rw [h0, inv_zero]; exact subset_closure ⟨0, f.map_zero⟩
        · have hsub : Set.range f ⊆ Inv.inv ⁻¹' Set.range f := by
            rintro _ ⟨x, rfl⟩
            change (f x)⁻¹ ∈ Set.range f
            by_cases hx : x = 0
            · rw [hx, f.map_zero, inv_zero]; exact ⟨0, f.map_zero⟩
            · exact ⟨x⁻¹, map_inv₀ f x⟩
          have hmem : a ∈ closure (Inv.inv ⁻¹' Set.range f) :=
            closure_mono hsub ha
          have hcont : ContinuousAt Inv.inv a := continuousAt_inv₀ h0
          rw [mem_closure_iff_nhds] at hmem ⊢
          intro t ht
          have hinv_nhds : Inv.inv ⁻¹' t ∈ 𝓝 a := hcont.preimage_mem_nhds ht
          obtain ⟨y, hy1, hy2⟩ := hmem (Inv.inv ⁻¹' t) hinv_nhds
          exact ⟨y⁻¹, hy1, hy2⟩ }
  exact congrArg SetLike.coe
    (show Subfield.closure (S : Set E) = S from
      le_antisymm (Subfield.closure_le.mpr fun _ h => h) Subfield.subset_closure)

/-- Any complete DVR `R` with irreducible uniformizer `ϖ` and a coefficient field `K →+* R`
surjecting onto `R / 𝔪` is isomorphic to `PowerSeries K` via `C z ↦ ιK z`, `X ↦ ϖ`. -/
private lemma hps_eval (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {ϖ : R} (hϖ : Irreducible ϖ)
    {K : Type} [Field K] (ιK : K →+* R) (hsurj : ∀ x : R, ∃ c : K, x - ιK c ∈ maximalIdeal R) :
    ∃ e : PowerSeries K ≃+* R,
      (∀ z : K, e (PowerSeries.C z) = ιK z) ∧
      e PowerSeries.X = ϖ ∧
      (∀ (z : PowerSeries K) (N : ℕ), ϖ ^ N ∣ e z - ∑ i ∈ Finset.range N, ιK (z.coeff i) * ϖ ^ i) := by
  have hmaxR : maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hpart_cauchy : ∀ z : PowerSeries K,
      IsPrecomplete (maximalIdeal R) R →
      ∃ y : R, ∀ N : ℕ, ϖ ^ N ∣ y - ∑ i ∈ Finset.range N, ιK (z.coeff i) * ϖ ^ i := by
    intro z hpc
    let s : ℕ → R := fun N => ∑ i ∈ Finset.range N, ιK (z.coeff i) * ϖ ^ i
    have hs_c : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD (maximalIdeal R) ^ m • (⊤ : Submodule R R)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmaxR, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      have hdiff : s n - s m = ∑ i ∈ Finset.Ico m n, ιK (z.coeff i) * ϖ ^ i := by
        dsimp only [s]; exact (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico _ hmn)).symm
      refine ⟨-(∑ i ∈ Finset.Ico m n, ιK (z.coeff i) * ϖ ^ (i - m)), ?_⟩
      rw [show s m - s n = -(s n - s m) by ring, hdiff, mul_neg, neg_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
      rw [mul_left_comm, ← pow_add, show m + (i - m) = i by omega]
    obtain ⟨y, hy⟩ := hpc.prec hs_c
    refine ⟨y, fun N => ?_⟩
    have := SModEq.sub_mem.mp (hy N)
    rw [smul_eq_mul, Ideal.mul_top, hmaxR, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    exact (dvd_neg.mp (by rwa [neg_sub]))
  choose φ hφ using fun z : PowerSeries K => hpart_cauchy z inferInstance
  have huniq : ∀ (y₁ y₂ : R), (∀ N : ℕ, ϖ ^ N ∣ y₁ - y₂) → y₁ = y₂ := fun y₁ y₂ h => by
    apply sub_eq_zero.mp
    refine (IsHausdorff.haus (I := maximalIdeal R) (M := R) inferInstance) (y₁ - y₂) fun N => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmaxR, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact h N
  have hφ_C : ∀ c : K, φ (PowerSeries.C c) = ιK c := fun c =>
    huniq _ _ fun N => by
      cases N with
      | zero => simp
      | succ N =>
        have hsum : ∑ i ∈ Finset.range (N + 1), ιK ((PowerSeries.C c).coeff i) * ϖ ^ i = ιK c := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ h0; simp [PowerSeries.coeff_C, h0]
          · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos N))).elim
        rw [← hsum]; exact hφ (PowerSeries.C c) (N + 1)
  have hφ_X : φ PowerSeries.X = ϖ :=
    huniq _ _ fun N => by
      by_cases hN : N ≤ 1
      · interval_cases N
        · simp
        · have hsum : ∑ i ∈ Finset.range 1, ιK ((PowerSeries.X : PowerSeries K).coeff i) * ϖ ^ i = 0 := by
            simp [PowerSeries.coeff_X]
          have h1 := hφ PowerSeries.X 1
          rw [hsum, sub_zero] at h1
          exact dvd_sub h1 (by rw [pow_one])
      · have hsum : ∑ i ∈ Finset.range N, ιK ((PowerSeries.X : PowerSeries K).coeff i) * ϖ ^ i = ϖ := by
          rw [Finset.sum_eq_single 1]
          · simp [PowerSeries.coeff_X]
          · intro i _ h1; simp [PowerSeries.coeff_X, h1]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        have h1 := hφ PowerSeries.X N
        rwa [hsum] at h1
  let φ_hom : PowerSeries K →+* R :=
    { toFun := φ
      map_one' := by simpa using hφ_C 1
      map_zero' := by simpa using hφ_C 0
      map_add' := fun a b => huniq _ _ fun N => by
        have ha := hφ a N; have hb := hφ b N; have hab := hφ (a + b) N
        have hsum : ∑ i ∈ Finset.range N, ιK ((a + b).coeff i) * ϖ ^ i =
            (∑ i ∈ Finset.range N, ιK (a.coeff i) * ϖ ^ i) +
            (∑ i ∈ Finset.range N, ιK (b.coeff i) * ϖ ^ i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
        have h1 := dvd_sub hab (dvd_add ha hb)
        convert h1 using 1; rw [hsum]; ring
      map_mul' := fun a b => huniq _ _ fun N => by
        have ha := hφ a N; have hb := hφ b N; have hab := hφ (a * b) N
        set sa := ∑ i ∈ Finset.range N, ιK (a.coeff i) * ϖ ^ i
        set sb := ∑ j ∈ Finset.range N, ιK (b.coeff j) * ϖ ^ j
        set sab := ∑ k ∈ Finset.range N, ιK ((a * b).coeff k) * ϖ ^ k
        have hprod_cong : ϖ ^ N ∣ sa * sb - sab := by
          have hmul_eq : sa * sb = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              ιK (a.coeff p.1 * b.coeff p.2) * ϖ ^ (p.1 + p.2) := by
            dsimp only [sa, sb]
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [map_mul, pow_add]; ring
          have hlo : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
              ιK (a.coeff p.1 * b.coeff p.2) * ϖ ^ (p.1 + p.2) = sab := by
            dsimp only [sab]
            have hsplit := Finset.sum_fiberwise_of_maps_to (s := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N))
              (t := Finset.range N) (g := fun p => p.1 + p.2)
              (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
              (fun p => ιK (a.coeff p.1 * b.coeff p.2) * ϖ ^ (p.1 + p.2))
            rw [← hsplit]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
            have hfib : ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N)).filter
                (fun p => p.1 + p.2 = k) = Finset.HasAntidiagonal.antidiagonal k := by
              ext ⟨i, j⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
                Finset.HasAntidiagonal.mem_antidiagonal]
              have hkN : k < N := Finset.mem_range.mp hk
              exact ⟨fun h => h.2, fun h => ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩⟩
            rw [hfib]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpeq : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [hpeq]
          rw [hmul_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1 + p.2 < N),
            hlo, add_sub_cancel_left]
          refine Finset.dvd_sum fun p hp => ?_
          have hge : N ≤ p.1 + p.2 := not_lt.mp (Finset.mem_filter.mp hp).2
          exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hge) _
        have h1 : ϖ ^ N ∣ φ a * φ b - sa * sb := by
          have : φ a * φ b - sa * sb = (φ a - sa) * φ b + sa * (φ b - sb) := by ring
          rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
        have h2 := dvd_sub (dvd_sub hab hprod_cong) h1
        convert h2 using 1; ring }
  have hbij : Function.Bijective φ_hom := by
    constructor
    · intro a b hab
      classical
      ext n
      by_contra hne
      have hsub0 : φ_hom (a - b) = 0 := by rw [map_sub, hab, sub_self]
      let P := fun k => (a - b).coeff k ≠ 0
      have hex : ∃ k, P k := ⟨n, sub_ne_zero.mpr hne⟩
      let k₀ := Nat.find hex
      have hk₀_ne : (a - b).coeff k₀ ≠ 0 := Nat.find_spec hex
      have hk₀_min : ∀ i < k₀, (a - b).coeff i = 0 := fun i hi => by
        by_contra h; exact Nat.find_min hex (show i < Nat.find hex from hi) h
      have hdiv := hφ (a - b) (k₀ + 1)
      rw [show φ (a - b) = 0 from hsub0, zero_sub, dvd_neg] at hdiv
      have hsum : ∑ i ∈ Finset.range (k₀ + 1), ιK ((a - b).coeff i) * ϖ ^ i =
          ιK ((a - b).coeff k₀) * ϖ ^ k₀ := by
        rw [Finset.sum_eq_single k₀]
        · intro i hi hne'
          have hlt : i < k₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne'
          simp [hk₀_min i hlt]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k₀))).elim
      rw [hsum] at hdiv
      obtain ⟨r, hr⟩ := hdiv
      have hu : IsUnit (ιK ((a - b).coeff k₀)) :=
        (isUnit_iff_ne_zero.mpr hk₀_ne).map ιK
      have h1 : ιK ((a - b).coeff k₀) = ϖ * r :=
        mul_right_cancel₀ (pow_ne_zero k₀ hϖ.ne_zero) (by
          rw [hr, pow_succ]; ring)
      exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨r, h1⟩ hu)
    · intro y
      have hstep1 : ∀ x : R, ∃ (c : K) (r : R), x = ιK c + ϖ * r := fun x => by
        obtain ⟨c, hc⟩ := hsurj x
        rw [hmaxR, Ideal.mem_span_singleton] at hc
        obtain ⟨r, hr⟩ := hc
        exact ⟨c, r, eq_add_of_sub_eq' hr⟩
      choose dc dr hd using hstep1
      let r : ℕ → R := fun i => Nat.rec y (fun _ prev => dr prev) i
      let c : ℕ → K := fun i => dc (r i)
      refine ⟨PowerSeries.mk c, huniq _ _ fun N => ?_⟩
      have htelescope : ∀ M : ℕ, y - ∑ i ∈ Finset.range M, ιK (c i) * ϖ ^ i = ϖ ^ M * r M := by
        intro M; induction M with
        | zero => simp [r]
        | succ M ih =>
          rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, hd (r M), mul_add, pow_succ]
          ring
      have hdiv := hφ (PowerSeries.mk c) N
      have hsum_eq : ∑ i ∈ Finset.range N, ιK ((PowerSeries.mk c).coeff i) * ϖ ^ i =
          ∑ i ∈ Finset.range N, ιK (c i) * ϖ ^ i :=
        Finset.sum_congr rfl fun i _ => by simp
      rw [hsum_eq] at hdiv
      have hdiv2 : ϖ ^ N ∣ y - ∑ i ∈ Finset.range N, ιK (c i) * ϖ ^ i := ⟨r N, htelescope N⟩
      convert dvd_sub hdiv hdiv2 using 1; change φ (PowerSeries.mk c) - y = _; ring
  exact ⟨RingEquiv.ofBijective φ_hom hbij, hφ_C, hφ_X, hφ⟩

/-- For any nonzero `b` in `AlgebraicClosure F`, some positive power of `Valued.v (inc b)` is an
integer power of `Valued.v πE` (when `D` has discrete value group generated by `Valued.v πE`). -/
private lemma val_pow_of_minpoly
    {F : Type} [Field F] (V : ValuationSubring (AlgebraicClosure F))
    {D : Subfield V.valuation.Completion} {πE : V.valuation.Completion}
    (hfF_mem : ∀ a : F, IAN.inc V (algebraMap F (AlgebraicClosure F) a) ∈ D)
    (hval_D : ∀ x : D, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v πE ^ k)
    {b : AlgebraicClosure F} (hb0 : b ≠ 0) :
    ∃ (r : ℕ) (k : ℤ), 0 < r ∧ Valued.v (IAN.inc V b) ^ r = Valued.v πE ^ k := by
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let inc : B →+* E := IAN.inc V
  let fF : F →+* E := inc.comp (algebraMap F B)
  let P := minpoly F b
  have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral b)
  let d := P.natDegree
  let term : ℕ → E := fun i => fF (P.coeff i) * inc b ^ i
  let γ := Valued.v (inc b)
  have hγ_ne : γ ≠ 0 :=
    (Valuation.ne_zero_iff Valued.v).mpr ((map_ne_zero_iff inc inc.injective).mpr hb0)
  have hsum0 : ∑ i ∈ Finset.range (d + 1), term i = 0 := by
    have h := congrArg inc (minpoly.aeval F b)
    rw [map_zero, Polynomial.aeval_eq_sum_range, map_sum] at h
    exact (Finset.sum_congr rfl fun i _ => by
      change fF (P.coeff i) * inc b ^ i = inc (P.coeff i • b ^ i)
      rw [Algebra.smul_def, map_mul, map_pow]; rfl).trans h
  have hne_d : term d ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff fF fF.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
      (pow_ne_zero d ((map_ne_zero_iff inc inc.injective).mpr hb0))
  obtain ⟨i₁, hi₁, hmax₁⟩ := Finset.exists_max_image (Finset.range (d + 1))
    (fun i => Valued.v (term i)) ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩
  have hi₁_pos : 0 < Valued.v (term i₁) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hne_d))
      (hmax₁ d (Finset.mem_range.mpr (Nat.lt_succ_self d)))
  have hsecond : ∃ i₂ ∈ (Finset.range (d + 1)).erase i₁,
      Valued.v (term i₂) = Valued.v (term i₁) := by
    by_contra hnone; push Not at hnone
    have hlt_all : ∀ j ∈ (Finset.range (d + 1)).erase i₁,
        Valued.v (term j) < Valued.v (term i₁) :=
      fun j hj => lt_of_le_of_ne (hmax₁ j (Finset.mem_of_mem_erase hj)) (hnone j hj)
    have hsum_lt : Valued.v (∑ j ∈ (Finset.range (d + 1)).erase i₁, term j) <
        Valued.v (term i₁) := by
      have haux : ∀ s : Finset ℕ, (∀ j ∈ s, Valued.v (term j) < Valued.v (term i₁)) →
          Valued.v (∑ j ∈ s, term j) < Valued.v (term i₁) := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simpa using hi₁_pos
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (Valuation.map_add Valued.v _ _)
            (max_lt (hs a (Finset.mem_insert_self a s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
      exact haux _ hlt_all
    have hsplit := Finset.add_sum_erase (Finset.range (d + 1)) term hi₁
    rw [hsum0] at hsplit
    have hneg : term i₁ = -(∑ j ∈ (Finset.range (d + 1)).erase i₁, term j) :=
      eq_neg_of_add_eq_zero_left hsplit
    have := congrArg Valued.v hneg
    rw [Valuation.map_neg] at this
    exact (ne_of_gt hsum_lt) this
  obtain ⟨i₂, hi₂, hveq⟩ := hsecond
  have hne12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
  have hpair : ∀ {a c : ℕ}, a < c → Valued.v (term a) = Valued.v (term c) →
      Valued.v (term a) = Valued.v (term i₁) →
      ∃ (r : ℕ) (k : ℤ), 0 < r ∧ γ ^ r = Valued.v πE ^ k := by
    intro a c hac hv_ac hv_max
    have ha_pos : 0 < Valued.v (term a) := hv_max ▸ hi₁_pos
    have hc_ne : fF (P.coeff c) ≠ 0 := fun h0 => ha_pos.ne' (by rw [hv_ac]; simp [term, h0])
    have ha_ne : fF (P.coeff a) ≠ 0 := fun h0 => ha_pos.ne' (by simp [term, h0])
    have hfac_eq : Valued.v (fF (P.coeff c)) * γ ^ c =
        Valued.v (fF (P.coeff a)) * γ ^ a := by
      simpa [term, map_mul, map_pow, γ] using hv_ac.symm
    have hγ_pow : γ ^ (c - a) = Valued.v (fF (P.coeff a / P.coeff c)) := by
      have hce : c = (c - a) + a := by omega
      have hga_ne : γ ^ a ≠ 0 := pow_ne_zero a hγ_ne
      have hfc_ne : Valued.v (fF (P.coeff c)) ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hc_ne
      rw [map_div₀, map_div₀]
      apply (eq_div_iff hfc_ne).mpr
      apply mul_right_cancel₀ hga_ne
      calc γ ^ (c - a) * Valued.v (fF (P.coeff c)) * γ ^ a
          = γ ^ (c - a) * (γ ^ a * Valued.v (fF (P.coeff c))) := by
              rw [mul_assoc, mul_comm (Valued.v (fF (P.coeff c)))]
        _ = (γ ^ (c - a) * γ ^ a) * Valued.v (fF (P.coeff c)) := (mul_assoc _ _ _).symm
        _ = Valued.v (fF (P.coeff c)) * (γ ^ (c - a) * γ ^ a) := mul_comm _ _
        _ = Valued.v (fF (P.coeff c)) * γ ^ c := by rw [← pow_add, ← hce]
        _ = Valued.v (fF (P.coeff a)) * γ ^ a := hfac_eq
    have hneD : fF (P.coeff a / P.coeff c) ≠ 0 := by
      rw [map_div₀]; exact div_ne_zero ha_ne hc_ne
    obtain ⟨k, hk⟩ := hval_D ⟨_, hfF_mem (P.coeff a / P.coeff c)⟩ hneD
    exact ⟨c - a, k, by omega, hγ_pow.trans hk⟩
  rcases lt_or_gt_of_ne hne12 with hlt | hgt
  · exact hpair hlt hveq.symm rfl
  · exact hpair hgt hveq hveq

private lemma val_add_eq_right_of_lt {E Γ₀ : Type} [CommRing E]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation E Γ₀) {a b : E} (h : w a < w b) :
    w (a + b) = w b := by
  have h1 : w (a + b) ≤ w b := (Valuation.map_add w a b).trans (max_le h.le le_rfl)
  have h2 : w b ≤ w (a + b) := by
    by_contra hlt; push Not at hlt
    have hsub := Valuation.map_sub w (a + b) a
    rw [add_sub_cancel_left] at hsub
    exact lt_irrefl _ (lt_of_le_of_lt hsub (max_lt hlt h))
  exact le_antisymm h1 h2

private lemma val_sub_lt_of_le_lt {E Γ₀ : Type} [CommRing E] [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation E Γ₀) {a b c : E} {r γ : Γ₀}
    (ha : w (a - c) ≤ r) (hb : w (b - c) ≤ r) (hr : r < γ) :
    w (a - b) < γ := by
  rw [← sub_sub_sub_cancel_right a b c]
  exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le ha hb)) hr

private lemma isClosed_val_sub_le {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued E Γ₀] (x₀ πE : E) (m : ℕ) :
    IsClosed {y : E | Valued.v (x₀ - y) ≤ Valued.v πE ^ m} := by
  have hle_eq : {y : E | Valued.v (x₀ - y) ≤ Valued.v πE ^ m} =
      (fun y : E => x₀ - y) ⁻¹' {w : E | Valued.v.restrict w ≤ Valued.v.restrict (πE ^ m)} := by
    ext y
    change Valued.v (x₀ - y) ≤ Valued.v πE ^ m ↔
      Valued.v.restrict (x₀ - y) ≤ Valued.v.restrict (πE ^ m)
    rw [← map_pow Valued.v]; exact (Valuation.restrict_le_iff Valued.v).symm
  rw [hle_eq]
  exact (Valued.isClosed_closedBall E (Valued.v.restrict (πE ^ m))).preimage
    (continuous_const.sub continuous_id)

private lemma restrict_sub_le_of_val {E Γ₀ : Type} [CommRing E] [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation E Γ₀) {a b πE : E} {m : ℕ} (h : w (b - a) ≤ w πE ^ m) :
    w.restrict (a - b) ≤ w.restrict πE ^ m := by
  rw [show b - a = -(a - b) by ring, Valuation.map_neg, ← map_pow w] at h
  rw [← map_pow w.restrict]
  exact (Valuation.restrict_le_iff w).mpr h

private lemma isAdicComplete_of_val_subring
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [CompleteSpace E]
    (S : Subfield E) (hS_isClosed : IsClosed (S : Set E))
    (O : ValuationSubring S)
    (hO_eq : ∀ x : S, x ∈ O ↔ Valued.v x.val ≤ 1)
    {π : O} (hπE_ne : π.val.val ≠ 0) (hπE_lt : Valued.v π.val.val < 1)
    (hO_unit : ∀ x : O, IsUnit x ↔ Valued.v x.val.val = 1)
    (hO_pow_fac : ∀ x : O, x ≠ 0 → ∃ (k : ℕ) (u : Oˣ), x = u.val * π ^ k)
    (hpow_iff : ∀ (k : ℕ) (x : O), x ∈ (maximalIdeal O) ^ k ↔ Valued.v x.val.val ≤ Valued.v π.val.val ^ k)
    (hcofinal : ∀ (γ : (Valued.v (R := E)).ValueGroup₀), 0 < γ →
      ∃ m : ℕ, Valued.v.restrict π.val.val ^ m < γ) :
    IsAdicComplete (maximalIdeal O) O :=
  { toIsHausdorff := ⟨fun x hx => by
      by_contra hx0
      obtain ⟨l, u, rfl⟩ := hO_pow_fac x hx0
      have hmem := (hpow_iff (l + 1) (u.val * π ^ l)).mp (by
        have h := SModEq.zero.mp (hx (l + 1))
        rwa [smul_eq_mul, Ideal.mul_top] at h)
      have hv1 : Valued.v ((u.val * π ^ l).val.val) = Valued.v π.val.val ^ l := by
        change Valued.v (u.val.val.val * π.val.val ^ l) = Valued.v π.val.val ^ l
        rw [map_mul, (hO_unit u.val).mp u.isUnit, one_mul, map_pow]
      have hgt : Valued.v π.val.val ^ (l + 1) < Valued.v π.val.val ^ l :=
        pow_lt_pow_right_of_lt_one₀
          (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)) hπE_lt (Nat.lt_succ_self l)
      exact not_lt_of_ge (hv1 ▸ hmem) hgt⟩
    toIsPrecomplete := ⟨fun f hf => by
      have hcauchy : CauchySeq (fun n => (f n).val.val) := by
        rw [cauchySeq_iff]; intro U hU
        obtain ⟨γ, -, hγU⟩ := (Valued.hasBasis_uniformity E _).mem_iff.mp hU
        obtain ⟨m, hm⟩ := hcofinal γ.1 (Units.zero_lt γ)
        refine ⟨m, fun i hi j hj => hγU ?_⟩
        have h1 : Valued.v.restrict ((f i).val.val - (f m).val.val) ≤ Valued.v.restrict π.val.val ^ m :=
          restrict_sub_le_of_val Valued.v ((hpow_iff m (f m - f i)).mp (by
            have h := SModEq.sub_mem.mp (hf hi); rwa [smul_eq_mul, Ideal.mul_top] at h))
        have h2 : Valued.v.restrict ((f j).val.val - (f m).val.val) ≤ Valued.v.restrict π.val.val ^ m :=
          restrict_sub_le_of_val Valued.v ((hpow_iff m (f m - f j)).mp (by
            have h := SModEq.sub_mem.mp (hf hj); rwa [smul_eq_mul, Ideal.mul_top] at h))
        change Valued.v.restrict ((f j).val.val - (f i).val.val) < γ.1
        exact val_sub_lt_of_le_lt Valued.v.restrict h2 h1 hm
      obtain ⟨xE, hxE⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hxS : xE ∈ S := hS_isClosed.mem_of_tendsto hxE (Eventually.of_forall fun n => (f n).val.2)
      have hxOE : Valued.v xE ≤ 1 :=
        (Valued.isClosed_valuationSubring E).mem_of_tendsto hxE (Eventually.of_forall fun n => (hO_eq (f n).val).mp (f n).2)
      refine ⟨⟨⟨xE, hxS⟩, (hO_eq ⟨xE, hxS⟩).mpr hxOE⟩, fun m => ?_⟩
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hpow_iff]
      exact (isClosed_val_sub_le (f m).val.val π.val.val m).mem_of_tendsto hxE <|
        (eventually_ge_atTop m).mono fun n hn =>
          (hpow_iff m (f m - f n)).mp (by
            have h := SModEq.sub_mem.mp (hf hn); rwa [smul_eq_mul, Ideal.mul_top] at h)⟩ }

private lemma dvr_of_val_subring
    {E Γ₀ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [CompleteSpace E]
    (S : Subfield E) (hS_isClosed : IsClosed (S : Set E))
    {πE : E} (hπE_mem : πE ∈ S) (hπE_ne : πE ≠ 0) (hπE_lt : Valued.v πE < 1)
    (hval_S : ∀ x : S, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v πE ^ k)
    (hcofinal : ∀ (γ : (Valued.v (R := E)).ValueGroup₀), 0 < γ →
      ∃ m : ℕ, Valued.v.restrict πE ^ m < γ) :
    let O := (Valued.v (R := E)).valuationSubring.comap S.subtype
    let π : O := ⟨⟨πE, hπE_mem⟩, hπE_lt.le⟩
    (∀ x : O, IsUnit x ↔ Valued.v x.val.val = 1) ∧
    (∀ x : O, x ≠ 0 → ∃ (k : ℕ) (u : Oˣ), x = u.val * π ^ k) ∧
    Irreducible π ∧ IsDiscreteValuationRing O ∧ IsAdicComplete (maximalIdeal O) O ∧
    maximalIdeal O = Ideal.span {π} ∧
    (∀ (k : ℕ) (x : O), x ∈ (maximalIdeal O) ^ k ↔ Valued.v x.val.val ≤ Valued.v πE ^ k) := by
  intro O π
  have hO_unit : ∀ x : O, IsUnit x ↔ Valued.v x.val.val = 1 := fun x => by
    constructor
    · rintro ⟨u, rfl⟩
      have hm : Valued.v u.val.val.val * Valued.v u.inv.val.val = 1 := by
        rw [← map_mul]; exact (congrArg (fun z : O => Valued.v z.val.val) u.val_inv).trans (map_one _)
      exact le_antisymm u.val.2 (by
        by_contra hlt; push Not at hlt
        have h3 : Valued.v u.val.val.val * Valued.v u.inv.val.val < 1 :=
          (mul_le_of_le_one_right zero_le u.inv.2).trans_lt hlt
        rw [hm] at h3; exact lt_irrefl _ h3)
    · intro hv1
      have hx0 : x.val.val ≠ 0 := by intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
      have hinv_mem : Valued.v x.val.val⁻¹ ≤ 1 := by rw [map_inv₀, hv1, inv_one]
      exact ⟨⟨x, ⟨x.val⁻¹, hinv_mem⟩, Subtype.ext (Subtype.ext (mul_inv_cancel₀ hx0)),
        Subtype.ext (Subtype.ext (inv_mul_cancel₀ hx0))⟩, rfl⟩
  have hO_pow_fac : ∀ x : O, x ≠ 0 → ∃ (k : ℕ) (u : Oˣ), x = u.val * π ^ k := fun x hx0 => by
    have hxv0 : x.val.val ≠ 0 := fun h => hx0 (Subtype.ext (Subtype.ext h))
    obtain ⟨k, hk⟩ := hval_S x.val hxv0
    have hk_nn : 0 ≤ k := by
      by_contra hneg; push Not at hneg
      have hlt : 1 < Valued.v πE ^ k := by
        have hpos : 0 < (-k).toNat := by omega
        rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast, one_lt_inv_iff₀]
        exact ⟨pos_iff_ne_zero.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)),
          pow_lt_one₀ zero_le hπE_lt hpos.ne'⟩
      exact not_lt_of_ge x.2 (hk ▸ hlt)
    let kn : ℕ := k.toNat
    have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have hπk_ne : πE ^ kn ≠ 0 := pow_ne_zero kn hπE_ne
    have hqv : Valued.v (x.val.val / πE ^ kn) = 1 := by
      rw [map_div₀, hk, ← hkn, zpow_natCast, map_pow, div_self]
      exact pow_ne_zero kn ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)
    let qO : O := ⟨⟨x.val.val / πE ^ kn, div_mem x.val.2 (pow_mem hπE_mem kn)⟩, le_of_eq hqv⟩
    exact ⟨kn, ((hO_unit qO).mpr hqv).unit, Subtype.ext (Subtype.ext (by
      change x.val.val = (x.val.val / πE ^ kn) * πE ^ kn
      exact (div_mul_cancel₀ _ hπk_ne).symm))⟩
  have hπ_irr : Irreducible π := by
    refine ⟨fun hu => (ne_of_lt hπE_lt) ((hO_unit π).mp hu), fun a b hab => ?_⟩
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hab; exact hπE_ne (congrArg (fun z : O => z.val.val) hab)
      obtain ⟨k, u, rfl⟩ := hO_pow_fac a ha0
      have hk_pos : 1 ≤ k := by
        by_contra hk0; push Not at hk0
        have : k = 0 := by omega
        subst this; simp at ha
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hb0 : b ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hab; exact hπE_ne (congrArg (fun z : O => z.val.val) hab)
      obtain ⟨l, w, rfl⟩ := hO_pow_fac b hb0
      have hval_eq : Valued.v πE ^ 1 = Valued.v πE ^ (k' + 1 + l) := by
        have h1 := congrArg (fun z : O => Valued.v z.val.val) hab
        change Valued.v πE = Valued.v ((u.val.val.val * πE ^ (k' + 1)) * (w.val.val.val * πE ^ l)) at h1
        rw [map_mul, map_mul, map_mul, (hO_unit u.val).mp u.isUnit, (hO_unit w.val).mp w.isUnit,
          one_mul, one_mul, map_pow, map_pow, ← pow_add] at h1
        rwa [pow_one]
      have hk'l : k' + 1 + l = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_right_of_lt_one₀
            (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)) hπE_lt hlt).ne hval_eq
        · exact (pow_lt_pow_right_of_lt_one₀
            (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)) hπE_lt hgt).ne hval_eq.symm
      have hl0 : l = 0 := by omega
      subst hl0; simp [w.isUnit]
  haveI : IsDiscreteValuationRing O :=
    IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨π, hπ_irr, fun {x} hx => by
        obtain ⟨k, u, rfl⟩ := hO_pow_fac x hx
        exact ⟨k, u, by rw [mul_comm]⟩⟩
  have hmax_O : maximalIdeal O = Ideal.span {π} := hπ_irr.maximalIdeal_eq
  have hpow_iff : ∀ (k : ℕ) (x : O), x ∈ (maximalIdeal O) ^ k ↔
      Valued.v x.val.val ≤ Valued.v πE ^ k := fun k x => by
    rw [hmax_O, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (π ^ k * y).val.val = πE ^ k * y.val.val from rfl, map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le y.2
    · intro hle
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      obtain ⟨l, u, rfl⟩ := hO_pow_fac x hx0
      have hkl : k ≤ l := by
        by_contra hlt; push Not at hlt
        have hv1 : Valued.v (u.val.val.val * πE ^ l) = Valued.v πE ^ l := by
          rw [map_mul, (hO_unit u.val).mp u.isUnit, one_mul, map_pow]
        have hgt := pow_lt_pow_right_of_lt_one₀
          (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)) hπE_lt hlt
        exact not_lt_of_ge (hv1 ▸ hle) hgt
      exact ⟨u.val * π ^ (l - k), by
        rw [mul_comm (π ^ k), mul_assoc, ← pow_add, show l - k + k = l by omega]⟩
  have hcomp : IsAdicComplete (maximalIdeal O) O :=
    isAdicComplete_of_val_subring S hS_isClosed O (fun _ => Iff.rfl) hπE_ne hπE_lt
      hO_unit hO_pow_fac hpow_iff hcofinal
  exact ⟨hO_unit, hO_pow_fac, hπ_irr, inferInstance, hcomp, hmax_O, hpow_iff⟩

private lemma exists_restrict_eq {K Γ₀ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (γ : v.ValueGroup₀) : ∃ z : K, v.restrict z = γ :=
  MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective v.toMonoidWithZeroHom γ

/-- Every positive element of the value group of `V.valuation.Completion` (for `V` on
`AlgebraicClosure F`) exceeds some positive power of a uniformizer `πE` of valuation `< 1`
coming from a closed subfield `D` with discrete value group `⟨Valued.v πE⟩`. -/
private lemma hcofinal_of_alg
    {F : Type} [Field F] (V : ValuationSubring (AlgebraicClosure F))
    {D : Subfield V.valuation.Completion} {πE : V.valuation.Completion}
    (hπE_ne : πE ≠ 0) (hπE_lt : Valued.v πE < 1)
    (hfF_mem : ∀ a : F, IAN.inc V (algebraMap F (AlgebraicClosure F) a) ∈ D)
    (hval_D : ∀ x : D, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v πE ^ k)
    (γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀) (hγ : 0 < γ) :
    ∃ m : ℕ, Valued.v.restrict πE ^ m < γ := by
  let E := V.valuation.Completion
  obtain ⟨z, hz⟩ := exists_restrict_eq (Valued.v (R := E)) γ
  have hz' : Valued.v.restrict z = γ := hz
  have hopen : IsOpen {w : E | Valued.v.restrict (w - z) < γ} :=
    (Valued.isOpen_ball E γ).preimage (continuous_sub_right z)
  obtain ⟨_, hw_ball, y, rfl⟩ :=
    (UniformSpace.Completion.denseRange_coe (α := WithVal V.valuation)).inter_open_nonempty
      {w : E | Valued.v.restrict (w - z) < γ} hopen
      ⟨z, by change Valued.v.restrict (z - z) < γ; rwa [sub_self, map_zero]⟩
  let b : AlgebraicClosure F := y.ofVal
  have hvb : Valued.v.restrict (IAN.inc V b) = γ := by
    have hlt_r : Valued.v.restrict ((↑y : E) - z) < Valued.v.restrict z := hz'.symm ▸ hw_ball
    have h := val_add_eq_right_of_lt Valued.v.restrict hlt_r
    rw [sub_add_cancel, hz'] at h
    exact h
  have hb0 : b ≠ 0 := fun h0 => hγ.ne' (by rw [← hvb, h0, map_zero, map_zero])
  obtain ⟨r, k, hr, hrk⟩ := val_pow_of_minpoly (D := D) V hfF_mem hval_D hb0
  let m : ℕ := k.natAbs + 1
  refine ⟨m, ?_⟩
  have hle_emb : Valued.v.restrict (πE ^ m) < Valued.v.restrict (IAN.inc V b) ↔
      Valued.v (πE ^ m) < Valued.v (IAN.inc V b) := Valuation.restrict_lt_iff Valued.v
  rw [← map_pow Valued.v.restrict, ← hvb, hle_emb]
  by_contra hge; push Not at hge
  have hpow_ge : Valued.v (IAN.inc V b) ^ r ≤ Valued.v (πE ^ m) ^ r := pow_le_pow_left' hge r
  rw [hrk, map_pow, ← pow_mul, ← zpow_natCast] at hpow_ge
  have hgt_exp : k < ((m * r : ℕ) : ℤ) := by
    have h1 : m ≤ m * r := Nat.le_mul_of_pos_right m hr
    omega
  have hpos_π : 0 < Valued.v πE := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hπE_ne)
  have hlt_pow : Valued.v πE ^ ((m * r : ℕ) : ℤ) < Valued.v πE ^ k := by
    have hdiff_pos : 0 < (((m * r : ℕ) : ℤ) - k).toNat := by omega
    have heq_e : ((m * r : ℕ) : ℤ) = k + ((((m * r : ℕ) : ℤ) - k).toNat : ℤ) := by omega
    rw [heq_e, zpow_add₀ hpos_π.ne', zpow_natCast]
    exact mul_lt_of_lt_one_right (zpow_pos hpos_π k) (pow_lt_one₀ hpos_π.le hπE_lt hdiff_pos.ne')
  exact not_lt_of_ge hpow_ge hlt_pow

/-- Structure of `O`, `D`, `L`, `OL` for an unramified completion of a function field!
Proves in one self-contained Clique A theorem:
- `O` is a complete DVR with uniformizer `π = inc (algebraMap F B t_v)`.
- `Nat.card κ = p ^ t` with `0 < t`.
- For every `d > 0`, `kd := finSubfieldA E p (t * d) ⊆ OL`, `OL` is a complete DVR with
  uniformizer `π`, `Nat.card (ResidueField OL) = q ^ d`, `OL` is free over `O` with a
  `k₁`-basis of `kd`, and `PowerSeries kd ≃+* OL` sending `X ↦ π`! -/
private lemma val_sum_le_of_le {E Γ₀ ι : Type} [Ring E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (s : Finset ι) (f : ι → E) (c : Γ₀) (h : ∀ i ∈ s, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma val_sum_lt_of_lt {E Γ₀ ι : Type} [Ring E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (s : Finset ι) (f : ι → E) {c : Γ₀} (hc : 0 < c)
    (h : ∀ i ∈ s, v (f i) < c) : v (∑ i ∈ s, f i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Valuation.map_add v _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma sum_mul_sum_expand {E ι : Type} [CommRing E] [Fintype ι]
    (b : ι → E) (d_ij : ι → ι → ι → E)
    (hd : ∀ i j, b i * b j = ∑ l, d_ij i j l * b l)
    (c₁ c₂ : ι → E) :
    (∑ i, c₁ i * b i) * (∑ j, c₂ j * b j) =
      ∑ l, (∑ i, ∑ j, c₁ i * c₂ j * d_ij i j l) * b l := by
  rw [Finset.sum_mul_sum]
  calc ∑ i, ∑ j, (c₁ i * b i) * (c₂ j * b j)
      = ∑ i, ∑ j, ∑ l, (c₁ i * c₂ j * d_ij i j l) * b l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            calc (c₁ i * b i) * (c₂ j * b j)
                = (c₁ i * c₂ j) * (b i * b j) := by ring
              _ = (c₁ i * c₂ j) * ∑ l, d_ij i j l * b l := by rw [hd i j]
              _ = ∑ l, (c₁ i * c₂ j * d_ij i j l) * b l := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i, ∑ l, ∑ j, (c₁ i * c₂ j * d_ij i j l) * b l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, (c₁ i * c₂ j * d_ij i j l) * b l := Finset.sum_comm
    _ = ∑ l, (∑ i, ∑ j, c₁ i * c₂ j * d_ij i j l) * b l :=
          Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.sum_mul]

private lemma basis_repr_sub {E : Type} [Field E] {k₁ kd : Subfield E} [Algebra k₁ kd]
    (hsub : ∀ (a : k₁) (b : kd), (a • b).1 = a.1 * b.1)
    {ι : Type} [Fintype ι] (B : Module.Basis ι k₁ kd) (x : kd) :
    x.1 = ∑ l : ι, (B.repr x l).1 * (B l).1 := by
  have h := congrArg Subtype.val (B.sum_repr x).symm
  refine h.trans ?_
  change (∑ l : ι, B.repr x l • B l).1 = _
  have := map_sum kd.subtype.toAddMonoidHom (fun l : ι => B.repr x l • B l) Finset.univ
  exact this.trans (Finset.sum_congr rfl fun l _ => hsub _ _)

private lemma coe_sum_sub {E : Type} [Field E] {S : Subfield E} {ι : Type}
    (s : Finset ι) (f : ι → S) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum S.subtype.toAddMonoidHom f s

private lemma dvr_res_eq_of_dvd {O : Type} [CommRing O] [IsLocalRing O]
    {π : O} (hmax : maximalIdeal O = Ideal.span {π}) {x y : O} (hdvd : π ∣ x - y) :
    residue O x = residue O y := by
  have hmem : x - y ∈ maximalIdeal O := by rw [hmax, Ideal.mem_span_singleton]; exact hdvd
  have h0 : residue O (x - y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rwa [map_sub, sub_eq_zero] at h0

private lemma ps_coeff_subfield_iff {O OL k₁ kd : Type}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL] [IsAdicComplete (maximalIdeal OL) OL]
    [Field k₁] [Field kd]
    {π : O} (hπ_irr : Irreducible π) {πL : OL} (hπL_irr : Irreducible πL)
    (j : O →+* OL) (hjπ : j π = πL)
    (k₁_to_O : k₁ →+* O) (kd_to_OL : kd →+* OL)
    (i_k : k₁ →+* kd) (hcomm : ∀ z : k₁, j (k₁_to_O z) = kd_to_OL (i_k z))
    (eO : PowerSeries k₁ ≃+* O)
    (heO_mod : ∀ (f : PowerSeries k₁) (N : ℕ),
      π ^ N ∣ eO f - ∑ i ∈ Finset.range N, k₁_to_O (f.coeff i) * π ^ i)
    (e : PowerSeries kd ≃+* OL)
    (he_mod : ∀ (f : PowerSeries kd) (N : ℕ),
      πL ^ N ∣ e f - ∑ i ∈ Finset.range N, kd_to_OL (f.coeff i) * πL ^ i)
    (x : OL) :
    (∀ i, (e.symm x).coeff i ∈ Set.range i_k) ↔ ∃ y : O, j y = x := by
  have hmax_OL : maximalIdeal OL = Ideal.span {πL} := hπL_irr.maximalIdeal_eq
  constructor
  · intro hall
    choose c hc using hall
    let z1 : PowerSeries k₁ := PowerSeries.mk c
    refine ⟨eO z1, ?_⟩
    apply sub_eq_zero.mp
    refine (IsHausdorff.haus (I := maximalIdeal OL) (M := OL) inferInstance) (j (eO z1) - x) fun N => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmax_OL, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have h1 : πL ^ N ∣ j (eO z1) - ∑ i ∈ Finset.range N, kd_to_OL ((e.symm x).coeff i) * πL ^ i := by
      obtain ⟨w, hw⟩ := heO_mod z1 N
      refine ⟨j w, ?_⟩
      have hjw := congrArg j hw
      have hsum : j (∑ i ∈ Finset.range N, k₁_to_O (z1.coeff i) * π ^ i) =
          ∑ i ∈ Finset.range N, kd_to_OL ((e.symm x).coeff i) * πL ^ i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, hjπ, hcomm, show z1.coeff i = c i from PowerSeries.coeff_mk i c, hc i]
      simpa only [map_sub, map_mul, map_pow, hjπ, hsum] using hjw
    have h2 := he_mod (e.symm x) N
    rw [e.apply_symm_apply] at h2
    have hd := dvd_sub h1 h2
    rwa [show j (eO z1) - ∑ i ∈ Finset.range N, kd_to_OL ((e.symm x).coeff i) * πL ^ i -
      (x - ∑ i ∈ Finset.range N, kd_to_OL ((e.symm x).coeff i) * πL ^ i) = j (eO z1) - x by ring] at hd
  · rintro ⟨y, rfl⟩
    let z1 := eO.symm y
    let zd : PowerSeries kd := PowerSeries.mk fun i => i_k (z1.coeff i)
    have hezd : e zd = j y := by
      apply sub_eq_zero.mp
      refine (IsHausdorff.haus (I := maximalIdeal OL) (M := OL) inferInstance) (e zd - j y) fun N => ?_
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmax_OL, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      have h1 := he_mod zd N
      have h2 : πL ^ N ∣ j y - ∑ i ∈ Finset.range N, kd_to_OL (zd.coeff i) * πL ^ i := by
        obtain ⟨w, hw⟩ := heO_mod z1 N
        rw [eO.apply_symm_apply] at hw
        refine ⟨j w, ?_⟩
        have hjw := congrArg j hw
        have hsum : j (∑ i ∈ Finset.range N, k₁_to_O (z1.coeff i) * π ^ i) =
            ∑ i ∈ Finset.range N, kd_to_OL (zd.coeff i) * πL ^ i := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow, hjπ, hcomm, show zd.coeff i = i_k (z1.coeff i) from PowerSeries.coeff_mk i _]
        simpa only [map_sub, map_mul, map_pow, hjπ, hsum] using hjw
      have hd := dvd_sub h1 h2
      rwa [show e zd - ∑ i ∈ Finset.range N, kd_to_OL (zd.coeff i) * πL ^ i -
        (j y - ∑ i ∈ Finset.range N, kd_to_OL (zd.coeff i) * πL ^ i) = e zd - j y by ring] at hd
    intro i
    rw [← hezd, e.symm_apply_apply]
    exact ⟨z1.coeff i, (PowerSeries.coeff_mk i fun n => i_k (z1.coeff n)).symm⟩

private lemma ol_basis_val_key
    {p t d : ℕ} [Fact p.Prime] {E Γ₀ : Type} [Field E] [CharP E p]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (D : Subfield E)
    {π : (Valued.v (R := E)).valuationSubring.comap D.subtype}
    (hπE_lt : Valued.v π.val.val < 1)
    (ht_pos : 0 < t) (hd : 0 < d)
    (hq_eq : Nat.card (ResidueField ((Valued.v (R := E)).valuationSubring.comap D.subtype)) = p ^ t)
    (hmax_O : maximalIdeal ((Valued.v (R := E)).valuationSubring.comap D.subtype) = Ideal.span {π})
    (k₁_to_O : finSubfieldA E p t →+* (Valued.v (R := E)).valuationSubring.comap D.subtype)
    (hk₁_to_O_val : ∀ z, (k₁_to_O z).val.val = z.1)
    (e_k₁_κ : finSubfieldA E p t ≃+* ResidueField ((Valued.v (R := E)).valuationSubring.comap D.subtype))
    (he_k₁_κ : ∀ z, e_k₁_κ z = residue _ (k₁_to_O z))
    {ι_b : Type} [Fintype ι_b]
    [Algebra (finSubfieldA E p t) (finSubfieldA E p (t * d))]
    (hsmul : ∀ (a : finSubfieldA E p t) (x : finSubfieldA E p (t * d)), (a • x).1 = a.1 * x.1)
    (b_kd : Module.Basis ι_b (finSubfieldA E p t) (finSubfieldA E p (t * d)))
    (c : ι_b → D) (i₀ : ι_b) (hc₀ : c i₀ ≠ 0)
    (hmax : ∀ i : ι_b, Valued.v (c i).val ≤ Valued.v (c i₀).val) :
    Valued.v (∑ i : ι_b, (c i).val * (b_kd i).1) = Valued.v (c i₀).val := by
  let OE := (Valued.v (R := E)).valuationSubring
  let O := OE.comap D.subtype
  let q := Nat.card (ResidueField O)
  let k₁ := finSubfieldA E p t
  let kd := finSubfieldA E p (t * d)
  let πE : E := π.val.val
  have hq_gt1 : 1 < q := by rw [show q = p ^ t from hq_eq]; exact one_lt_pow₀ (Fact.out : p.Prime).one_lt ht_pos.ne'
  have hq_eq' : q ^ d = p ^ (t * d) := by rw [show q = p ^ t from hq_eq, ← pow_mul]
  have hb_OE : ∀ i : ι_b, Valued.v (b_kd i).1 ≤ 1 := fun i => by
    by_cases h0 : (b_kd i).1 = 0
    · rw [h0, map_zero]; exact zero_le_one
    · have hpow : (b_kd i).1 ^ (q ^ d) = (b_kd i).1 := by rw [hq_eq']; exact (b_kd i).2
      have hpos_qd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
      have h1 : (b_kd i).1 ^ (q ^ d - 1) = 1 := mul_left_cancel₀ h0 (by
        rw [← pow_succ', show q ^ d - 1 + 1 = q ^ d by omega, hpow, mul_one])
      by_contra hgt; push Not at hgt
      have hpos_e : 0 < q ^ d - 1 := by
        have : 1 < q ^ d := one_lt_pow₀ hq_gt1 hd.ne'; omega
      have hgt1 : 1 < Valued.v (b_kd i).1 ^ (q ^ d - 1) := one_lt_pow₀ hgt hpos_e.ne'
      rw [← map_pow, h1, map_one] at hgt1; exact lt_irrefl _ hgt1
  let d_norm : ι_b → O := fun i =>
    ⟨⟨(c i).val / (c i₀).val, div_mem (c i).2 (c i₀).2⟩, by
      change Valued.v ((c i).val / (c i₀).val) ≤ 1
      rw [map_div₀]; exact div_le_one_of_le₀ (hmax i) zero_le⟩
  have hsum_eq : ∑ i : ι_b, (c i).val * (b_kd i).1 =
      (c i₀).val * ∑ i : ι_b, (d_norm i).val.val * (b_kd i).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (c i₀).val ≠ 0 := fun h0 => hc₀ (Subtype.ext h0)
    dsimp only [d_norm]; field_simp [hne]
  have hres_ne : Valued.v (∑ i : ι_b, (d_norm i).val.val * (b_kd i).1) = 1 := by
    have hle : Valued.v (∑ i : ι_b, (d_norm i).val.val * (b_kd i).1) ≤ 1 :=
      val_sum_le_of_le Valued.v _ _ 1 fun i _ => by rw [map_mul]; exact mul_le_one' (d_norm i).2 (hb_OE i)
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    let coeff_k1 : ι_b → k₁ := fun i => e_k₁_κ.symm (residue O (d_norm i))
    let z_kd : kd := ∑ i : ι_b, coeff_k1 i • b_kd i
    have hz_val_lt : Valued.v z_kd.1 < 1 := by
      have hdiff : ∀ i : ι_b, Valued.v ((d_norm i).val.val - (coeff_k1 i).1) < 1 := fun i => by
        have hm : d_norm i - k₁_to_O (coeff_k1 i) ∈ maximalIdeal O := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change residue O (d_norm i - k₁_to_O (coeff_k1 i)) = 0
          rw [map_sub, ← he_k₁_κ (coeff_k1 i), RingEquiv.apply_symm_apply, sub_self]
        rw [hmax_O, Ideal.mem_span_singleton] at hm
        obtain ⟨r, hr⟩ := hm
        have h1 : (d_norm i).val.val - (coeff_k1 i).1 = πE * r.val.val := by
          have := congrArg (fun z : O => z.val.val) hr; simpa [hk₁_to_O_val] using this
        rw [h1, map_mul]; exact (mul_le_of_le_one_right zero_le r.2).trans_lt hπE_lt
      have hsub_eq : z_kd.1 = (∑ i : ι_b, (d_norm i).val.val * (b_kd i).1) -
          ∑ i : ι_b, ((d_norm i).val.val - (coeff_k1 i).1) * (b_kd i).1 := by
        have hcz : z_kd.1 = ∑ i : ι_b, (coeff_k1 i • b_kd i).1 := coe_sum_sub Finset.univ _
        rw [hcz, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hsmul]; ring
      rw [hsub_eq]
      refine lt_of_le_of_lt (Valuation.map_sub Valued.v _ _) (max_lt hlt ?_)
      refine val_sum_lt_of_lt Valued.v _ _ (by simp) fun i _ => ?_
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hb_OE i)).trans_lt (hdiff i)
    have hz0 : z_kd = 0 := by
      by_contra hne
      have hzu : z_kd.1 ^ (q ^ d - 1) = 1 := by
        have hp : z_kd.1 ^ (q ^ d) = z_kd.1 := by rw [hq_eq']; exact z_kd.2
        have hne1 : z_kd.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
        have hpos_qd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
        exact mul_left_cancel₀ hne1 (by
          rw [← pow_succ', show q ^ d - 1 + 1 = q ^ d by omega, hp, mul_one])
      have hv1 : Valued.v z_kd.1 ^ (q ^ d - 1) = 1 := by rw [← map_pow, hzu, map_one]
      have hpos_e : 0 < q ^ d - 1 := by have : 1 < q ^ d := one_lt_pow₀ hq_gt1 hd.ne'; omega
      exact (ne_of_lt (pow_lt_one₀ zero_le hz_val_lt hpos_e.ne')) hv1
    have hli := (Fintype.linearIndependent_iff.mp b_kd.linearIndependent) coeff_k1 hz0 i₀
    have hc_i0 : coeff_k1 i₀ = 1 := by
      dsimp only [coeff_k1]
      have hd1 : d_norm i₀ = 1 := Subtype.ext (Subtype.ext (div_self fun h0 => hc₀ (Subtype.ext h0)))
      rw [hd1, map_one, map_one]
    exact one_ne_zero (hc_i0.symm.trans hli)
  rw [hsum_eq, map_mul, hres_ne, mul_one]

private lemma exists_max_fn {ι α : Type} [Fintype ι] [LinearOrder α] (f : ι → α) (j₀ : ι) :
    ∃ i₀ : ι, ∀ i : ι, f i ≤ f i₀ := by
  classical
  have h : ∀ (s : Finset ι), s.Nonempty → ∃ i₀ ∈ s, ∀ i ∈ s, f i ≤ f i₀ := fun s => by
    induction s using Finset.induction_on with
    | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨i₀, hi₀, hmax⟩ := ih hs
        rcases le_total (f a) (f i₀) with hle | hge
        · exact ⟨i₀, Finset.mem_insert_of_mem hi₀, fun i hi =>
            (Finset.mem_insert.mp hi).elim (fun e => e ▸ hle) (hmax i)⟩
        · exact ⟨a, Finset.mem_insert_self a s, fun i hi =>
            (Finset.mem_insert.mp hi).elim (fun e => e ▸ le_refl _) (fun his => (hmax i his).trans hge)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        exact ⟨a, Finset.mem_singleton_self a, fun i hi => by rw [Finset.mem_singleton.mp hi]⟩
  obtain ⟨i₀, -, hmax⟩ := h Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
  exact ⟨i₀, fun i => hmax i (Finset.mem_univ i)⟩

private lemma ol_subL_coord
    {p t d : ℕ} [Fact p.Prime] {E Γ₀ : Type} [Field E] [CharP E p]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (D : Subfield E)
    (ht_pos : 0 < t) (hd : 0 < d)
    (k₁_in_D : ∀ z : finSubfieldA E p t, z.1 ∈ D)
    {ι_b : Type} [Fintype ι_b]
    [Algebra (finSubfieldA E p t) (finSubfieldA E p (t * d))]
    (hsmul : ∀ (a : finSubfieldA E p t) (x : finSubfieldA E p (t * d)), (a • x).1 = a.1 * x.1)
    (b_kd : Module.Basis ι_b (finSubfieldA E p t) (finSubfieldA E p (t * d)))
    (hb_OE : ∀ i : ι_b, (b_kd i).1 ∈ (Valued.v (R := E)).valuationSubring)
    (hb_key : ∀ (c : ι_b → D) (i₀ : ι_b),
      c i₀ ≠ 0 → (∀ i, Valued.v (c i).val ≤ Valued.v (c i₀).val) →
      Valued.v (∑ i : ι_b, (c i).val * (b_kd i).1) = Valued.v (c i₀).val) :
    let OE := (Valued.v (R := E)).valuationSubring
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (p ^ (t * d)) = x})
    (∀ x : L, ∃ c : ι_b → D,
      x.val = ∑ i : ι_b, (c i).val * (b_kd i).1 ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) := by
  classical
  intro OE L
  let k₁ := finSubfieldA E p t
  let kd := finSubfieldA E p (t * d)
  have hkd_in_L : ∀ z : kd, z.1 ∈ L := fun z =>
    Subfield.subset_closure (Or.inr z.2)
  have hb_val_max : ∀ (c : ι_b → D),
      ((∑ i : ι_b, (c i).val * (b_kd i).1) ∈ OE ↔ ∀ i, (c i).val ∈ OE) := by
    intro c
    by_cases hall : ∀ i, c i = 0
    · simp [hall, zero_mem]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨i₀, hmax⟩ := exists_max_fn (fun i => Valued.v (c i).val) j₀
      have hc₀ : c i₀ ≠ 0 := fun h0 => by
        have h := hmax j₀
        rw [h0, show (0 : D).val = 0 from rfl, map_zero] at h
        have : (c j₀).val = 0 := (Valuation.zero_iff Valued.v).mp (le_antisymm h zero_le)
        exact hj₀ (Subtype.ext this)
      have hveq := hb_key c i₀ hc₀ hmax
      constructor
      · intro hmem i
        change Valued.v (c i).val ≤ 1
        exact (hmax i).trans (hveq.symm ▸ hmem)
      · intro hmem
        change Valued.v (∑ i : ι_b, (c i).val * (b_kd i).1) ≤ 1
        rw [hveq]; exact hmem i₀
  let subL_alg : Subalgebra D E :=
    { carrier := {x | ∃ c : ι_b → D, x = ∑ i : ι_b, (c i).val * (b_kd i).1}, add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨fun i => c₁ i + c₂ i, by
          rw [h₁, h₂, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (add_mul (c₁ i).val (c₂ i).val (b_kd i).1).symm⟩
      zero_mem' := ⟨fun _ => 0, by simp⟩
      one_mem' := by
        let c1 := b_kd.repr 1
        exact ⟨fun i => ⟨(c1 i).1, k₁_in_D (c1 i)⟩, basis_repr_sub hsmul b_kd 1⟩
      mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => by
        have hprod : ∀ i j : ι_b, ∃ d_ij : ι_b → k₁,
            (b_kd i).1 * (b_kd j).1 = ∑ l : ι_b, (d_ij l).1 * (b_kd l).1 := fun i j =>
          ⟨fun l => b_kd.repr (b_kd i * b_kd j) l,
            basis_repr_sub hsmul b_kd (b_kd i * b_kd j)⟩
        choose d_ij hd_ij using hprod
        refine ⟨fun l => ∑ i : ι_b, ∑ j : ι_b, c₁ i * c₂ j * ⟨(d_ij i j l).1, k₁_in_D (d_ij i j l)⟩, ?_⟩
        rw [h₁, h₂]
        refine (sum_mul_sum_expand (fun i => (b_kd i).1) (fun i j l => (d_ij i j l).1) hd_ij
          (fun i => (c₁ i).val) (fun j => (c₂ j).val)).trans ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; symm
        calc (∑ i : ι_b, ∑ j : ι_b, c₁ i * c₂ j * ⟨(d_ij i j l).1, k₁_in_D (d_ij i j l)⟩).val
            = ∑ i : ι_b, (∑ j : ι_b, c₁ i * c₂ j * ⟨(d_ij i j l).1, k₁_in_D (d_ij i j l)⟩).val :=
                coe_sum_sub Finset.univ _
          _ = ∑ i : ι_b, ∑ j : ι_b, (c₁ i).val * (c₂ j).val * (d_ij i j l).1 :=
                Finset.sum_congr rfl fun i _ => coe_sum_sub Finset.univ _
      algebraMap_mem' := fun r => by
        let c1 := b_kd.repr 1
        refine ⟨fun i => r * ⟨(c1 i).1, k₁_in_D (c1 i)⟩, ?_⟩
        have h : (1 : E) = ∑ i : ι_b, (c1 i).1 * (b_kd i).1 := basis_repr_sub hsmul b_kd 1
        change r.val = _
        calc r.val = r.val * 1 := (mul_one _).symm
          _ = r.val * ∑ i : ι_b, (c1 i).1 * (b_kd i).1 := congrArg (r.val * ·) h
          _ = ∑ i : ι_b, (r.val * (c1 i).1) * (b_kd i).1 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  haveI : FiniteDimensional D subL_alg := by
    let gen : ι_b → subL_alg := fun i => ⟨(b_kd i).1, ⟨Pi.single i 1, by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ i)).elim⟩⟩
    have hsp : Submodule.span D (Set.range gen) = ⊤ := by
      apply le_antisymm le_top
      rintro ⟨x, c, rfl⟩ _
      have heq : (⟨∑ i : ι_b, (c i).val * (b_kd i).1, ⟨c, rfl⟩⟩ : subL_alg) =
          ∑ i : ι_b, c i • gen i := Subtype.ext (by simp [gen, Algebra.smul_def]; rfl)
      rw [heq]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Module.Finite.of_fg_top (by rw [← hsp]; exact Submodule.fg_span (Set.finite_range gen))
  have hsubL_inv : ∀ x ∈ subL_alg, x⁻¹ ∈ subL_alg := fun x hx => by
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact subL_alg.zero_mem
    let m : subL_alg →ₗ[D] subL_alg := LinearMap.mulLeft D ⟨x, hx⟩
    have hinj : Function.Injective m := fun a b hab => Subtype.ext <|
      mul_left_cancel₀ h0 (congrArg Subtype.val hab)
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj 1
    have hxy : x * y.val = 1 := congrArg Subtype.val hy
    exact (inv_eq_of_mul_eq_one_right hxy) ▸ y.2
  let subL_field : Subfield E :=
    { toSubring := subL_alg.toSubring
      inv_mem' := fun hx hmem => hsubL_inv hx hmem }
  have hL_eq_subL : L = subL_field := by
    apply le_antisymm
    · refine Subfield.closure_le.mpr ?_
      rintro x (⟨r, rfl⟩ | hx)
      · exact subL_alg.algebraMap_mem r
      · let c := b_kd.repr ⟨x, hx⟩
        refine ⟨fun i => ⟨(c i).1, k₁_in_D (c i)⟩, ?_⟩
        have h := basis_repr_sub hsmul b_kd ⟨x, hx⟩
        exact h
    · rintro x ⟨c, rfl⟩
      exact sum_mem fun i _ => mul_mem
        (Subfield.subset_closure (Or.inl ⟨c i, rfl⟩)) (hkd_in_L (b_kd i))
  intro x
  obtain ⟨c, hc⟩ : x.val ∈ subL_field := hL_eq_subL ▸ x.2
  exact ⟨c, hc, hc ▸ hb_val_max c⟩

private lemma ol_isClosed_of_coord
    {E Γ₀ ι_b : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    [CompleteSpace E] [Fintype ι_b]
    (D : Subfield E) (hD_isClosed : IsClosed (D : Set E))
    (L : Subfield E) (hDL : ∀ d : D, d.val ∈ L) (b : ι_b → E) (hb_L : ∀ i, b i ∈ L)
    (hL_coord : ∀ x : L, ∃ c : ι_b → D, x.val = ∑ i : ι_b, (c i).val * b i)
    (hb_key : ∀ (c : ι_b → D) (i₀ : ι_b),
      c i₀ ≠ 0 → (∀ i, Valued.v (c i).val ≤ Valued.v (c i₀).val) →
      Valued.v (∑ i : ι_b, (c i).val * b i) = Valued.v (c i₀).val) :
    IsClosed (L : Set E) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx
  let 𝓕 : Filter E := 𝓝 x ⊓ 𝓟 (L : Set E)
  haveI : 𝓕.NeBot := Filter.neBot_iff.mpr fun hb => by
    rw [Filter.inf_eq_bot_iff] at hb
    obtain ⟨U, hU, V, hV, hdisj⟩ := hb
    obtain ⟨y, hyU, hyL⟩ := mem_closure_iff_nhds.mp hx U hU
    exact Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hyU, hV hyL⟩
  have hL_in_F : (L : Set E) ∈ 𝓕 := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  let cf : E → ι_b → D := fun y =>
    if hy : y ∈ L then Classical.choose (hL_coord ⟨y, hy⟩) else fun _ => 0
  have hcf : ∀ y ∈ L, y = ∑ i : ι_b, (cf y i).val * b i := fun y hy => by
    simp only [cf, dite_eq_left hy]; exact Classical.choose_spec (hL_coord ⟨y, hy⟩)
  have hcf_cauchy : ∀ i : ι_b, Cauchy (𝓕.map fun y => (cf y i).val) := fun i => by
    refine ⟨Filter.map_neBot, fun U hU => ?_⟩
    obtain ⟨γ, -, hγU⟩ := (Valued.hasBasis_uniformity E _).mem_iff.mp hU
    have hcx : Cauchy 𝓕 := (cauchy_nhds (a := x)).mono inf_le_left
    have hprod : {p : E × E | Valued.v.restrict (p.2 - p.1) < γ.1} ∈ 𝓕 ×ˢ 𝓕 :=
      hcx.2 ((Valued.hasBasis_uniformity E _).mem_of_mem trivial)
    have hprodL : {p : E × E | Valued.v.restrict (p.2 - p.1) < γ.1 ∧ p.1 ∈ L ∧ p.2 ∈ L} ∈ 𝓕 ×ˢ 𝓕 :=
      Filter.inter_mem hprod (Filter.prod_mem_prod hL_in_F hL_in_F)
    rw [Filter.prod_map_map_eq]
    refine Filter.mem_map.mpr (Filter.mem_of_superset hprodL ?_)
    rintro ⟨y₁, y₂⟩ ⟨hlt, hy₁, hy₂⟩
    apply hγU
    change Valued.v.restrict ((cf y₂ i).val - (cf y₁ i).val) < γ.1
    have hdiff : y₂ - y₁ = ∑ j : ι_b, ((cf y₂ j).val - (cf y₁ j).val) * b j := by
      conv_lhs => rw [hcf y₂ hy₂, hcf y₁ hy₁]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
    by_cases hall : ∀ j, cf y₂ j - cf y₁ j = 0
    · simp [sub_eq_zero.mp (hall i), Units.zero_lt]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨i₀, hmax⟩ := exists_max_fn (fun j => Valued.v (cf y₂ j - cf y₁ j).val) j₀
      have hc₀ : cf y₂ i₀ - cf y₁ i₀ ≠ 0 := fun h0 => by
        have h := hmax j₀
        rw [h0, show (0 : D).val = 0 from rfl, map_zero] at h
        exact hj₀ (Subtype.ext ((Valuation.zero_iff Valued.v).mp (le_antisymm h zero_le)))
      have hveq := hb_key (fun j => cf y₂ j - cf y₁ j) i₀ hc₀ hmax
      have hle_r : Valued.v.restrict ((cf y₂ i).val - (cf y₁ i).val) ≤
          Valued.v.restrict (y₂ - y₁) := by
        rw [Valuation.restrict_le_iff]
        exact (hmax i).trans (by rw [← hveq]; exact le_of_eq (congrArg Valued.v hdiff.symm))
      exact lt_of_le_of_lt hle_r hlt
  have hlim_ex : ∀ i : ι_b, ∃ c : E, Tendsto (fun y => (cf y i).val) 𝓕 (𝓝 c) :=
    fun i => CompleteSpace.complete (hcf_cauchy i)
  choose c_lim hc_lim using hlim_ex
  have hc_in_D : ∀ i, c_lim i ∈ D := fun i =>
    hD_isClosed.mem_of_tendsto (hc_lim i)
      (Filter.mem_of_superset hL_in_F fun y hy => (cf y i).2)
  have hsum_t : Tendsto (fun y => ∑ i : ι_b, (cf y i).val * b i) 𝓕
      (𝓝 (∑ i : ι_b, c_lim i * b i)) := by
    have haux : ∀ s : Finset ι_b,
        Tendsto (fun y => ∑ i ∈ s, (cf y i).val * b i) 𝓕 (𝓝 (∑ i ∈ s, c_lim i * b i)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using ((hc_lim a).mul_const (b a)).add ih
    exact haux Finset.univ
  have hid_t : Tendsto id 𝓕 (𝓝 x) := tendsto_id.mono_left inf_le_left
  have hev_eq : (fun y => ∑ i : ι_b, (cf y i).val * b i) =ᶠ[𝓕] id :=
    Filter.mem_of_superset hL_in_F fun y hy => (hcf y hy).symm
  have hx_eq : x = ∑ i : ι_b, c_lim i * b i :=
    tendsto_nhds_unique (hid_t.congr' hev_eq.symm) hsum_t
  rw [hx_eq]
  exact sum_mem fun i _ => mul_mem (hDL ⟨c_lim i, hc_in_D i⟩) (hb_L i)

private lemma ol_ps_finish
    {p t d : ℕ} [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    {O OL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    {π : O} (hπ_irr : Irreducible π) {πL : OL} (hπL_irr : Irreducible πL)
    (j : O →+* OL) (hπL_eq : j π = πL)
    (k₁_to_O : finSubfieldA E p t →+* O)
    (kd_to_OL : finSubfieldA E p (t * d) →+* OL)
    (hk₁_le_kd : finSubfieldA E p t ≤ finSubfieldA E p (t * d))
    (hk₁_val : ∀ z : finSubfieldA E p t, j (k₁_to_O z) = kd_to_OL ⟨z.1, hk₁_le_kd z.2⟩)
    (hdigit_O : ∀ x : O, ∃ (c : finSubfieldA E p t) (r : O), x = k₁_to_O c + π * r)
    (hkd_surj_OL : ∀ x : OL, ∃ c : finSubfieldA E p (t * d), x - kd_to_OL c ∈ maximalIdeal OL)
    {q : ℕ} (hkd_card : Nat.card (finSubfieldA E p (t * d)) = q ^ d) :
    ∃ e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL,
      Nat.card (ResidueField OL) = q ^ d ∧
      (∀ z : finSubfieldA E p (t * d), e (PowerSeries.C z) = kd_to_OL z) ∧
      e PowerSeries.X = πL ∧
      (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
        ∃ y : O, j y = x) := by
  have hmax_O : maximalIdeal O = Ideal.span {π} := hπ_irr.maximalIdeal_eq
  obtain ⟨e, he_C, he_X, he_mod⟩ := hps_eval OL hπL_irr kd_to_OL hkd_surj_OL
  have hres_card : Nat.card (ResidueField OL) = q ^ d := by
    rw [← Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv, ← hkd_card]
    let f : PowerSeries (finSubfieldA E p (t * d)) →+* finSubfieldA E p (t * d) := PowerSeries.constantCoeff
    have hker : RingHom.ker f = maximalIdeal (PowerSeries (finSubfieldA E p (t * d))) := by
      ext z
      rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]
    have heq_f : ResidueField (PowerSeries (finSubfieldA E p (t * d))) ≃+* finSubfieldA E p (t * d) :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective fun c => ⟨PowerSeries.C c, by simp [f]⟩)
    exact Nat.card_congr heq_f.toEquiv
  have hcoeff_k1_iff : ∀ x : OL,
      (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔ ∃ y : O, j y = x := by
    obtain ⟨eO, _, _, heO_mod⟩ := hps_eval O hπ_irr k₁_to_O (fun y => by
      obtain ⟨c, r, hc⟩ := hdigit_O y
      exact ⟨c, by rw [hmax_O, Ideal.mem_span_singleton]; exact ⟨r, by linear_combination hc⟩⟩)
    let i_k : finSubfieldA E p t →+* finSubfieldA E p (t * d) :=
      { toFun := fun z => ⟨z.1, hk₁_le_kd z.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    intro x
    have hiff := ps_coeff_subfield_iff hπ_irr hπL_irr j hπL_eq k₁_to_O kd_to_OL i_k
      hk₁_val eO heO_mod e he_mod x
    refine Iff.trans ?_ hiff
    constructor
    · intro hall i; exact ⟨⟨((e.symm x).coeff i).1, hall i⟩, Subtype.ext rfl⟩
    · intro hall i; obtain ⟨z, hz⟩ := hall i
      have : ((e.symm x).coeff i).1 = z.1 := congrArg Subtype.val hz.symm
      rw [this]; exact z.2
  exact ⟨e, hres_card, he_C, he_X, hcoeff_k1_iff⟩

private lemma ol_kd_surj
    {p t d : ℕ} [Fact p.Prime] {E Γ₀ : Type} [Field E] [CharP E p]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (D L : Subfield E)
    {π : (Valued.v (R := E)).valuationSubring.comap D.subtype}
    {πL : (Valued.v (R := E)).valuationSubring.comap L.subtype}
    [IsDiscreteValuationRing ((Valued.v (R := E)).valuationSubring.comap D.subtype)]
    [IsDiscreteValuationRing ((Valued.v (R := E)).valuationSubring.comap L.subtype)]
    (hmax_O : maximalIdeal ((Valued.v (R := E)).valuationSubring.comap D.subtype) = Ideal.span {π})
    (hmax_OL : maximalIdeal ((Valued.v (R := E)).valuationSubring.comap L.subtype) = Ideal.span {πL})
    (j : ((Valued.v (R := E)).valuationSubring.comap D.subtype) →+*
      ((Valued.v (R := E)).valuationSubring.comap L.subtype))
    (hπL_eq : πL = j π)
    (hj_val : ∀ y, (j y).val.val = y.val.val)
    (hk₁_le_kd : finSubfieldA E p t ≤ finSubfieldA E p (t * d))
    (k₁_to_O : finSubfieldA E p t →+* (Valued.v (R := E)).valuationSubring.comap D.subtype)
    (hk₁_to_O_val : ∀ z, (k₁_to_O z).val.val = z.1)
    (e_k₁_κ : finSubfieldA E p t ≃+* ResidueField ((Valued.v (R := E)).valuationSubring.comap D.subtype))
    (he_k₁_κ : ∀ z, e_k₁_κ z = residue _ (k₁_to_O z))
    (kd_to_OL : finSubfieldA E p (t * d) →+* (Valued.v (R := E)).valuationSubring.comap L.subtype)
    (hkd_to_OL_val : ∀ z, (kd_to_OL z).val.val = z.1)
    {ι_b : Type} [Fintype ι_b]
    (b_kd : ι_b → finSubfieldA E p (t * d))
    (b : ι_b → (Valued.v (R := E)).valuationSubring.comap L.subtype)
    (hb_val : ∀ i, (b i).val.val = (b_kd i).1)
    (hL_coord : ∀ x : L, ∃ c : ι_b → D,
      x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
      (x.val ∈ (Valued.v (R := E)).valuationSubring ↔ ∀ i : ι_b, (c i).val ∈ (Valued.v (R := E)).valuationSubring)) :
    ∀ x : (Valued.v (R := E)).valuationSubring.comap L.subtype,
      ∃ c : finSubfieldA E p (t * d), x - kd_to_OL c ∈ maximalIdeal _ := fun x => by
  let OE := (Valued.v (R := E)).valuationSubring
  let O := OE.comap D.subtype
  let OL := OE.comap L.subtype
  let k₁ := finSubfieldA E p t
  let kd := finSubfieldA E p (t * d)
  obtain ⟨c, hc, hcm⟩ := hL_coord x.val
  have hcO : ∀ i, (c i).val ∈ OE := hcm.mp x.2
  let cO : ι_b → O := fun i => ⟨c i, hcO i⟩
  let c_kd : ι_b → k₁ := fun i => e_k₁_κ.symm (residue O (cO i))
  refine ⟨∑ i : ι_b, (⟨(c_kd i).1, hk₁_le_kd (c_kd i).2⟩ : kd) * b_kd i, ?_⟩
  rw [hmax_OL, Ideal.mem_span_singleton]
  have hdiff : ∀ i : ι_b, ∃ r : O, cO i - k₁_to_O (c_kd i) = π * r := fun i => by
    have hm : cO i - k₁_to_O (c_kd i) ∈ maximalIdeal O := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change residue O (cO i - k₁_to_O (c_kd i)) = 0
      rw [map_sub, ← he_k₁_κ (c_kd i), RingEquiv.apply_symm_apply, sub_self]
    rwa [hmax_O, Ideal.mem_span_singleton] at hm
  choose r hr using hdiff
  refine ⟨∑ i : ι_b, j (r i) * b i, Subtype.ext (Subtype.ext ?_)⟩
  have hsub_val : (x - kd_to_OL (∑ i : ι_b, (⟨(c_kd i).1, hk₁_le_kd (c_kd i).2⟩ : kd) * b_kd i)).val.val =
      x.val.val - (∑ i : ι_b, (⟨(c_kd i).1, hk₁_le_kd (c_kd i).2⟩ : kd) * b_kd i).1 := by
    change x.val.val - (kd_to_OL _).val.val = _; rw [hkd_to_OL_val]
  have hLsum : (∑ i : ι_b, (⟨(c_kd i).1, hk₁_le_kd (c_kd i).2⟩ : kd) * b_kd i).1 =
      ∑ i : ι_b, (c_kd i).1 * (b i).val.val :=
    (coe_sum_sub Finset.univ _).trans (Finset.sum_congr rfl fun i _ => by
      change (c_kd i).1 * (b_kd i).1 = _; rw [hb_val])
  have hRsum : (∑ i : ι_b, j (r i) * b i).val.val = ∑ i : ι_b, (r i).val.val * (b i).val.val :=
    (map_sum (L.subtype.comp OL.subtype).toAddMonoidHom _ Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => by
        change (j (r i)).val.val * (b i).val.val = _; rw [hj_val])
  change (x - kd_to_OL _).val.val = πL.val.val * (∑ i : ι_b, j (r i) * b i).val.val
  rw [hsub_val, hc, hLsum, ← Finset.sum_sub_distrib, hRsum, hπL_eq, hj_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (cO i).val.val - (c_kd i).1 = π.val.val * (r i).val.val := by
    simpa [hk₁_to_O_val] using congrArg (fun z : O => z.val.val) (hr i)
  change (c i).val * (b i).val.val - (c_kd i).1 * (b i).val.val = _
  rw [← sub_mul, show (c i).val = (cO i).val.val from rfl, hi, mul_assoc]

/-- Step 5 factored out to keep checking and kernel work well under 200k heartbeats. -/
lemma ol_ps_of_dvr
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p] [IsAlgClosed V.valuation.Completion]
    (D : Subfield V.valuation.Completion)
    (hD_isClosed : IsClosed (D : Set V.valuation.Completion))
    {t : ℕ} (ht_pos : 0 < t)
    {π : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype}
    (hπ_irr : Irreducible π)
    [IsDiscreteValuationRing ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)]
    [IsAdicComplete (maximalIdeal ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype))
      ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)]
    (hπE_ne : π.val.val ≠ 0) (hπE_lt : Valued.v π.val.val < 1)
    (hval_D : ∀ x : D, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v π.val.val ^ k)
    (hcofinal : ∀ (γ : (Valued.v (R := V.valuation.Completion)).ValueGroup₀), 0 < γ →
      ∃ m : ℕ, Valued.v.restrict π.val.val ^ m < γ)
    (hq_eq : Nat.card (ResidueField ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)) = p ^ t)
    (k₁_to_O : finSubfieldA V.valuation.Completion p t →+*
      (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype)
    (hk₁_to_O_val : ∀ z, (k₁_to_O z).val.val = z.1)
    (e_k₁_κ : finSubfieldA V.valuation.Completion p t ≃+*
      ResidueField ((Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype))
    (he_k₁_κ : ∀ z, e_k₁_κ z = residue _ (k₁_to_O z))
    (hdigit_O : ∀ x : (Valued.v (R := V.valuation.Completion)).valuationSubring.comap D.subtype,
      ∃ (c : finSubfieldA V.valuation.Completion p t) (r : _), x = k₁_to_O c + π * r)
    (d : ℕ) (hd : 0 < d) :
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let O := OE.comap D.subtype
    let q := Nat.card (ResidueField O)
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let j : O →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
      Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp O.subtype
        |>.codRestrict OL (fun x => x.2)
    ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
      (b : ι_b → OL),
      (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
      πL = j π ∧
      Irreducible πL ∧
      IsDiscreteValuationRing OL ∧
      IsAdicComplete (maximalIdeal OL) OL ∧
      Nat.card (ResidueField OL) = q ^ d ∧
      (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
      e PowerSeries.X = πL ∧
      (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
        ∃ y : O, j y = x) ∧
      (∀ x : L, ∃ c : ι_b → D,
        x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
      (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0) := by
  classical
  intro E OE O q L OL j
  let πE : E := π.val.val
  let k₁ := finSubfieldA E p t
  have hmax_O : maximalIdeal O = Ideal.span {π} := hπ_irr.maximalIdeal_eq
  have hq_eq' : q = p ^ t := hq_eq
  have hq_gt1 : 1 < q := by rw [hq_eq']; exact one_lt_pow₀ (Fact.out : p.Prime).one_lt ht_pos.ne'
  have hk₁_card : Nat.card k₁ = q := by rw [card_finSubfieldA E p t ht_pos, hq_eq']
  haveI : Finite k₁ := Nat.finite_of_card_ne_zero (by omega)
  have hk₁_in_O : ∀ z : k₁, z.1 ∈ D ∧ z.1 ∈ OE := fun z =>
    ⟨hk₁_to_O_val z ▸ (k₁_to_O z).val.2, hk₁_to_O_val z ▸ (k₁_to_O z).2⟩
  let kd := finSubfieldA E p (t * d)
  have hk₁_le_kd : k₁ ≤ kd := finSubfieldA_mono E p (dvd_mul_right t d)
  have hkd_card : Nat.card kd = q ^ d := by
    rw [card_finSubfieldA E p (t * d) (Nat.mul_pos ht_pos hd), hq_eq', ← pow_mul]
  haveI : Finite kd := Nat.finite_of_card_ne_zero (by rw [hkd_card]; positivity)
  have hkd_in_OL : ∀ z : kd, z.1 ∈ L ∧ z.1 ∈ OE := fun z =>
    ⟨Subfield.subset_closure (Or.inr (show z.1 ^ (q ^ d) = z.1 by
      rw [hq_eq', ← pow_mul]; exact z.2)),
     IAN.fixed_mem OE (one_lt_pow₀ hq_gt1 hd.ne') (show z.1 ^ (q ^ d) = z.1 by
      rw [hq_eq', ← pow_mul]; exact z.2)⟩
  letI : Algebra k₁ kd := (Subfield.inclusion hk₁_le_kd).toAlgebra
  haveI : FiniteDimensional k₁ kd := inferInstance
  let b_kd := Module.finBasis k₁ kd
  let ι_b := Fin (Module.finrank k₁ kd)
  let b : ι_b → OL := fun i => ⟨⟨(b_kd i).1, (hkd_in_OL (b_kd i)).1⟩, (hkd_in_OL (b_kd i)).2⟩
  have hb_key : ∀ (c : ι_b → D) (i₀ : ι_b),
      c i₀ ≠ 0 → (∀ i, Valued.v (c i).val ≤ Valued.v (c i₀).val) →
      Valued.v (∑ i : ι_b, (c i).val * (b i).val.val) = Valued.v (c i₀).val :=
    fun c i₀ hc₀ hmax =>
      ol_basis_val_key D hπE_lt ht_pos hd hq_eq hmax_O k₁_to_O hk₁_to_O_val e_k₁_κ he_k₁_κ (fun _ _ => rfl) b_kd c i₀ hc₀ hmax
  have hL_coord : ∀ x : L, ∃ c : ι_b → D,
      x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
      (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE) := by
    have h := ol_subL_coord D ht_pos hd (fun z => (hk₁_in_O z).1) (fun _ _ => rfl) b_kd
      (fun i => (hkd_in_OL (b_kd i)).2) hb_key
    intro x
    have hx' : x.val ∈ Subfield.closure (Set.range D.subtype ∪ {y : E | y ^ (p ^ (t * d)) = y}) := by
      have hset : ({y : E | y ^ (q ^ d) = y} : Set E) = {y : E | y ^ (p ^ (t * d)) = y} := by
        ext y; simp [hq_eq', ← pow_mul]
      exact hset ▸ x.2
    exact h ⟨x.val, hx'⟩
  -- Deduce `IsDiscreteValuationRing OL`, `Irreducible (j π)`, `IsAdicComplete`, `PowerSeries kd ≃+* OL`!
  let πL : OL := j π
  have hπL_val : πL.val.val = πE := rfl
  have hval_L : ∀ x : L, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v πE ^ k := by
    intro x hx0
    obtain ⟨c, hc, _⟩ := hL_coord x
    have hex : ∃ i, c i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx0 (by simp [hc, hall])
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨i₀, hmax⟩ := exists_max_fn (fun i => Valued.v (c i).val) j₀
    have hc₀ : c i₀ ≠ 0 := fun h0 => by
      have h := hmax j₀
      rw [h0, show (0 : D).val = 0 from rfl, map_zero] at h
      exact hj₀ (Subtype.ext ((Valuation.zero_iff Valued.v).mp (le_antisymm h zero_le)))
    obtain ⟨k, hk⟩ := hval_D (c i₀) (fun h0 => hc₀ (Subtype.ext h0))
    refine ⟨k, ?_⟩
    rw [← hk, hc]
    exact hb_key c i₀ hc₀ hmax
  have hL_isClosed : IsClosed (L : Set E) :=
    ol_isClosed_of_coord D hD_isClosed L
      (fun d => Subfield.subset_closure (Or.inl ⟨d, rfl⟩))
      (fun i => (b i).val.val) (fun i => (b i).val.2)
      (fun x => (hL_coord x).imp fun c hc => hc.1) hb_key
  obtain ⟨hOL_unit_iff, hOL_pow_fac, hπL_irr, hOL_dvr, hOL_comp, hmax_OL, hpow_OL_iff⟩ :=
    dvr_of_val_subring L hL_isClosed πL.val.2 hπE_ne hπE_lt hval_L hcofinal
  letI : IsDiscreteValuationRing OL := hOL_dvr
  letI : IsAdicComplete (maximalIdeal OL) OL := hOL_comp
  let kd_to_OL : kd →+* OL :=
    { toFun := fun z => ⟨⟨z.1, (hkd_in_OL z).1⟩, (hkd_in_OL z).2⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hkd_surj_OL : ∀ x : OL, ∃ c : kd, x - kd_to_OL c ∈ maximalIdeal OL :=
    ol_kd_surj D L hmax_O hmax_OL j rfl (fun _ => rfl) hk₁_le_kd k₁_to_O hk₁_to_O_val
      e_k₁_κ he_k₁_κ kd_to_OL (fun _ => rfl) b_kd b (fun _ => rfl) hL_coord
  obtain ⟨e, hres_card, he_C, he_X, hcoeff_k1_iff⟩ :=
    ol_ps_finish hπ_irr hπL_irr j rfl k₁_to_O kd_to_OL hk₁_le_kd
      (fun z => Subtype.ext (Subtype.ext (hk₁_to_O_val z))) hdigit_O hkd_surj_OL hkd_card
  have hb_li : ∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0 := by
    intro c hsum j₀
    by_contra hj₀
    obtain ⟨i₀, hmax⟩ := exists_max_fn (fun i => Valued.v (c i).val) j₀
    have hc₀ : c i₀ ≠ 0 := fun h0 => by
      have h := hmax j₀
      rw [h0, show (0 : D).val = 0 from rfl, map_zero] at h
      exact hj₀ (Subtype.ext ((Valuation.zero_iff Valued.v).mp (le_antisymm h zero_le)))
    have hveq := hb_key c i₀ hc₀ hmax
    rw [hsum, map_zero] at hveq
    exact hc₀ (Subtype.ext ((Valuation.zero_iff Valued.v).mp hveq.symm))
  exact ⟨kd, e, πL, ι_b, inferInstance, b, rfl, rfl, hπL_irr, inferInstance, inferInstance,
    hres_card, fun z => congrArg (fun w : OL => w.val.val) (he_C z), he_X, hcoeff_k1_iff,
    hL_coord, hb_li⟩

lemma complete_dvr_O
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [Finite (ResidueField v.val)]
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := IAN.inc V
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    IsClosed (D : Set E) ∧
    ∃ π : O, Irreducible π ∧ IsDiscreteValuationRing O ∧ IsAdicComplete (maximalIdeal O) O ∧
      maximalIdeal O = Ideal.span {π} ∧
      π.val.val ≠ 0 ∧ Valued.v π.val.val < 1 ∧
      (∀ x : D, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v π.val.val ^ k) ∧
      (∀ (γ : (Valued.v (R := E)).ValueGroup₀), 0 < γ → ∃ m : ℕ, Valued.v.restrict π.val.val ^ m < γ) := by
  classical
  intro B E OE inc D O
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom inc.injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  haveI : IsDiscreteValuationRing v.val := v.2
  have hD_cl : (D : Set E) = closure (Set.range fun x : F => inc (algebraMap F B x)) :=
    closure_range_eq_subfield (inc.comp (algebraMap F B))
  have hD_isClosed : IsClosed (D : Set E) := hD_cl ▸ isClosed_closure
  -- Uniformizer `t_v` of `v.val`, mapped to `π : O`.
  obtain ⟨t_v, ht_v⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have ht_v0 : t_v.val ≠ 0 := fun h => ht_v.ne_zero (Subtype.ext h)
  let fF : F →+* E := inc.comp (algebraMap F B)
  let πE : E := fF t_v.val
  have hπE_ne : πE ≠ 0 := (map_ne_zero_iff fF fF.injective).mpr ht_v0
  have hπE_mem_D : πE ∈ D := Subfield.subset_closure (subset_closure ⟨t_v.val, rfl⟩)
  have hπE_lt : Valued.v πE < 1 := by
    change Valued.extensionValuation (↑(WithVal.toVal V.valuation (algebraMap F B t_v.val)) : E) < 1
    rw [Valued.extensionValuation_apply_coe, show (1 : _) = V.valuation 1 from (map_one _).symm]
    by_contra hge; push Not at hge
    have hinv_le : V.valuation (algebraMap F B t_v.val)⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge
    have hinv_V : (algebraMap F B t_v.val)⁻¹ ∈ V := (V.valuation_le_one_iff _).mp hinv_le
    have hinv_v : (t_v.val)⁻¹ ∈ v.val := by
      have : algebraMap F B (t_v.val)⁻¹ ∈ V := by
        rw [map_inv₀]; exact hinv_V
      exact Set.ext_iff.mp (congrArg (SetLike.coe) hv) (t_v.val)⁻¹ |>.mp this
    exact ht_v.not_isUnit (IsUnit.of_mul_eq_one (⟨t_v.val⁻¹, hinv_v⟩ : v.val)
      (Subtype.ext (mul_inv_cancel₀ ht_v0)))
  let π : O := ⟨⟨πE, hπE_mem_D⟩, le_of_lt hπE_lt⟩
  have hπE_vne : Valued.v πE ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hπE_ne
  have hval_D : ∀ x : D, x.val ≠ 0 → ∃ k : ℤ, Valued.v x.val = Valued.v πE ^ k := by
    intro x hx0
    have hx_cl : x.val ∈ closure (Set.range fF) := hD_cl ▸ x.2
    have hγ_pos : 0 < Valued.v x.val :=
      pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff Valued.v).mpr hx0)
    have hball : {y : E | Valued.v (y - x.val) < Valued.v x.val} ∈ 𝓝 x.val := by
      have hopen : IsOpen {y : E | Valued.v (y - x.val) < Valued.v x.val} := by
        have h1 : IsOpen {w : E | Valued.v.restrict w < Valued.v.restrict x.val} :=
          Valued.isOpen_ball E (Valued.v.restrict x.val)
        have heq : {y : E | Valued.v (y - x.val) < Valued.v x.val} =
            (fun y => y - x.val) ⁻¹' {w : E | Valued.v.restrict w < Valued.v.restrict x.val} := by
          ext y
          change Valued.v (y - x.val) < Valued.v x.val ↔
            Valued.v.restrict (y - x.val) < Valued.v.restrict x.val
          exact (Valuation.restrict_lt_iff Valued.v).symm
        rw [heq]; exact h1.preimage (continuous_sub_right x.val)
      exact hopen.mem_nhds (by simpa [sub_self] using hγ_pos)
    rw [mem_closure_iff_nhds] at hx_cl
    obtain ⟨_, hy_ball, a, rfl⟩ := hx_cl _ hball
    have hy_lt : Valued.v (fF a - x.val) < Valued.v x.val := hy_ball
    have hveq : Valued.v (fF a) = Valued.v x.val := by
      have h := val_add_eq_right_of_lt Valued.v hy_lt
      rwa [sub_add_cancel] at h
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero] at hveq; exact hγ_pos.ne' hveq.symm
    have hvf_unit : ∀ u : v.valˣ, Valued.v (fF u.val.1) = 1 := fun u => by
      have hmem1 : fF u.val.1 ∈ OE := by
        change Valued.extensionValuation (↑(WithVal.toVal V.valuation (algebraMap F B u.val.1)) : E) ≤ 1
        rw [Valued.extensionValuation_apply_coe]
        exact (V.valuation_le_one_iff _).mpr ((Set.ext_iff.mp (congrArg SetLike.coe hv) u.val.1).mpr u.val.2)
      have hmem2 : fF (u⁻¹).val.1 ∈ OE := by
        change Valued.extensionValuation (↑(WithVal.toVal V.valuation (algebraMap F B (u⁻¹).val.1)) : E) ≤ 1
        rw [Valued.extensionValuation_apply_coe]
        exact (V.valuation_le_one_iff _).mpr ((Set.ext_iff.mp (congrArg SetLike.coe hv) (u⁻¹).val.1).mpr (u⁻¹).val.2)
      have hmul : Valued.v (fF u.val.1) * Valued.v (fF (u⁻¹).val.1) = 1 := by
        rw [← map_mul, ← map_mul, show u.val.1 * (u⁻¹).val.1 = 1 from
          congrArg Subtype.val u.mul_inv, map_one, map_one]
      refine le_antisymm hmem1 ?_
      by_contra hlt; push Not at hlt
      have h3 : Valued.v (fF u.val.1) * Valued.v (fF (u⁻¹).val.1) < 1 :=
        calc Valued.v (fF u.val.1) * Valued.v (fF (u⁻¹).val.1)
            ≤ Valued.v (fF u.val.1) * 1 := mul_le_mul_of_nonneg_left hmem2 zero_le'
          _ = Valued.v (fF u.val.1) := mul_one _
          _ < 1 := hlt
      rw [hmul] at h3; exact lt_irrefl _ h3
    rcases v.val.mem_or_inv_mem a with ha | ha
    · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨a, ha⟩ : v.val) ≠ 0 from fun h => ha0 (congrArg Subtype.val h)) ht_v
      refine ⟨k, ?_⟩
      have ha_eq : a = u.val.1 * t_v.val ^ k := congrArg Subtype.val hu
      rw [← hveq, ha_eq, map_mul, map_pow, map_mul, map_pow, hvf_unit u, one_mul, zpow_natCast]
    · obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (show (⟨a⁻¹, ha⟩ : v.val) ≠ 0 from fun h =>
          inv_ne_zero ha0 (congrArg Subtype.val h)) ht_v
      refine ⟨-(k : ℤ), ?_⟩
      have ha_eq : a⁻¹ = u.val.1 * t_v.val ^ k := congrArg Subtype.val hu
      rw [← hveq, show a = (a⁻¹)⁻¹ from (inv_inv a).symm, map_inv₀, map_inv₀, ha_eq,
        map_mul, map_pow, map_mul, map_pow, hvf_unit u, one_mul, zpow_neg, zpow_natCast]
  have hcofinal : ∀ (γ : (Valued.v (R := E)).ValueGroup₀), 0 < γ →
      ∃ m : ℕ, Valued.v.restrict πE ^ m < γ :=
    fun γ hγ => hcofinal_of_alg (D := D) V hπE_ne hπE_lt
      (fun a => Subfield.subset_closure (subset_closure ⟨a, rfl⟩)) hval_D γ hγ
  obtain ⟨_, _, hπ_irr, hO_dvr, hO_comp, hmax_O, _⟩ :=
    dvr_of_val_subring D hD_isClosed hπE_mem_D hπE_ne hπE_lt hval_D hcofinal
  exact ⟨hD_isClosed, π, hπ_irr, hO_dvr, hO_comp, hmax_O, hπE_ne, hπE_lt, hval_D, hcofinal⟩

lemma lift_teichmuller_dvr
    {p t : ℕ} [Fact p.Prime] {E Γ₀ : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀]
    (D : Subfield E)
    {π : (Valued.v (R := E)).valuationSubring.comap D.subtype}
    (hπ_irr : Irreducible π)
    [IsDiscreteValuationRing ((Valued.v (R := E)).valuationSubring.comap D.subtype)]
    [IsAdicComplete (maximalIdeal ((Valued.v (R := E)).valuationSubring.comap D.subtype))
      ((Valued.v (R := E)).valuationSubring.comap D.subtype)]
    (hmax_O : maximalIdeal ((Valued.v (R := E)).valuationSubring.comap D.subtype) = Ideal.span {π})
    (ht_pos : 0 < t)
    (hq_eq : Nat.card (ResidueField ((Valued.v (R := E)).valuationSubring.comap D.subtype)) = p ^ t) :
    let O := (Valued.v (R := E)).valuationSubring.comap D.subtype
    let κ := ResidueField O
    let k₁ := finSubfieldA E p t
    ∃ (k₁_to_O : k₁ →+* O) (e_k₁_κ : k₁ ≃+* κ),
      (∀ z : k₁, (k₁_to_O z).val.val = z.1) ∧
      (∀ z : k₁, e_k₁_κ z = residue O (k₁_to_O z)) ∧
      (∀ x : O, ∃ (c : k₁) (r : O), x = k₁_to_O c + π * r) := by
  classical
  intro O κ k₁
  let q := Nat.card κ
  have hq_def : q = p ^ t := hq_eq
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by change q ≠ 0; rw [hq_def]; exact pow_ne_zero t (Fact.out : p.Prime).ne_zero)
  letI : Fintype κ := Fintype.ofFinite κ
  haveI : CharP O p := (D.subtype.comp O.subtype).charP
    (fun _ _ e => Subtype.ext (Subtype.ext e)) p
  have hk₁_card : Nat.card k₁ = q := by rw [card_finSubfieldA E p t ht_pos, hq_def]
  haveI : Finite k₁ := Nat.finite_of_card_ne_zero (by rw [hk₁_card, hq_def]; exact pow_ne_zero t (Fact.out : p.Prime).ne_zero)
  letI : Fintype k₁ := Fintype.ofFinite k₁
  have hk₁_lift : ∀ a : κ, ∃ x : O, x ^ q = x ∧ residue O x = a := fun a => by
    obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective a
    let F1 : Fin 1 → MvPolynomial (Fin 1) O := fun _ => MvPolynomial.X 0 ^ q - MvPolynomial.X 0
    have hF1_res : π ∣ MvPolynomial.eval (fun _ => x₀) (F1 0) := by
      have h0 : residue O (x₀ ^ q - x₀) = 0 := by
        rw [map_sub, map_pow, show residue O x₀ = a from hx₀,
          show a ^ q = a by simpa [q, Nat.card_eq_fintype_card] using FiniteField.pow_card a,
          sub_self]
      have hmem : x₀ ^ q - x₀ ∈ maximalIdeal O := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [hmax_O, Ideal.mem_span_singleton] at hmem
      simpa [F1] using hmem
    have hjac1 : IsUnit (jacMat F1 (fun _ => x₀)).det := by
      have hq0 : (q : O) = 0 := (CharP.cast_eq_zero_iff O p q).mpr (by
        rw [hq_def]; exact dvd_pow_self p ht_pos.ne')
      have hd : (jacMat F1 (fun _ => x₀)).det = -1 := by
        rw [Matrix.det_unique]; simp [jacMat, F1, MvPolynomial.pderiv_X, hq0]
      rw [hd]; exact isUnit_neg_one
    obtain ⟨x, hx_eq, hx_cong, _⟩ := mv_newton_lift hπ_irr F1 (fun _ => x₀) (fun _ => hF1_res) hjac1
    exact ⟨x 0, by simpa [F1, sub_eq_zero] using hx_eq 0, (dvr_res_eq_of_dvd hmax_O (hx_cong 0)).trans hx₀⟩
  choose liftO hliftO_pow hliftO_res using hk₁_lift
  have hliftO_in_k1 : ∀ a : κ, (liftO a).val.val ∈ k₁ := fun a => by
    change (liftO a).val.val ^ (p ^ t) = (liftO a).val.val
    rw [← hq_eq]; exact congrArg (fun z : O => z.val.val) (hliftO_pow a)
  let toK1 : κ → k₁ := fun a => ⟨(liftO a).val.val, hliftO_in_k1 a⟩
  have htoK1_inj : Function.Injective toK1 := fun a b h => by
    have heq : liftO a = liftO b := Subtype.ext (Subtype.ext (congrArg (fun z : k₁ => z.1) h))
    have hres := congrArg (residue O) heq
    rwa [hliftO_res a, hliftO_res b] at hres
  have htoK1_bij : Function.Bijective toK1 :=
    (Fintype.bijective_iff_injective_and_card toK1).mpr
      ⟨htoK1_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk₁_card]⟩
  have hk₁_in_O : ∀ z : k₁, z.1 ∈ D ∧ z.1 ∈ (Valued.v (R := E)).valuationSubring := fun z => by
    obtain ⟨a, ha⟩ := htoK1_bij.2 z
    have heq : (liftO a).val.val = z.1 := congrArg Subtype.val ha
    exact ⟨heq ▸ (liftO a).val.2, heq ▸ (liftO a).2⟩
  let k₁_to_O : k₁ →+* O :=
    { toFun := fun z => ⟨⟨z.1, (hk₁_in_O z).1⟩, (hk₁_in_O z).2⟩
      map_one' := Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  let res_k₁ : k₁ →+* κ := (residue O).comp k₁_to_O
  have hres_toK1 : ∀ a : κ, res_k₁ (toK1 a) = a := fun a => by
    have hk : k₁_to_O (toK1 a) = liftO a := Subtype.ext (Subtype.ext rfl)
    change residue O (k₁_to_O (toK1 a)) = a
    rw [hk, hliftO_res a]
  have hres_k₁_bij : Function.Bijective res_k₁ := by
    refine ⟨fun x y hxy => ?_, fun a => ⟨toK1 a, hres_toK1 a⟩⟩
    obtain ⟨a, rfl⟩ := htoK1_bij.2 x
    obtain ⟨b, rfl⟩ := htoK1_bij.2 y
    rw [hres_toK1 a, hres_toK1 b] at hxy; rw [hxy]
  let e_k₁_κ : k₁ ≃+* κ := RingEquiv.ofBijective res_k₁ hres_k₁_bij
  refine ⟨k₁_to_O, e_k₁_κ, fun _ => rfl, fun _ => rfl, fun x => ?_⟩
  let c := e_k₁_κ.symm (residue O x)
  have hdiff : x - k₁_to_O c ∈ maximalIdeal O := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change residue O (x - k₁_to_O c) = 0
    rw [map_sub, show residue O (k₁_to_O c) = e_k₁_κ c from rfl,
      RingEquiv.apply_symm_apply, sub_self]
  rw [hmax_O, Ideal.mem_span_singleton] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  exact ⟨c, r, eq_add_of_sub_eq' hr⟩

theorem complete_dvr_and_ol_ps
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [Finite (ResidueField v.val)]
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := IAN.inc V
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let q := Nat.card κ
    ∃ (t : ℕ) (π : O),
      0 < t ∧ q = p ^ t ∧
      IsDiscreteValuationRing O ∧
      IsAdicComplete (maximalIdeal O) O ∧
      Irreducible π ∧
    ∀ (d : ℕ), 0 < d →
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let j : O →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
      Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp O.subtype
        |>.codRestrict OL (fun x => x.2)
    ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
      (b : ι_b → OL),
      (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
      πL = j π ∧
      Irreducible πL ∧
      IsDiscreteValuationRing OL ∧
      IsAdicComplete (maximalIdeal OL) OL ∧
      Nat.card (ResidueField OL) = q ^ d ∧
      (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
      e PowerSeries.X = πL ∧
      (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
        ∃ y : O, j y = x) ∧
      (∀ x : L, ∃ c : ι_b → D,
        x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
      (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0) := by
  classical
  intro B E OE inc D O κ q
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom inc.injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  obtain ⟨hD_isClosed, π, hπ_irr, hO_dvr, hO_comp, hmax_O, hπE_ne, hπE_lt, hval_D, hcofinal⟩ :=
    complete_dvr_O v V hv
  letI : IsDiscreteValuationRing O := hO_dvr
  letI : IsAdicComplete (maximalIdeal O) O := hO_comp
  let πE : E := π.val.val
  -- Step 2: `Nat.card κ = p ^ t` with `0 < t`.
  have hcard_ex : ∃ t : ℕ, 0 < t ∧ q = p ^ t := by
    obtain ⟨t, ht⟩ := IAN.count_res p V (algebraMap F B) v.val hv
    have hq_eq : q = p ^ t := ht
    have ht_pos : 0 < t := by
      by_contra h0; push_neg at h0
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero] at hq_eq
      have hcard_ge : 1 < Nat.card κ := by
        have hfin : Finite κ := Nat.finite_of_card_ne_zero (by rw [show Nat.card κ = q from rfl, hq_eq]; omega)
        exact Finite.one_lt_card
      exact (ne_of_gt hcard_ge) hq_eq
    exact ⟨t, ht_pos, hq_eq⟩
  obtain ⟨t, ht_pos, hq_eq⟩ := hcard_ex
  obtain ⟨k₁_to_O, e_k₁_κ, hk₁_val, he_k₁_κ, hdigit_O⟩ :=
    lift_teichmuller_dvr D hπ_irr hmax_O ht_pos hq_eq
  exact ⟨t, π, ht_pos, hq_eq, inferInstance, inferInstance, hπ_irr,
    fun d hd => by
      obtain ⟨kd, e, πL, ι_b, hfin, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        ol_ps_of_dvr V D hD_isClosed ht_pos hπ_irr hπE_ne hπE_lt
          hval_D hcofinal hq_eq k₁_to_O hk₁_val e_k₁_κ he_k₁_κ hdigit_O d hd
      exact ⟨kd, e, πL, ι_b, hfin, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- Extended version of `complete_dvr_and_ol_ps` also exposing the Teichmüller lift
`k₁_to_O : finSubfieldA E p t →+* O`, `e_k₁_κ`, `hdigit_O`, and `hb_li`. -/
theorem complete_dvr_and_ol_ps_ext
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (V : ValuationSubring (AlgebraicClosure F))
    [CharP V.valuation.Completion p]
    [Finite (ResidueField v.val)]
    (hv : V.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := IAN.inc V
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let q := Nat.card κ
    ∃ (t : ℕ) (π : O) (k₁_to_O : finSubfieldA E p t →+* O)
      (e_k₁_κ : finSubfieldA E p t ≃+* κ),
      0 < t ∧ q = p ^ t ∧
      IsDiscreteValuationRing O ∧
      IsAdicComplete (maximalIdeal O) O ∧
      Irreducible π ∧
      (∀ z, (k₁_to_O z).val.val = z.1) ∧
      (∀ z, e_k₁_κ z = residue O (k₁_to_O z)) ∧
      (∀ x : O, ∃ (c : finSubfieldA E p t) (r : O), x = k₁_to_O c + π * r) ∧
    ∀ (d : ℕ), 0 < d →
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let j : O →+* OL := (Subfield.inclusion (show D ≤ L from fun _ hx =>
      Subfield.subset_closure (Or.inl ⟨⟨_, hx⟩, rfl⟩))).comp O.subtype
        |>.codRestrict OL (fun x => x.2)
    ∃ (kd : Subfield E) (e : PowerSeries kd ≃+* OL) (πL : OL) (ι_b : Type) (_ : Fintype ι_b)
      (b : ι_b → OL),
      (kd : Set E) = {x : E | x ^ (p ^ (t * d)) = x} ∧
      πL = j π ∧
      Irreducible πL ∧
      IsDiscreteValuationRing OL ∧
      IsAdicComplete (maximalIdeal OL) OL ∧
      Nat.card (ResidueField OL) = q ^ d ∧
      (∀ z : kd, (e (PowerSeries.C z)).val.val = z.1) ∧
      e PowerSeries.X = πL ∧
      (∀ x : OL, (∀ i, ((e.symm x).coeff i).1 ^ (p ^ t) = ((e.symm x).coeff i).1) ↔
        ∃ y : O, j y = x) ∧
      (∀ x : L, ∃ c : ι_b → D,
        x.val = ∑ i : ι_b, (c i).val * (b i).val.val ∧
        (x.val ∈ OE ↔ ∀ i : ι_b, (c i).val ∈ OE)) ∧
      (∀ c : ι_b → D, ∑ i : ι_b, (c i).val * (b i).val.val = 0 → ∀ i, c i = 0) := by
  classical
  intro B E OE inc D O κ q
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom inc.injective p
  haveI : IsAlgClosed E := IAN.closed_inc V
  obtain ⟨hD_isClosed, π, hπ_irr, hO_dvr, hO_comp, hmax_O, hπE_ne, hπE_lt, hval_D, hcofinal⟩ :=
    complete_dvr_O v V hv
  letI : IsDiscreteValuationRing O := hO_dvr
  letI : IsAdicComplete (maximalIdeal O) O := hO_comp
  have hcard_ex : ∃ t : ℕ, 0 < t ∧ q = p ^ t := by
    obtain ⟨t, ht⟩ := IAN.count_res p V (algebraMap F B) v.val hv
    have hq_eq : q = p ^ t := ht
    have ht_pos : 0 < t := by
      by_contra h0; push_neg at h0
      have ht0 : t = 0 := by omega
      rw [ht0, pow_zero] at hq_eq
      have hcard_ge : 1 < Nat.card κ := by
        have hfin : Finite κ := Nat.finite_of_card_ne_zero (by rw [show Nat.card κ = q from rfl, hq_eq]; omega)
        exact Finite.one_lt_card
      exact (ne_of_gt hcard_ge) hq_eq
    exact ⟨t, ht_pos, hq_eq⟩
  obtain ⟨t, ht_pos, hq_eq⟩ := hcard_ex
  obtain ⟨k₁_to_O, e_k₁_κ, hk₁_val, he_k₁_κ, hdigit_O⟩ :=
    lift_teichmuller_dvr D hπ_irr hmax_O ht_pos hq_eq
  exact ⟨t, π, k₁_to_O, e_k₁_κ, ht_pos, hq_eq, inferInstance, inferInstance, hπ_irr,
    hk₁_val, he_k₁_κ, hdigit_O,
    fun d hd => ol_ps_of_dvr V D hD_isClosed ht_pos hπ_irr hπE_ne hπE_lt
      hval_D hcofinal hq_eq k₁_to_O hk₁_val e_k₁_κ he_k₁_κ hdigit_O d hd⟩



end
end V4UMPA
