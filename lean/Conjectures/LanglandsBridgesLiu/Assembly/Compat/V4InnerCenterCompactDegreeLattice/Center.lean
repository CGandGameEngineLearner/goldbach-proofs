-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Center.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 4f26e68d4b1f2cec19aef0ae030c72e7c8aad91f45ea0de20aef06ec0b54a8ba.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section IntEqs

def matrixUnitEqs (K : Type*) [CommRing K] (n : ℕ) :
    Set (MvPolynomial (Bool × Fin n × Fin n) K) :=
  {p | ∃ i j : Fin n,
    p = (∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0) ∨
    p = (∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0)}

def cdMat {R : Type*} {n : ℕ} (a b : Matrix (Fin n) (Fin n) R)
    (i : Bool × Fin n × Fin n) : R :=
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2

lemma eval_matrixUnitEqs {K : Type*} [CommRing K] {n : ℕ}
    (x : (Matrix (Fin n) (Fin n) K)ˣ) {p : MvPolynomial (Bool × Fin n × Fin n) K}
    (hp : p ∈ matrixUnitEqs K n) : eval (cdMat x.val x.inv) p = 0 := by
  rcases hp with ⟨i, j, rfl | rfl⟩
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) x.val_inv
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [cdMat, map_sub, map_sum, map_mul, eval_X, apply_ite] using sub_eq_zero.mpr h
  · have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) x.inv_val
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [cdMat, map_sub, map_sum, map_mul, eval_X, apply_ite] using sub_eq_zero.mpr h

lemma mem_zeroLocus_matrixUnitEqs {K : Type*} [CommRing K] {n : ℕ}
    {a : Bool × Fin n × Fin n → K}
    (ha : ∀ p ∈ matrixUnitEqs K n, eval a p = 0) :
    ∃ x : (Matrix (Fin n) (Fin n) K)ˣ, cdMat x.val x.inv = a := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a (true, i, j)
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a (false, i, j)
  have hAB : A * B = 1 := by
    ext i j
    have h := ha _ ⟨i, j, Or.inl rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, map_one, map_zero] at h
    by_cases hij : i = j
    · simpa [A, B, Matrix.mul_apply, Matrix.one_apply, hij] using sub_eq_zero.mp (by simpa [hij] using h)
    · simpa [A, B, Matrix.mul_apply, Matrix.one_apply, hij] using sub_eq_zero.mp (by simpa [hij] using h)
  have hBA : B * A = 1 := by
    ext i j
    have h := ha _ ⟨i, j, Or.inr rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, map_one, map_zero] at h
    by_cases hij : i = j
    · simpa [A, B, Matrix.mul_apply, Matrix.one_apply, hij] using sub_eq_zero.mp (by simpa [hij] using h)
    · simpa [A, B, Matrix.mul_apply, Matrix.one_apply, hij] using sub_eq_zero.mp (by simpa [hij] using h)
  refine ⟨⟨A, B, hAB, hBA⟩, funext fun z => ?_⟩
  rcases z with ⟨b, i, j⟩
  cases b <;> rfl

def liftCoeff {L B σ : Type*} [CommRing L] [CommRing B] [Algebra L B]
    (ℓ : B →ₗ[L] L) : MvPolynomial σ B →ₗ[L] MvPolynomial σ L :=
  { toFun := fun q => ∑ s ∈ q.support, MvPolynomial.monomial s (ℓ (q.coeff s))
    map_add' := fun p q => by
      classical
      ext s
      have hr : ∀ g : MvPolynomial σ B,
          (∑ x ∈ g.support, monomial x (ℓ (g.coeff x))).coeff s = ℓ (g.coeff s) := fun g => by
        rw [coeff_sum]
        by_cases hs : s ∈ g.support
        · rw [Finset.sum_eq_single s]
          · simp [coeff_monomial]
          · intro b _ hb; simp [coeff_monomial, hb]
          · intro hc; exact absurd hs hc
        · rw [Finset.sum_eq_zero]
          · rw [notMem_support_iff.mp hs, map_zero]
          · intro b hb; simp [coeff_monomial, show b ≠ s from fun e => hs (e ▸ hb)]
      rw [hr (p + q), show (p + q).coeff s = p.coeff s + q.coeff s from map_add (lcoeff B s) p q,
        map_add, show (∑ x ∈ p.support, monomial x (ℓ (p.coeff x)) +
          ∑ x ∈ q.support, monomial x (ℓ (q.coeff x))).coeff s =
          (∑ x ∈ p.support, monomial x (ℓ (p.coeff x))).coeff s +
          (∑ x ∈ q.support, monomial x (ℓ (q.coeff x))).coeff s from map_add (lcoeff L s) _ _,
        hr p, hr q]
    map_smul' := fun c p => by
      classical
      ext s
      have hr : ∀ g : MvPolynomial σ B,
          (∑ x ∈ g.support, monomial x (ℓ (g.coeff x))).coeff s = ℓ (g.coeff s) := fun g => by
        rw [coeff_sum]
        by_cases hs : s ∈ g.support
        · rw [Finset.sum_eq_single s]
          · simp [coeff_monomial]
          · intro b _ hb; simp [coeff_monomial, hb]
          · intro hc; exact absurd hs hc
        · rw [Finset.sum_eq_zero]
          · rw [notMem_support_iff.mp hs, map_zero]
          · intro b hb; simp [coeff_monomial, show b ≠ s from fun e => hs (e ▸ hb)]
      rw [hr (c • p), RingHom.id_apply, coeff_smul, coeff_smul, hr p, ℓ.map_smul] }

lemma liftCoeff_coeff {L B σ : Type*} [CommRing L] [CommRing B] [Algebra L B]
    (ℓ : B →ₗ[L] L) (q : MvPolynomial σ B) (s : σ →₀ ℕ) :
    (liftCoeff ℓ q).coeff s = ℓ (q.coeff s) := by
  classical
  change (∑ x ∈ q.support, monomial x (ℓ (q.coeff x))).coeff s = ℓ (q.coeff s)
  rw [coeff_sum]
  by_cases hs : s ∈ q.support
  · rw [Finset.sum_eq_single s]
    · simp [coeff_monomial]
    · intro b _ hb; simp [coeff_monomial, hb]
    · intro hc; exact absurd hs hc
  · rw [Finset.sum_eq_zero]
    · rw [notMem_support_iff.mp hs, map_zero]
    · intro b hb; simp [coeff_monomial, show b ≠ s from fun e => hs (e ▸ hb)]

lemma liftCoeff_mul_map_mem {L B σ : Type*} [CommRing L] [CommRing B] [Algebra L B]
    (ℓ : B →ₗ[L] L) {I : Ideal (MvPolynomial σ L)}
    {q : MvPolynomial σ B} {h : MvPolynomial σ B}
    (hh : h ∈ I.map (MvPolynomial.map (algebraMap L B))) :
    liftCoeff ℓ (q * h) ∈ I := by
  classical
  have hmon : ∀ (u : MvPolynomial σ B) (g : MvPolynomial σ L), g ∈ I →
      liftCoeff ℓ (u * MvPolynomial.map (algebraMap L B) g) ∈ I := fun u g hg => by
    induction u using MvPolynomial.induction_on' with
    | add a b ha hb => rw [add_mul, map_add]; exact I.add_mem ha hb
    | monomial α c =>
      have heq : liftCoeff ℓ (monomial α c * MvPolynomial.map (algebraMap L B) g) =
          C (ℓ c) * (monomial α (1 : L) * g) := by
        ext s
        rw [liftCoeff_coeff, ← smul_eq_C_mul, coeff_smul, smul_eq_mul,
          coeff_monomial_mul', coeff_monomial_mul']
        split_ifs with hle
        · rw [coeff_map, show c * algebraMap L B (g.coeff (s - α)) = g.coeff (s - α) • c by
            rw [Algebra.smul_def, mul_comm], ℓ.map_smul, smul_eq_mul, one_mul, mul_comm]
        · simp
      rw [heq]
      exact I.mul_mem_left _ (I.mul_mem_left _ hg)
  have hmain : ∀ h ∈ I.map (MvPolynomial.map (algebraMap L B)),
      ∀ q : MvPolynomial σ B, liftCoeff ℓ (q * h) ∈ I := fun h hh => by
    refine Submodule.span_induction ?_ (fun q => by simp)
      (fun a b _ _ ha hb q => by rw [mul_add, map_add]; exact I.add_mem (ha q) (hb q))
      (fun c a _ ha q => by
        change liftCoeff ℓ (q * (c * a)) ∈ I
        rw [← mul_assoc]; exact ha (q * c)) hh
    rintro _ ⟨g, hg, rfl⟩ q
    exact hmon q g hg
  exact hmain h hh q

lemma retract_ideal_map {L B σ : Type*} [Field L] [Field B] [Algebra L B]
    {I : Ideal (MvPolynomial σ L)} {f : MvPolynomial σ L}
    (hf : MvPolynomial.map (algebraMap L B) f ∈
      I.map (MvPolynomial.map (algebraMap L B))) : f ∈ I := by
  classical
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L B)
    (LinearMap.ker_eq_bot.mpr (algebraMap L B).injective)
  have hr_map : liftCoeff ℓ (MvPolynomial.map (algebraMap L B) f) = f := by
    ext s
    rw [liftCoeff_coeff, coeff_map]
    exact LinearMap.congr_fun hℓ (f.coeff s)
  have h1 := liftCoeff_mul_map_mem ℓ (q := 1) hf
  rw [one_mul, hr_map] at h1
  exact h1

lemma int_eqs_van (p n : ℕ) [Fact p.Prime]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {B : Type*} [Field B] [CharP B p] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    {E : Type*} [Field E] [CharP E p]
    {f : MvPolynomial (Bool × Fin n × Fin n) (ZMod p)}
    (hf : ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) f = 0)
    {x : (Matrix (Fin n) (Fin n) E)ˣ}
    (hx : ∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat x.val x.inv) q = 0) :
    eval₂ (ZMod.castHom (dvd_refl p) E) (cdMat x.val x.inv) f = 0 := by
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  letI : Algebra (ZMod p) E := ZMod.algebra E p
  have hcastB : algebraMap (ZMod p) B = ZMod.castHom (dvd_refl p) B := rfl
  have hcastE : algebraMap (ZMod p) E = ZMod.castHom (dvd_refl p) E := rfl
  let S0 : Set (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) :=
    (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S) ∪ matrixUnitEqs (ZMod p) n
  let I0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)) := Ideal.span S0
  let JB : Ideal (MvPolynomial (Bool × Fin n × Fin n) B) :=
    I0.map (MvPolynomial.map (algebraMap (ZMod p) B))
  have hvan : MvPolynomial.map (algebraMap (ZMod p) B) f ∈
      MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B JB) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have ha' : ∀ q ∈ matrixUnitEqs B n, eval a q = 0 := by
      rintro _ ⟨i, j, rfl | rfl⟩
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B)
          ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0)))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨i, j, Or.inl rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, map_sub, map_sum, map_mul, hij] using h0
      · have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B)
          ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0)))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨i, j, Or.inr rfl⟩)))
        by_cases hij : i = j <;>
          simpa [aeval_eq_eval, map_sub, map_sum, map_mul, hij] using h0
    obtain ⟨g, rfl⟩ := mem_zeroLocus_matrixUnitEqs ha'
    have hgG : g ∈ G := (hS g).mpr fun q hq => by
      have h0 := ha (MvPolynomial.map (algebraMap (ZMod p) B)
        (MvPolynomial.map (Int.castRingHom (ZMod p)) q))
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩)))
      rw [aeval_eq_eval, MvPolynomial.map_map,
        RingHom.ext_int ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (Int.castRingHom B),
        eval_map] at h0
      exact h0
    rw [aeval_eq_eval, eval_map, hcastB]
    exact hf g hgG
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨m, hm⟩ := hvan
  have hfm : f ^ m ∈ I0 := retract_ideal_map (L := ZMod p) (B := B) (by rwa [map_pow])
  have hev0 : ∀ q ∈ I0, eval₂ (algebraMap (ZMod p) E) (cdMat x.val x.inv) q = 0 := fun q hq => by
    let φ := eval₂Hom (algebraMap (ZMod p) E) (cdMat x.val x.inv)
    change φ q = 0
    refine Submodule.span_induction ?_ φ.map_zero
      (fun a b _ _ ha hb => by rw [φ.map_add, ha, hb, add_zero])
      (fun c a _ ha => by change φ (c * a) = 0; rw [φ.map_mul, ha, mul_zero]) hq
    rintro _ (⟨s, hs, rfl⟩ | hu)
    · change eval₂ _ _ _ = 0
      rw [eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p)))
        (Int.castRingHom E)]
      exact hx s hs
    · rcases hu with ⟨i, j, rfl | rfl⟩
      · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) x.val_inv
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        by_cases hij : i = j <;>
          simpa [φ, cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
      · have h := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) x.inv_val
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        by_cases hij : i = j <;>
          simpa [φ, cdMat, map_sub, map_sum, map_mul, eval₂_X, hij] using sub_eq_zero.mpr h
  have hp0 := hev0 (f ^ m) hfm
  rw [show eval₂ (algebraMap (ZMod p) E) (cdMat x.val x.inv) (f ^ m) =
      (eval₂ (algebraMap (ZMod p) E) (cdMat x.val x.inv) f) ^ m from
    map_pow (eval₂Hom (algebraMap (ZMod p) E) (cdMat x.val x.inv)) f m, hcastE] at hp0
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hp0
  · exact (pow_eq_zero_iff hm0).mp hp0

end IntEqs

section GaloisDescent

lemma galois_descent_ideal {F L σ : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (J : Ideal (MvPolynomial σ L))
    (hJ : ∀ (g : L ≃ₐ[F] L), ∀ f ∈ J, MvPolynomial.map g.toRingHom f ∈ J) :
    let I : Ideal (MvPolynomial σ F) := J.comap (MvPolynomial.map (algebraMap F L))
    I.map (MvPolynomial.map (algebraMap F L)) = J := by
  classical
  intro I
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
  · let Q := MvPolynomial σ F ⧸ I
    let b := Module.Basis.ofVectorSpace F Q
    choose liftB hliftB using fun i => Ideal.Quotient.mk_surjective (b i)
    let I' : Ideal (MvPolynomial σ L) := I.map (MvPolynomial.map (algebraMap F L))
    have hI'_le : I' ≤ J := Ideal.map_le_iff_le_comap.mpr le_rfl
    have hspan_mod : ∀ f : MvPolynomial σ L,
        ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex F Q)) (c : _ → L),
          f - ∑ i ∈ s, MvPolynomial.C (c i) * MvPolynomial.map (algebraMap F L) (liftB i) ∈ I' := by
      intro f
      induction f using MvPolynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨sp, cp, hpp⟩ := hp
        obtain ⟨sq, cq, hqq⟩ := hq
        refine ⟨sp ∪ sq, fun i => (if i ∈ sp then cp i else 0) + (if i ∈ sq then cq i else 0), ?_⟩
        have hsum : ∑ i ∈ sp ∪ sq, C ((if i ∈ sp then cp i else 0) + (if i ∈ sq then cq i else 0)) *
              map (algebraMap F L) (liftB i) =
            (∑ i ∈ sp, C (cp i) * map (algebraMap F L) (liftB i)) +
            (∑ i ∈ sq, C (cq i) * map (algebraMap F L) (liftB i)) := by
          simp_rw [map_add, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
        rw [hsum, show (p + q) - ((∑ i ∈ sp, C (cp i) * map (algebraMap F L) (liftB i)) +
          ∑ i ∈ sq, C (cq i) * map (algebraMap F L) (liftB i)) =
          (p - ∑ i ∈ sp, C (cp i) * map (algebraMap F L) (liftB i)) +
          (q - ∑ i ∈ sq, C (cq i) * map (algebraMap F L) (liftB i)) by ring]
        exact I'.add_mem hpp hqq
      | monomial α c =>
        let r := b.repr (Ideal.Quotient.mk I (monomial α (1 : F)))
        have hq : Ideal.Quotient.mk I (monomial α (1 : F) - ∑ i ∈ r.support, (r i) • liftB i) = 0 := by
          rw [map_sub, map_sum]
          have h1 : ∀ i, Ideal.Quotient.mk I ((r i) • liftB i) = (r i) • b i := fun i => by
            change Ideal.Quotient.mkₐ F I ((r i) • liftB i) = _
            rw [map_smul]; exact congrArg ((r i) • ·) (hliftB i)
          simp_rw [h1]
          exact sub_eq_zero.mpr (b.linearCombination_repr _).symm
        have hm : monomial α (1 : F) - ∑ i ∈ r.support, (r i) • liftB i ∈ I :=
          Ideal.Quotient.eq_zero_iff_mem.mp hq
        refine ⟨r.support, fun i => c * algebraMap F L (r i), ?_⟩
        have h1 : monomial α c - ∑ i ∈ r.support, C (c * algebraMap F L (r i)) *
              map (algebraMap F L) (liftB i) =
            C c * map (algebraMap F L) (monomial α (1 : F) - ∑ i ∈ r.support, (r i) • liftB i) := by
          rw [map_sub, map_sum, mul_sub, Finset.mul_sum]
          congr 1
          · rw [map_monomial, map_one, C_mul_monomial, mul_one]
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (r i) • liftB i = C (r i) * liftB i from (smul_eq_C_mul _ _),
              map_mul (map (algebraMap F L)),
              show map (algebraMap F L) (C (r i)) = C (algebraMap F L (r i)) from MvPolynomial.map_C _ _,
              ← mul_assoc, map_mul]
        rw [h1]
        exact I'.mul_mem_left _ (Ideal.mem_map_of_mem _ hm)
    have hmin : ∀ (k : ℕ) (s : Finset (Module.Basis.ofVectorSpaceIndex F Q)) (c : _ → L),
        s.card = k →
        (∑ i ∈ s, C (c i) * map (algebraMap F L) (liftB i)) ∈ J →
        ∀ i ∈ s, c i = 0 := by
      intro k
      induction k with
      | zero => intro s _ hs _ i hi; rw [Finset.card_eq_zero.mp hs] at hi; exact absurd hi (Finset.notMem_empty i)
      | succ k ih =>
        intro s c hs hsum i hi
        by_contra hci
        let s' := s.erase i
        let c' : _ → L := fun j => (c i)⁻¹ * c j
        have hsum' : (∑ j ∈ s, C (c' j) * map (algebraMap F L) (liftB j)) ∈ J := by
          have := J.mul_mem_left (C (c i)⁻¹) hsum
          rw [Finset.mul_sum] at this
          simpa [c', mul_assoc] using this
        have hfix : ∀ (g : L ≃ₐ[F] L), ∀ j ∈ s, g (c' j) = c' j := fun g j hj => by
          have hg := hJ g _ hsum'
          rw [map_sum] at hg
          have hsub : (∑ l ∈ s, C (g (c' l) - c' l) * map (algebraMap F L) (liftB l)) ∈ J := by
            have hd := J.sub_mem hg hsum'
            rw [← Finset.sum_sub_distrib] at hd
            have hEq : ∑ l ∈ s, (map g.toRingHom (C (c' l) * map (algebraMap F L) (liftB l)) -
                C (c' l) * map (algebraMap F L) (liftB l)) =
              ∑ l ∈ s, C (g (c' l) - c' l) * map (algebraMap F L) (liftB l) :=
              Finset.sum_congr rfl fun l _ => by
                rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_map,
                  show g.toRingHom.comp (algebraMap F L) = algebraMap F L from
                    RingHom.ext fun a => g.commutes a, map_sub, sub_mul]
                rfl
            exact hEq ▸ hd
          have hsub' : (∑ l ∈ s', C (g (c' l) - c' l) * map (algebraMap F L) (liftB l)) ∈ J := by
            have hEq : ∑ l ∈ s, C (g (c' l) - c' l) * map (algebraMap F L) (liftB l) =
                ∑ l ∈ s', C (g (c' l) - c' l) * map (algebraMap F L) (liftB l) := by
              rw [← Finset.add_sum_erase s _ hi]
              have hz : C (g (c' i) - c' i) * map (algebraMap F L) (liftB i) = 0 := by
                have hc1 : c' i = 1 := inv_mul_cancel₀ hci
                simp [hc1]
              rw [hz, zero_add]
            exact hEq ▸ hsub
          by_cases hji : j = i
          · subst hji; simp [c', inv_mul_cancel₀ hci]
          · have hjs' : j ∈ s' := Finset.mem_erase.mpr ⟨hji, hj⟩
            have h0 := ih s' (fun l => g (c' l) - c' l) (by rw [Finset.card_erase_of_mem hi, hs]; rfl) hsub' j hjs'
            exact sub_eq_zero.mp h0
        have hinF : ∀ j ∈ s, ∃ a : F, algebraMap F L a = c' j := fun j hj => by
          have hmem : c' j ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) :=
            fun ⟨g, _⟩ => hfix g j hj
          rw [IsGalois.fixedField_top] at hmem
          exact hmem
        choose a ha using fun j : s => hinF j.val j.property
        have hmemI : (∑ j : s, (a j) • liftB j.val) ∈ I := by
          change map (algebraMap F L) (∑ j : s, (a j) • liftB j.val) ∈ J
          rw [map_sum]
          have hEq : ∑ j : s, map (algebraMap F L) ((a j) • liftB j.val) =
              ∑ j ∈ s, C (c' j) * map (algebraMap F L) (liftB j) := by
            rw [← Finset.sum_attach s]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_eq_C_mul, map_mul, MvPolynomial.map_C, ha j]
          exact hEq.symm ▸ hsum'
        have hq0 : ∑ j : s, (a j) • b j.val = 0 := by
          have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmemI
          rw [map_sum] at h
          have hEq : ∑ j : s, (a j) • b j.val =
              ∑ j : s, Ideal.Quotient.mk I ((a j) • liftB j.val) :=
            Finset.sum_congr rfl fun j _ => by
              change (a j) • b j.val = Ideal.Quotient.mkₐ F I ((a j) • liftB j.val)
              rw [map_smul]; exact congrArg ((a j) • ·) (hliftB j.val).symm
          exact hEq.trans h
        have hli := b.linearIndependent.comp (fun j : s => j.val) Subtype.val_injective
        have ha0 : a ⟨i, hi⟩ = 0 := Fintype.linearIndependent_iff.mp hli a hq0 ⟨i, hi⟩
        have h1 : (1 : L) = c' i := (inv_mul_cancel₀ hci).symm
        rw [← ha ⟨i, hi⟩, ha0, map_zero] at h1
        exact one_ne_zero h1
    intro f hf
    obtain ⟨s, c, hdiff⟩ := hspan_mod f
    have hsumJ : (∑ i ∈ s, C (c i) * map (algebraMap F L) (liftB i)) ∈ J := by
      have := J.sub_mem hf (hI'_le hdiff)
      simpa using this
    have hc0 : ∀ i ∈ s, c i = 0 := hmin s.card s c rfl hsumJ
    have h0 : ∑ i ∈ s, C (c i) * map (algebraMap F L) (liftB i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hc0 i hi]
    rw [h0, sub_zero] at hdiff
    exact hdiff

lemma galois_descent_basis {F L V : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    [AddCommGroup V] [Module L V] [Module F V] [IsScalarTower F L V]
    [FiniteDimensional L V]
    (ρ : (L ≃ₐ[F] L) →* (V ≃ₗ[F] V))
    (hsemi : ∀ (g : L ≃ₐ[F] L) (c : L) (v : V), ρ g (c • v) = (g c) • ρ g v) :
    let VF : Submodule F V :=
      { carrier := {v : V | ∀ g, ρ g v = v}, add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
        zero_mem' := fun g => map_zero _
        smul_mem' := fun c v hv g => by
          calc ρ g (c • v)
              = ρ g (algebraMap F L c • v) := by rw [IsScalarTower.algebraMap_smul]
            _ = g (algebraMap F L c) • ρ g v := hsemi g _ v
            _ = algebraMap F L c • v := by rw [g.commutes, hv g]
            _ = c • v := IsScalarTower.algebraMap_smul L c v }
    ∃ (d : ℕ) (e : Fin d → V), (∀ i, e i ∈ VF) ∧
      LinearIndependent L e ∧ Submodule.span L (Set.range e) = ⊤ ∧ d = Module.finrank L V := by
  classical
  intro VF
  let G := L ≃ₐ[F] L
  haveI : Fintype G := Fintype.ofFinite G
  have htr_mem : ∀ v : V, (∑ g : G, ρ g v) ∈ VF := fun v h => by
    rw [map_sum]
    have : ∑ g : G, ρ h (ρ g v) = ∑ g : G, ρ (h * g) v :=
      Finset.sum_congr rfl fun g _ => by rw [map_mul]; rfl
    rw [this]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  have hspan : Submodule.span L (VF : Set V) = ⊤ := by
    apply eq_top_iff.mpr
    by_contra hne
    obtain ⟨v0, _, hv0⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (le_top : Submodule.span L (VF : Set V) ≤ ⊤) (fun h => hne h.ge))
    let W := Submodule.span L (VF : Set V)
    let q : V →ₗ[L] (V ⧸ W) := W.mkQ
    let bW := Module.Basis.ofVectorSpace L (V ⧸ W)
    have hex : ∃ i, bW.repr (q v0) i ≠ 0 := by
      by_contra! hall
      have h0 : q v0 = 0 := by
        rw [← bW.linearCombination_repr (q v0)]
        have : bW.repr (q v0) = 0 := Finsupp.ext hall
        rw [this, map_zero]
      exact hv0 ((Submodule.Quotient.mk_eq_zero W).mp h0)
    obtain ⟨i0, hi0⟩ := hex
    let φ : V →ₗ[L] L := (bW.coord i0).comp q
    have hφ : φ v0 ≠ 0 := hi0
    have hφW : ∀ w ∈ VF, φ w = 0 := fun w hw => by
      change (bW.coord i0) (q w) = 0
      rw [show q w = 0 from (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span hw), map_zero]
    have hzero : ∀ c : L, ∑ g : G, g c * φ (ρ g v0) = 0 := fun c => by
      have hm := htr_mem (c • v0)
      have h0 := hφW _ hm
      rw [map_sum] at h0
      refine (Eq.trans ?_ h0)
      exact Finset.sum_congr rfl fun g _ => by rw [hsemi, map_smul, smul_eq_mul]
    have hli : LinearIndependent L (fun g : G => (g : L → L)) := by
      have h1 := linearIndependent_monoidHom L L
      exact h1.comp (fun g : G => (g : L →* L)) fun g h e =>
        AlgEquiv.ext fun x => DFunLike.congr_fun e x
    have hrel : φ (ρ 1 v0) = 0 := by
      have hsum_zero : ∑ g : G, φ (ρ g v0) • (fun x : L => g x) = 0 :=
        funext fun c => by simpa [mul_comm] using hzero c
      exact Fintype.linearIndependent_iff.mp hli (fun g => φ (ρ g v0)) hsum_zero 1
    exact hφ (by simpa using hrel)
  have hind_lift : ∀ (k : ℕ) (v : Fin k → V), (∀ i, v i ∈ VF) →
      LinearIndependent F v → LinearIndependent L v := by
    intro k v hv hli
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    by_contra hci
    have hmin : ∀ (m : ℕ) (s : Finset (Fin k)) (c : Fin k → L),
        s.card = m → (∑ j ∈ s, c j • v j) = 0 → ∀ j ∈ s, c j = 0 := by
      intro m
      induction m with
      | zero => intro s _ hs _ j hj; rw [Finset.card_eq_zero.mp hs] at hj; exact absurd hj (Finset.notMem_empty j)
      | succ m ih =>
        intro s c hs hsum j hj
        by_contra hcj
        let s' := s.erase j
        let c' : Fin k → L := fun l => (c j)⁻¹ * c l
        have hsum' : ∑ l ∈ s, c' l • v l = 0 := by
          have := congrArg ((c j)⁻¹ • ·) hsum
          rw [smul_zero, Finset.smul_sum] at this
          simpa [c', smul_smul] using this
        have hfix : ∀ (g : G), ∀ l ∈ s, g (c' l) = c' l := fun g l hl => by
          have hg := congrArg (ρ g) hsum'
          rw [map_zero, map_sum] at hg
          have hsub : ∑ u ∈ s, (g (c' u) - c' u) • v u = 0 := by
            have hd := sub_eq_zero.mpr (hg.trans hsum'.symm)
            rw [← Finset.sum_sub_distrib] at hd
            convert hd using 1
            exact Finset.sum_congr rfl fun u _ => by rw [hsemi, hv u g, sub_smul]
          have hsub' : ∑ u ∈ s', (g (c' u) - c' u) • v u = 0 := by
            rw [← Finset.add_sum_erase s _ hj] at hsub
            simpa [c', inv_mul_cancel₀ hcj] using hsub
          by_cases hlj : l = j
          · subst hlj; simp [c', inv_mul_cancel₀ hcj]
          · exact sub_eq_zero.mp (ih s' (fun u => g (c' u) - c' u)
              (by rw [Finset.card_erase_of_mem hj, hs]; rfl) hsub' l (Finset.mem_erase.mpr ⟨hlj, hl⟩))
        have hinF : ∀ l : s, ∃ a : F, algebraMap F L a = c' l.val := fun l => by
          have hmem : c' l.val ∈ IntermediateField.fixedField (⊤ : Subgroup G) :=
            fun ⟨g, _⟩ => hfix g l.val l.property
          rw [IsGalois.fixedField_top] at hmem
          exact hmem
        choose a ha using hinF
        have hsumF : ∑ l : Fin k, (if h : l ∈ s then a ⟨l, h⟩ else 0) • v l = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · have hEq : ∑ l ∈ s, (if h : l ∈ s then a ⟨l, h⟩ else 0) • v l =
                ∑ l ∈ s, c' l • v l :=
              Finset.sum_congr rfl fun l hl => by
                rw [dif_pos hl, ← IsScalarTower.algebraMap_smul L (a ⟨l, hl⟩) (v l), ha ⟨l, hl⟩]
            exact hEq.trans hsum'
          · intro l _ hl; simp [hl]
        have ha0 := Fintype.linearIndependent_iff.mp hli
          (fun l => if h : l ∈ s then a ⟨l, h⟩ else 0) hsumF j
        rw [dif_pos hj] at ha0
        have h1 : (1 : L) = c' j := (inv_mul_cancel₀ hcj).symm
        rw [← ha ⟨j, hj⟩, ha0, map_zero] at h1
        exact one_ne_zero h1
    exact hci (hmin k Finset.univ c (by simp) hsum i (Finset.mem_univ i))
  haveI : FiniteDimensional F V := Module.Finite.trans L V
  let bF := Module.Basis.ofVectorSpace F VF
  letI : Fintype (Module.Basis.ofVectorSpaceIndex F VF) := Fintype.ofFinite _
  let d := Module.finrank F VF
  let eF : Module.Basis.ofVectorSpaceIndex F VF ≃ Fin d :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bF).symm
  let e : Fin d → V := fun i => (bF (eF.symm i)).val
  have he_mem : ∀ i, e i ∈ VF := fun i => (bF (eF.symm i)).property
  have he_liF : LinearIndependent F e :=
    (bF.linearIndependent.map' VF.subtype VF.ker_subtype).comp eF.symm eF.symm.injective
  have he_liL : LinearIndependent L e := hind_lift d e he_mem he_liF
  have he_span : Submodule.span L (Set.range e) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan]
    refine Submodule.span_le.mpr fun w hw => ?_
    have hwm : (⟨w, hw⟩ : VF) ∈ Submodule.span F (Set.range bF) := by
      rw [bF.span_eq]; trivial
    have : ∀ x : VF, x ∈ Submodule.span F (Set.range bF) →
        x.val ∈ Submodule.span L (Set.range e) := fun x hx => by
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          rw [show (c • a).val = algebraMap F L c • a.val from (algebraMap_smul L c a.val).symm]
          exact Submodule.smul_mem _ _ ha) hx
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨eF i, by simp [e]⟩
    exact this ⟨w, hw⟩ hwm
  refine ⟨d, e, he_mem, he_liL, he_span, ?_⟩
  have hfr := Module.finrank_eq_card_basis (Module.Basis.mk he_liL (by rw [he_span]))
  simpa using hfr.symm

end GaloisDescent

end ICCDL
