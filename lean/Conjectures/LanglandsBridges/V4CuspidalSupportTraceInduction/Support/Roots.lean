import Mathlib
import Conjectures.LanglandsBridges.V4OnePlaceSiegelCover.Cocharacters
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- The restricted root interface used by V4InnerCenterCompactDegreeLattice.
   The signatures and pinning conventions follow V4RationalParabolicRadicalConjugacy.
   We supply the proofs directly from SatakeData and the triangular transfer theorem. -/
namespace RPar.Roots
noncomputable section
open LiuWeyl LiuWeyl.WN TcV
variable {k : Type} [Field k] {n r : ℕ} {D : Finset (TcV.X r × TcV.X r)}
def Shape (G : Subgroup (TcV.Mat n k)ˣ) (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r)) :=
    (∀ f h,TcV.van G (f*h) → TcV.van G f ∨ TcV.van G h) ∧
    (∀ g : (TcV.Mat n k)ˣ,(∀ f,TcV.van G f → MvPolynomial.eval (TcV.pt g.val g.inv) f=0) → g∈G) ∧
    (∀ N : Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥) ∧
    TcV.Span w ∧
    (∀ t : Fin r → kˣ, ∃ g∈G,g.val=TcV.T w t) ∧
    (∀ g∈G,(∀ t : Fin r → kˣ, Commute g.val (TcV.T w t)) → ∃ t,g.val=TcV.T w t) ∧
    (∀ a b : TcV.X r,(a,b) ∈ D ↔
      (a≠0 ∧ ∃ A,TcV.pin G w a A) ∧ TcV.pair a b = 2 ∧
        ∃ g∈G,∀ t : Fin r → kˣ,g.val * TcV.T w t * g.inv =
          TcV.T w (fun i=>t i / TcV.ev t a ^ b i))
variable {G : Subgroup (TcV.Mat n k)ˣ} {w : Fin n → TcV.X r}

lemma Shape.irr (h : Shape G w D) : WG.irred (pts G) :=
  SatakeData.model.irreducible (G:=G) (w:=w) (D:=D) h
lemma Shape.closed (h : Shape G w D) : WG.closed (pts G) :=
  SatakeData.model.isClosed (G:=G) (w:=w) (D:=D) h
lemma maxt (h : Shape G w D) : WG.maxT (pts G) :=
  SatakeData.model.maximal (G:=G) (w:=w) (D:=D) h
lemma torparam (h : Shape G w D) : WG.torusParam (pts G) :=
  SatakeData.model.param (G:=G) (w:=w) (D:=D) h
lemma recoverDeg {w : Fin n → TcV.X r} (_ : TcV.Span w) [Infinite k]
    {z : Fin n → ℤ} (hc : WY.co (pts G) z) (hm : Shape G w D) :
    ∃ b : TcV.X r, ∀ i, TcV.pair (w i) b = z i := by
  obtain ⟨b,hb⟩ := SatakeData.model.coordinates (G:=G) (w:=w) (D:=D) hm z hc
  exact ⟨b,congrFun hb⟩
lemma witness [IsAlgClosed k] (h : Shape G w D) {y : TcV.Mat n k}
    (hy : WG.lie (pts G) y) {i j} (hij : i ≠ j) (hne : y i j ≠ 0) :
    ∃ b, (w i - w j, b) ∈ D :=
  SatakeData.model.root_of_entry (G:=G) (w:=w) (D:=D) h hy hij hne
lemma pair_sub (x y z : X r) : pair (x-y) z = pair x z - pair y z :=
  SatakeData.pairing_sub x y z
def degree (w : Fin n → X r) (b : X r) : Fin n → ℤ := fun i => pair (w i) b
lemma Shape.co (h : Shape G w D) (b : X r) : WY.co (pts G) (degree w b) :=
  SatakeData.model.grade_co (G:=G) (w:=w) (D:=D) h b
lemma pinLie {a : X r} {y} (ht : pin G w a y) : WG.lie (pts G) y := by
  intro f hf
  have he := ht.2.2 _ ((van_up _).mpr hf)
  rw [up,MvPolynomial.eval₂_rename] at he
  simpa only [Function.comp_def,TcV.pt,↓reduceIte,mul_comm Polynomial.X] using he

lemma pinEntry {a : X r} {y} (ht : pin G w a y) :
    ∃ i j, y i j ≠ 0 ∧ w i - w j = a := by
  by_contra! he
  apply ht.1
  ext i j
  exact by_contra fun hn => he i j hn (ht.2.1 i j hn)

end
end RPar.Roots
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Center.
   The root and tangent-space arguments here use the common SatakeData interface. -/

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
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart2.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section SmoothCore

/-- Key 12-line lemma: if `S` is a Noetherian local `K`-algebra with maximal ideal `m`,
`I ≤ m ^ 2`, and `S ⧸ I` is formally smooth over `K`, then `I = ⊥`. -/
lemma smooth_eq_of_cotangent {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal S) (hI : I ≤ IsLocalRing.maximalIdeal S ^ 2)
    (hsm : Algebra.FormallySmooth K (S ⧸ I)) : I = ⊥ := by
  let m := IsLocalRing.maximalIdeal S
  have hle : ∀ k : ℕ, 2 ≤ k → I ≤ m ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hI
    | succ k hk ih =>
      let w : (S ⧸ m ^ (k + 1)) →ₐ[K] (S ⧸ m ^ k) :=
        Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hw : Function.Surjective w :=
        Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hnil : IsNilpotent (RingHom.ker w.toRingHom) := by
        refine ⟨2, le_bot_iff.mp ?_⟩
        rw [pow_two]
        refine Ideal.mul_le.mpr fun x hx y hy => ?_
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have ham : a ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hx
        have hbm : b ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hy
        rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + k)
          (by rw [pow_add]; exact Ideal.mul_mem_mul ham hbm)
      let g : (S ⧸ I) →ₐ[K] (S ⧸ m ^ k) := Ideal.Quotient.factorₐ K ih
      let φ : (S ⧸ I) →ₐ[K] (S ⧸ m ^ (k + 1)) :=
        Algebra.FormallySmooth.liftOfSurjective g w hw hnil
      let ψ : S →ₐ[K] (S ⧸ m ^ (k + 1)) := φ.comp (Ideal.Quotient.mkₐ K I)
      let π : S →ₐ[K] (S ⧸ m ^ (k + 1)) := Ideal.Quotient.mkₐ K (m ^ (k + 1))
      have hdiff : ∀ x : S, ψ x - π x ∈ RingHom.ker w.toRingHom := fun x => by
        change w (ψ x - π x) = 0
        rw [map_sub]
        have h1 : w (ψ x) = g (Ideal.Quotient.mk I x) :=
          Algebra.FormallySmooth.liftOfSurjective_apply g w hw hnil (Ideal.Quotient.mk I x)
        have h2 : w (π x) = g (Ideal.Quotient.mk I x) := rfl
        rw [h1, h2, sub_self]
      have hsq : ∀ a ∈ m, ∀ b ∈ m, ψ (a * b) = π (a * b) := fun a ha b hb => by
        have hda := hdiff a
        have hdb := hdiff b
        have hker : ∀ u ∈ RingHom.ker w.toRingHom, ∀ v ∈ RingHom.ker w.toRingHom, u * v = 0 := by
          intro u hu v hv
          have hpow : (RingHom.ker w.toRingHom) ^ 2 = ⊥ := by
            rw [pow_two]
            refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => ?_)
            obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective y
            have ha' : a' ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hx
            have hb' : b' ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hy
            rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.pow_le_pow_right (by omega : k + 1 ≤ k + k)
              (by rw [pow_add]; exact Ideal.mul_mem_mul ha' hb')
          exact Ideal.mem_bot.mp (hpow ▸ (pow_two (RingHom.ker w.toRingHom) ▸ Ideal.mul_mem_mul hu hv))
        have hmul_m : ∀ x ∈ m, ∀ u ∈ RingHom.ker w.toRingHom, π x * u = 0 := fun x hx u hu => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
          have hy : y ∈ m ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hu
          change Ideal.Quotient.mk (m ^ (k + 1)) (x * y) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
          exact Ideal.mul_mem_mul hx hy
        have h1 : ψ (a * b) - π (a * b) =
            (ψ a - π a) * (ψ b - π b) + π a * (ψ b - π b) + π b * (ψ a - π a) := by
          rw [map_mul, map_mul]; ring
        rw [hker _ hda _ hdb, hmul_m a ha _ hdb, hmul_m b hb _ hda, add_zero, add_zero] at h1
        exact sub_eq_zero.mp h1
      have hI_eq : ∀ f ∈ m ^ 2, ψ f = π f := fun f hf => by
        rw [pow_two] at hf
        refine Submodule.mul_induction_on hf (fun a ha b hb => hsq a ha b hb) ?_
        intro x y hx hy
        rw [map_add, map_add, hx, hy]
      intro f hf
      have he := hI_eq f (hI hf)
      have hz : ψ f = 0 := by
        change φ (Ideal.Quotient.mk I f) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
      rw [hz] at he
      exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  have hbot : ⨅ k : ℕ, m ^ k = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top'
  refine le_bot_iff.mp (hbot ▸ le_iInf fun k => ?_)
  by_cases hk : 2 ≤ k
  · exact hle k hk
  · exact (hle 2 le_rfl).trans (Ideal.pow_le_pow_right (by omega : k ≤ 2))

lemma openSmooth_domain (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ f : A, f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f) := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
  have : Algebra.EssFiniteType A (Localization.AtPrime (⊥ : Ideal A)) :=
    .of_isLocalization _ (⊥ : Ideal A).primeCompl
  have : Algebra.EssFiniteType K (Localization.AtPrime (⊥ : Ideal A)) := .comp K A _
  have : Algebra.IsSmoothAt K (⊥ : Ideal A) := Algebra.FormallySmooth.of_perfectField
  exact Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal A)

lemma homogeneous_smooth (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    (sep : ∀ f : A, f ≠ 0 → ∃ φ : A →ₐ[K] K, φ f ≠ 0)
    (tr : ∀ φ ψ : A →ₐ[K] K, ∃ e : A ≃ₐ[K] A, ∀ f, ψ (e f) = φ f) :
    Algebra.FormallySmooth K A := by
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, _⟩ := openSmooth_domain K A
  obtain ⟨φ, hφ⟩ := sep f hf
  rw [← Algebra.smoothLocus_eq_univ_iff]
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let a : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  obtain ⟨e, he⟩ := tr φ (a.comp (Ideal.Quotient.mkₐ K m))
  have eq := IsLocalization.algEquivOfAlgEquiv (Localization.Away f)
    (Localization.Away (e f)) e (Submonoid.map_powers e f)
  have hloc : Algebra.FormallySmooth K (Localization.Away (e f)) := .of_equiv eq
  exact (Algebra.basicOpen_subset_smoothLocus_iff (R := K) (f := e f)).mpr hloc (show e f ∉ p.asIdeal from fun h => by
    apply hφ
    rw [← he, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (le h), map_zero])

lemma group_formallySmooth_closed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (H : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
    (hC : ∀ x : (Matrix (Fin n) (Fin n) K)ˣ,
      (∀ f : MvPolynomial (Bool × Fin n × Fin n) K,
        (∀ g ∈ H, eval (cdMat g.val g.inv) f = 0) → eval (cdMat x.val x.inv) f = 0) → x ∈ H)
    (hI : ∀ f g : MvPolynomial (Bool × Fin n × Fin n) K,
      (∀ x ∈ H, eval (cdMat x.val x.inv) (f * g) = 0) →
      (∀ x ∈ H, eval (cdMat x.val x.inv) f = 0) ∨
      (∀ x ∈ H, eval (cdMat x.val x.inv) g = 0)) :
    let J := MvPolynomial.vanishingIdeal K (Set.range fun g : H => cdMat g.val.val g.val.inv)
    Algebra.FormallySmooth K (MvPolynomial (Bool × Fin n × Fin n) K ⧸ J) := by
  intro J
  let A := MvPolynomial (Bool × Fin n × Fin n) K ⧸ J
  have hmemJ : ∀ p, p ∈ J ↔ ∀ g ∈ H, eval (cdMat g.val g.inv) p = 0 := fun p => by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h g hg; simpa [aeval_eq_eval] using h _ ⟨⟨g, hg⟩, rfl⟩
    · rintro h _ ⟨g, rfl⟩; simpa [aeval_eq_eval] using h g.val g.property
  have hprime : J.IsPrime := by
    refine ⟨?_, fun {f g} hfg => ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Bool × Fin n × Fin n) K) ∈ J := htop ▸ Submodule.mem_top
      have := (hmemJ 1).mp h1 1 H.one_mem
      simp at this
    · exact (hI f g ((hmemJ (f * g)).mp hfg)).imp (hmemJ f).mpr (hmemJ g).mpr
  haveI : J.IsPrime := hprime
  haveI : IsDomain A := Ideal.Quotient.isDomain J
  haveI : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J)
    Ideal.Quotient.mk_surjective
  apply homogeneous_smooth K A
  · intro f hf
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    have hp : p ∉ J := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    rw [hmemJ] at hp; push_neg at hp
    obtain ⟨g, hgH, hg⟩ := hp
    refine ⟨Ideal.Quotient.liftₐ J (aeval (cdMat g.val g.inv)) fun q hq => by
      simpa [aeval_eq_eval] using (hmemJ q).mp hq g hgH, ?_⟩
    change aeval (cdMat g.val g.inv) p ≠ 0
    rwa [aeval_eq_eval]
  · intro φ ψ
    have toPt : ∀ α : A →ₐ[K] K, ∃ g : H,
        ∀ p : MvPolynomial (Bool × Fin n × Fin n) K,
          α (Ideal.Quotient.mk J p) = eval (cdMat g.val.val g.val.inv) p := by
      intro α
      let a : Bool × Fin n × Fin n → K := fun z => α (Ideal.Quotient.mk J (X z))
      have hev : ∀ p, α (Ideal.Quotient.mk J p) = eval a p := fun p => by
        have h : α.comp (Ideal.Quotient.mkₐ K J) = aeval a :=
          MvPolynomial.algHom_ext fun z => by
            change α (Ideal.Quotient.mk J (X z)) = aeval a (X z)
            rw [aeval_X]
        have h1 := AlgHom.congr_fun h p
        change α (Ideal.Quotient.mk J p) = aeval a p at h1
        rwa [aeval_eq_eval] at h1
      have hu : ∀ p ∈ matrixUnitEqs K n, eval a p = 0 := fun p hp => by
        have hm : p ∈ J := (hmemJ p).mpr fun g _ => eval_matrixUnitEqs g hp
        rw [← hev, Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
      obtain ⟨x, hx⟩ := mem_zeroLocus_matrixUnitEqs hu
      have hxH : x ∈ H := hC x fun p hp => by
        rw [hx, ← hev, Ideal.Quotient.eq_zero_iff_mem.mpr ((hmemJ p).mpr hp), map_zero]
      exact ⟨⟨x, hxH⟩, fun p => by rw [hev, ← hx]⟩
    obtain ⟨g1, hg1⟩ := toPt φ
    obtain ⟨g2, hg2⟩ := toPt ψ
    let c := g1.val * g2.val⁻¹
    have hcH : c ∈ H := H.mul_mem g1.property (H.inv_mem g2.property)
    let mulVars : (M : (Matrix (Fin n) (Fin n) K)ˣ) →
        Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) K := fun M z =>
      match z with
      | (true, i, j) => ∑ k : Fin n, C (M.val i k) * X (true, k, j)
      | (false, i, j) => ∑ k : Fin n, X (false, i, k) * C (M.inv k j)
    have hmul_ev : ∀ (M x : (Matrix (Fin n) (Fin n) K)ˣ) (p : MvPolynomial (Bool × Fin n × Fin n) K),
        eval (cdMat x.val x.inv) (bind₁ (mulVars M) p) =
        eval (cdMat (M * x).val (M * x).inv) p := fun M x p => by
      change aeval (cdMat x.val x.inv) (bind₁ (mulVars M) p) = aeval (cdMat (M * x).val (M * x).inv) p
      rw [aeval_bind₁]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun ⟨b, i, j⟩ => ?_) p
      cases b
      · have hinv : (M * x).inv = x.inv * M.inv := congrArg Units.val (mul_inv_rev M x)
        simp [mulVars, cdMat, hinv, Matrix.mul_apply, map_sum, map_mul]
      · simp [mulVars, cdMat, Matrix.mul_apply, map_sum, map_mul]
    have hcomp : ∀ (M1 M2 : (Matrix (Fin n) (Fin n) K)ˣ) (p : MvPolynomial (Bool × Fin n × Fin n) K),
        bind₁ (mulVars M1) (bind₁ (mulVars M2) p) = bind₁ (mulVars (M2 * M1)) p := fun M1 M2 p => by
      rw [bind₁_bind₁]
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun ⟨b, i, j⟩ => ?_) p
      cases b
      · have hinv : (M2 * M1).inv = M1.inv * M2.inv := congrArg Units.val (mul_inv_rev M2 M1)
        simp only [bind₁_X_right, mulVars, map_sum, map_mul, bind₁_C_right, hinv, Matrix.mul_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      · simp only [bind₁_X_right, mulVars, map_sum, map_mul, bind₁_C_right, Units.val_mul,
          Matrix.mul_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    have h1 : ∀ p, bind₁ (mulVars (1 : (Matrix (Fin n) (Fin n) K)ˣ)) p = p := fun p => by
      have : mulVars (1 : (Matrix (Fin n) (Fin n) K)ˣ) = X := funext fun ⟨b, i, j⟩ => by
        cases b
        · dsimp [mulVars]
          rw [Finset.sum_eq_single j]
          · simp [Matrix.one_apply]
          · intro k _ hk; simp [Matrix.one_apply_ne hk]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        · dsimp [mulVars]
          rw [Finset.sum_eq_single i]
          · simp [Matrix.one_apply]
          · intro k _ hk; simp [Matrix.one_apply_ne (Ne.symm hk)]
          · intro hc; exact absurd (Finset.mem_univ i) hc
      rw [this]
      exact AlgHom.congr_fun bind₁_X_left p
    let mkEnd : (M : H) → A →ₐ[K] A := fun M =>
      Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ K J).comp (aeval (mulVars M.val))) fun p hp => by
        change Ideal.Quotient.mk J (bind₁ (mulVars M.val) p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hmemJ]
        intro x hx
        rw [hmul_ev]
        exact (hmemJ p).mp hp (M.val * x) (H.mul_mem M.property hx)
    let e : A ≃ₐ[K] A :=
      AlgEquiv.ofAlgHom (mkEnd ⟨c, hcH⟩) (mkEnd ⟨c⁻¹, H.inv_mem hcH⟩)
        (AlgHom.ext fun x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk J (bind₁ (mulVars c) (bind₁ (mulVars c⁻¹) p)) = _
          rw [hcomp, inv_mul_cancel, h1]; rfl)
        (AlgHom.ext fun x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk J (bind₁ (mulVars c⁻¹) (bind₁ (mulVars c) p)) = _
          rw [hcomp, mul_inv_cancel, h1]; rfl)
    refine ⟨e, fun x => ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ψ (Ideal.Quotient.mk J (bind₁ (mulVars c) p)) = φ (Ideal.Quotient.mk J p)
    rw [hg2, hmul_ev, show c * g2.val = g1.val by dsimp [c]; group, ← hg1]

end SmoothCore

section BlockDet

lemma block_submatrix_mul {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n))
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, i ∈ S → j ∉ S → A i j = 0) :
    (A * B).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
      A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) *
      B.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_attach S]
    rfl
  · intro k _ hk; rw [hA i.val k i.property hk, zero_mul]

lemma blockDet_perm_conj {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) (hS : ∀ i, τ i ∈ S ↔ i ∈ S)
    (A : Matrix (Fin n) (Fin n) R) :
    ((Matrix.of fun i j => A (τ⁻¹ i) (τ⁻¹ j)).submatrix (Subtype.val : S → Fin n) Subtype.val).det =
      (A.submatrix (Subtype.val : S → Fin n) Subtype.val).det := by
  let e : S ≃ S :=
    { toFun := fun i => ⟨τ⁻¹ i.val, (hS _).mp (by simpa using i.property)⟩
      invFun := fun i => ⟨τ i.val, (hS _).mpr i.property⟩
      left_inv := fun i => Subtype.ext (by simp)
      right_inv := fun i => Subtype.ext (by simp) }
  change ((A.submatrix Subtype.val Subtype.val).submatrix e e).det = _
  exact Matrix.det_reindex_self e.symm (A.submatrix Subtype.val Subtype.val)

end BlockDet

section LieAndCenter

lemma lie_of_deep {K : Type} [Field K] [Infinite K] {n : ℕ}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    {e : Fin n → ℤ} (hco : ∀ c : Kˣ, ∃ g ∈ G, g.val = Matrix.diagonal fun i => (c ^ e i).val)
    {x : (Matrix (Fin n) (Fin n) K)ˣ} (hx : x ∈ G)
    {m : ℤ} (hm : 0 < m)
    (hd : ∀ i j, e i - e j < m → x.val i j = (1 : Matrix (Fin n) (Fin n) K) i j) :
    let L : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => if e i - e j = m then x.val i j else 0
    ∀ f : MvPolynomial (Bool × Fin n × Fin n) K,
      (∀ g ∈ G, eval (cdMat g.val g.inv) f = 0) →
      (MvPolynomial.eval₂ (Polynomial.C : K →+* Polynomial K)
        (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
          Polynomial.X * Polynomial.C (cdMat L (-L) z)) f).coeff 1 = 0 := by
  intro L f hf
  let mN := m.toNat
  have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg hm.le
  let curve : K → Matrix (Fin n) (Fin n) K := fun a =>
    Matrix.of fun i j =>
      if i = j then 1
      else if e i - e j < m then 0
      else x.val i j * a ^ (e i - e j).toNat
  have hcurve_eq : ∀ a : Kˣ,
      curve a.val = (Matrix.diagonal fun i => (a ^ e i).val) * x.val *
        (Matrix.diagonal fun i => (a ^ (-e i)).val) := fun a => by
    ext i j
    simp only [curve, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij
      have h1 : x.val i i = 1 := by
        have := hd i i (by omega)
        simpa [Matrix.one_apply] using this
      rw [if_pos rfl, h1, mul_one, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one]
    · rw [if_neg hij]
      by_cases hlt : e i - e j < m
      · rw [if_pos hlt]
        have := hd i j hlt
        rw [Matrix.one_apply_ne hij] at this
        simp [this]
      · rw [if_neg hlt]
        have hnn : 0 ≤ e i - e j := by omega
        have hp : ((a ^ e i).val) * x.val i j * ((a ^ (-e j)).val) =
            x.val i j * ((a ^ (e i - e j)).val) := by
          rw [mul_comm _ (x.val i j), mul_assoc, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
        rw [hp, Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  -- Define polynomial curve X ↦ curve(X) and inverse curve(X)⁻¹ (unitriangular => det = 1!).
  let Pmat : Matrix (Fin n) (Fin n) (Polynomial K) := Matrix.of fun i j =>
    if i = j then 1
    else if e i - e j < m then 0
    else Polynomial.C (x.val i j) * Polynomial.X ^ (e i - e j).toNat
  let Pinv : Matrix (Fin n) (Fin n) (Polynomial K) := Matrix.of fun i j =>
    if i = j then 1
    else if e i - e j < m then 0
    else Polynomial.C (x.inv i j) * Polynomial.X ^ (e i - e j).toNat
  have hPinv_eq : ∀ a : Kˣ,
      (Polynomial.evalRingHom a.val).mapMatrix Pinv =
      (Matrix.diagonal fun i => (a ^ e i).val) * x.inv *
        (Matrix.diagonal fun i => (a ^ (-e i)).val) := fun a => by
    -- x.inv also has deep e m
    have hd_inv : ∀ i j, e i - e j < m → x.inv i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      have hi := RPar.deep.inv (w := e) (m := m) (x := x.val) (RPar.deep.of_entry fun i j h => hd i j h) hm
      have heq : x.val⁻¹ = x.inv := Matrix.inv_eq_right_inv x.val_inv
      rw [heq] at hi
      exact fun i j h => hi.entry h
    ext i j
    simp only [Pinv, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij
      have h1 : x.inv i i = 1 := by simpa [Matrix.one_apply] using hd_inv i i (by omega)
      rw [if_pos rfl, map_one, h1, mul_one, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one]
    · rw [if_neg hij]
      by_cases hlt : e i - e j < m
      · rw [if_pos hlt]
        have := hd_inv i j hlt; rw [Matrix.one_apply_ne hij] at this
        simp [this]
      · rw [if_neg hlt]
        have hnn : 0 ≤ e i - e j := by omega
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        have hp : ((a ^ e i).val) * x.inv i j * ((a ^ (-e j)).val) =
            x.inv i j * ((a ^ (e i - e j)).val) := by
          rw [mul_comm _ (x.inv i j), mul_assoc, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
        rw [hp, Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg hnn]
  let q : Polynomial K := MvPolynomial.eval₂ Polynomial.C (cdMat Pmat Pinv) f
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun a ha => ?_
    let u : Kˣ := Units.mk0 a ha.2
    obtain ⟨g1, hg1, h1⟩ := hco u
    obtain ⟨g2, hg2, h2⟩ := hco u⁻¹
    have hprodG : g1 * x * g2 ∈ G := G.mul_mem (G.mul_mem hg1 hx) hg2
    have hev_val : (Polynomial.evalRingHom u.val).mapMatrix Pmat = (g1 * x * g2).val := by
      have hdg2 : g2.val = Matrix.diagonal fun i => (u ^ (-e i)).val := by
        rw [h2]; congr 1; funext i; simp [inv_zpow']
      rw [Units.val_mul, Units.val_mul, h1, hdg2, ← hcurve_eq u]
      ext i j; simp [Pmat, curve]
      split_ifs <;> simp
    have hev_inv : (Polynomial.evalRingHom u.val).mapMatrix Pinv = (g1 * x * g2).inv := by
      have hinv_u : (g1 * x * g2).inv = g2.inv * x.inv * g1.inv :=
        congrArg Units.val (show (g1 * x * g2)⁻¹ = g2⁻¹ * x⁻¹ * g1⁻¹ by group)
      have hdg1i : g1.inv = Matrix.diagonal fun i => (u ^ (-e i)).val := by
        have hmul : g1.val * Matrix.diagonal (fun i => (u ^ (-e i)).val) = 1 := by
          rw [h1, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [← Units.val_mul, ← zpow_add, mul_inv_cancel₀ (zpow_ne_zero _ u.ne_zero)]
          · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
        have := congrArg (g1.inv * ·) hmul
        simpa [← mul_assoc, g1.inv_val] using this.symm
      have hdg2i : g2.inv = Matrix.diagonal fun i => (u ^ e i).val := by
        have hdg2 : g2.val = Matrix.diagonal fun i => (u ^ (-e i)).val := by
          rw [h2]; congr 1; funext i; simp [inv_zpow']
        have hmul : g2.val * Matrix.diagonal (fun i => (u ^ e i).val) = 1 := by
          rw [hdg2, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [← Units.val_mul, ← zpow_add, inv_mul_cancel₀ (zpow_ne_zero _ u.ne_zero)]
          · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
        have := congrArg (g2.inv * ·) hmul
        simpa [← mul_assoc, g2.inv_val] using this.symm
      rw [hinv_u, hdg2i, hdg1i, ← hPinv_eq u]
    change q.eval u.val = 0
    have heq : q.eval u.val = eval (cdMat (g1 * x * g2).val (g1 * x * g2).inv) f := by
      change Polynomial.evalRingHom u.val (MvPolynomial.eval₂ Polynomial.C (cdMat Pmat Pinv) f) = _
      rw [MvPolynomial.eval₂_comp_left]
      have hc : (Polynomial.evalRingHom u.val).comp Polynomial.C = RingHom.id K :=
        RingHom.ext fun c => by simp
      rw [hc]
      have hmap : (Polynomial.evalRingHom u.val) ∘ cdMat Pmat Pinv =
          cdMat (g1 * x * g2).val (g1 * x * g2).inv := funext fun ⟨b, i, j⟩ => by
        cases b
        · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hev_inv
        · exact congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hev_val
      rw [hmap]; rfl
    rw [heq]; exact hf _ hprodG
  -- Compare coeff mN of q (0!) with coeff 1 of the linear curve along L!
  have hd_inv : ∀ i j, e i - e j < m → x.inv i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
    have hi := RPar.deep.inv (w := e) (m := m) (x := x.val) (RPar.deep.of_entry fun i j h => hd i j h) hm
    rw [Matrix.inv_eq_right_inv x.val_inv] at hi
    exact fun i j h => hi.entry h
  have hly_inv : ∀ i j, e i - e j = m → x.inv i j = -x.val i j := by
    have hi := RPar.deep.lyInv (w := e) (m := m) (x := x.val) (RPar.deep.of_entry fun i j h => hd i j h) hm
    rw [Matrix.inv_eq_right_inv x.val_inv] at hi
    intro i j he
    have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hi
    simpa [RPar.layer, he, Matrix.neg_apply] using this
  let φ : Polynomial K →+* Polynomial K := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ mN)
  have hmod : ∀ p : MvPolynomial (Bool × Fin n × Fin n) K,
      Polynomial.X ^ (mN + 1) ∣
        (MvPolynomial.eval₂ Polynomial.C (cdMat Pmat Pinv) p -
         MvPolynomial.eval₂ Polynomial.C
           (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
             Polynomial.X ^ mN * Polynomial.C (cdMat L (-L) z)) p) := by
    have hvar : ∀ z : Bool × Fin n × Fin n,
        Polynomial.X ^ (mN + 1) ∣
          (cdMat Pmat Pinv z -
            (Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
              Polynomial.X ^ mN * Polynomial.C (cdMat L (-L) z))) := fun ⟨b, i, j⟩ => by
      cases b
      · change Polynomial.X ^ (mN + 1) ∣ (Pinv i j -
          (Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) + Polynomial.X ^ mN * Polynomial.C (-L i j)))
        by_cases hij : i = j
        · subst hij
          have hL0 : L i i = 0 := by simp [L, show (0 : ℤ) ≠ m by omega]
          have hP : Pinv i i = 1 := by simp [Pinv]
          simp [hP, hL0]
        · by_cases hlt : e i - e j < m
          · have hL0 : L i j = 0 := by simp [L, hlt.ne]
            have hP : Pinv i j = 0 := by simp [Pinv, hij, hlt]
            simp [hP, hL0, Matrix.one_apply_ne hij]
          · by_cases heq : e i - e j = m
            · have hLeq : L i j = x.val i j := by simp [L, heq]
              have hto : (e i - e j).toNat = mN := by rw [heq]
              have hP : Pinv i j = Polynomial.C (-x.val i j) * Polynomial.X ^ mN := by
                change (if i = j then 1 else if e i - e j < m then 0
                  else Polynomial.C (x.inv i j) * Polynomial.X ^ (e i - e j).toNat) = _
                rw [if_neg hij, if_neg hlt, hly_inv i j heq, hto]
              rw [hP, hLeq, Matrix.one_apply_ne hij, map_zero, zero_add,
                mul_comm (Polynomial.X ^ mN), sub_self]
              exact dvd_zero _
            · have hge : mN + 1 ≤ (e i - e j).toNat := by omega
              have hL0 : L i j = 0 := by simp [L, heq]
              have hP : Pinv i j = Polynomial.C (x.inv i j) * Polynomial.X ^ (e i - e j).toNat := by
                simp [Pinv, hij, hlt]
              rw [hP, hL0, neg_zero, map_zero, mul_zero, add_zero, Matrix.one_apply_ne hij,
                map_zero, sub_zero]
              exact dvd_mul_of_dvd_right (pow_dvd_pow (Polynomial.X : Polynomial K) hge) _
      · change Polynomial.X ^ (mN + 1) ∣ (Pmat i j -
          (Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) i j) + Polynomial.X ^ mN * Polynomial.C (L i j)))
        by_cases hij : i = j
        · subst hij
          have hL0 : L i i = 0 := by simp [L, show (0 : ℤ) ≠ m by omega]
          have hP : Pmat i i = 1 := by simp [Pmat]
          simp [hP, hL0]
        · by_cases hlt : e i - e j < m
          · have hL0 : L i j = 0 := by simp [L, hlt.ne]
            have hP : Pmat i j = 0 := by simp [Pmat, hij, hlt]
            simp [hP, hL0, Matrix.one_apply_ne hij]
          · by_cases heq : e i - e j = m
            · have hLeq : L i j = x.val i j := by simp [L, heq]
              have hto : (e i - e j).toNat = mN := by rw [heq]
              have hP : Pmat i j = Polynomial.C (x.val i j) * Polynomial.X ^ mN := by
                simp [Pmat, hij, hlt, hto]
              rw [hP, hLeq, Matrix.one_apply_ne hij, map_zero, zero_add,
                mul_comm (Polynomial.X ^ mN), sub_self]
              exact dvd_zero _
            · have hge : mN + 1 ≤ (e i - e j).toNat := by omega
              have hL0 : L i j = 0 := by simp [L, heq]
              have hP : Pmat i j = Polynomial.C (x.val i j) * Polynomial.X ^ (e i - e j).toNat := by
                simp [Pmat, hij, hlt]
              rw [hP, hL0, map_zero, mul_zero, add_zero, Matrix.one_apply_ne hij,
                map_zero, sub_zero]
              exact dvd_mul_of_dvd_right (pow_dvd_pow (Polynomial.X : Polynomial K) hge) _
    intro p
    let ψ1 := eval₂Hom Polynomial.C (cdMat Pmat Pinv)
    let ψ2 := eval₂Hom Polynomial.C
      (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
        Polynomial.X ^ mN * Polynomial.C (cdMat L (-L) z))
    change Polynomial.X ^ (mN + 1) ∣ (ψ1 p - ψ2 p)
    induction p using MvPolynomial.induction_on with
    | C c => simp [ψ1, ψ2]
    | add a b ha hb => rw [ψ1.map_add, ψ2.map_add, add_sub_add_comm]; exact dvd_add ha hb
    | mul_X a z ha =>
      rw [ψ1.map_mul, ψ2.map_mul]
      have hz : Polynomial.X ^ (mN + 1) ∣ (ψ1 (X z) - ψ2 (X z)) := by
        simpa [ψ1, ψ2] using hvar z
      rw [show ψ1 a * ψ1 (X z) - ψ2 a * ψ2 (X z) =
        (ψ1 a - ψ2 a) * ψ1 (X z) + ψ2 a * (ψ1 (X z) - ψ2 (X z)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hz _)
  have hdvd : Polynomial.X ^ (mN + 1) ∣
      MvPolynomial.eval₂ Polynomial.C
        (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
          Polynomial.X ^ mN * Polynomial.C (cdMat L (-L) z)) f := by
    have h := hmod f
    change Polynomial.X ^ (mN + 1) ∣ (q - _) at h
    rw [hq0, zero_sub, dvd_neg] at h
    exact h
  have hcomp : MvPolynomial.eval₂ Polynomial.C
      (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
        Polynomial.X ^ mN * Polynomial.C (cdMat L (-L) z)) f =
      φ (MvPolynomial.eval₂ Polynomial.C
        (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
          Polynomial.X * Polynomial.C (cdMat L (-L) z)) f) := by
    rw [MvPolynomial.eval₂_comp_left]
    have hc : φ.comp Polynomial.C = Polynomial.C := RingHom.ext fun c => by simp [φ]
    rw [hc]
    congr 1; funext z
    simp [φ, map_add, map_mul]
  rw [hcomp] at hdvd
  let lin : Polynomial K := MvPolynomial.eval₂ Polynomial.C
    (fun z => Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 z) +
      Polynomial.X * Polynomial.C (cdMat L (-L) z)) f
  have hcoeff_mN : (φ lin).coeff mN = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, Polynomial.coeff_X_pow_mul']
    simp
  have hcoeff_eq : (φ lin).coeff mN = lin.coeff 1 := by
    have hmN_pos : 0 < mN := by omega
    conv_lhs => rw [Polynomial.as_sum_range' lin (lin.natDegree + 2) (by omega), map_sum]
    change (Polynomial.lcoeff K mN) (∑ i ∈ Finset.range (lin.natDegree + 2),
      φ (Polynomial.monomial i (lin.coeff i))) = _
    rw [map_sum]
    have hterm : ∀ i, (φ (Polynomial.monomial i (lin.coeff i))).coeff mN =
        if i = 1 then lin.coeff 1 else 0 := fun i => by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hφC : φ (Polynomial.C (lin.coeff i)) = Polynomial.C (lin.coeff i) := by simp [φ]
      have hφX : φ Polynomial.X = Polynomial.X ^ mN := by simp [φ]
      rw [hφC, hφX, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi : i = 1
      · subst hi; simp
      · rw [if_neg hi, if_neg (by
          intro he
          have := mul_left_cancel₀ hmN_pos.ne' (he.symm.trans (mul_one mN).symm)
          exact hi this), mul_zero]
    have hsum : ∑ i ∈ Finset.range (lin.natDegree + 2),
        (Polynomial.lcoeff K mN) (φ (Polynomial.monomial i (lin.coeff i))) =
        ∑ i ∈ Finset.range (lin.natDegree + 2), if i = 1 then lin.coeff 1 else 0 :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum, Finset.sum_ite_eq']
    simp [show 1 < lin.natDegree + 2 by omega]
  exact hcoeff_eq.symm.trans hcoeff_mN

end LieAndCenter

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart3.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial
open scoped Matrix

section BlockAndCenter

/-- Convert `cdMat` to `TcV.pt` (definitionally equal). -/
lemma cdMat_eq_pt {R : Type} {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) :
    cdMat a b = TcV.pt a b := by
  funext ⟨bl, i, j⟩; cases bl <;> rfl

/-- Pick a cocharacter `v : Fin r → ℤ` separating all distinct weights `w i ≠ w j`. -/
lemma exists_separating_coweight {n r : ℕ} (w : Fin n → TcV.X r) :
    ∃ v : TcV.X r, ∀ i j : Fin n,
      RPar.Roots.degree w v i = RPar.Roots.degree w v j ↔ w i = w j := by
  classical
  let M : ℤ := 1 + ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, |w i k - w j k|
  have hM_pos : 0 < M := by
    have hs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, |w i k - w j k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  let v : TcV.X r := fun k => M ^ k.val
  refine ⟨v, fun i j => ⟨fun heq => ?_, fun h => by rw [RPar.Roots.degree, RPar.Roots.degree, h]⟩⟩
  by_contra hne
  have hex : ∃ k : Fin r, w i k - w j k ≠ 0 := by
    by_contra! hall
    exact hne (funext fun k => sub_eq_zero.mp (hall k))
  let S : Finset (Fin r) := Finset.univ.filter fun k => w i k - w j k ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k0 := S.max' hS
  have hk0_ne : w i k0 - w j k0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hsum0 : ∑ k : Fin r, (w i k - w j k) * M ^ k.val = 0 := by
    have : TcV.pair (w i) v - TcV.pair (w j) v = 0 := sub_eq_zero.mpr heq
    simp only [TcV.pair, v, ← Finset.sum_sub_distrib, ← sub_mul] at this
    exact this
  have hsplit : (w i k0 - w j k0) * M ^ k0.val =
      -(∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val) := by
    have hsub : ∑ k : Fin r, (w i k - w j k) * M ^ k.val =
        (w i k0 - w j k0) * M ^ k0.val +
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val := by
      have h1 : ∀ k : Fin r, k ≠ k0 → ¬k < k0 → w i k - w j k = 0 := by
        intro k hk1 hk2
        by_contra hnz
        have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnz⟩)
        exact hk2 (lt_of_le_of_ne hle hk1)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      symm
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2.ne, Finset.mem_univ k⟩
      · intro k hk hnk
        have hk1 : k ≠ k0 := (Finset.mem_erase.mp hk).1
        have hk2 : ¬k < k0 := fun hlt => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        rw [h1 k hk1 hk2, zero_mul]
    linarith
  have hbd_each : ∀ k : Fin r, |w i k - w j k| < M := fun k => by
    have h1 : |w i k - w j k| ≤ ∑ l : Fin r, |w i l - w j l| :=
      Finset.single_le_sum (f := fun l : Fin r => |w i l - w j l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ l : Fin r, |w i l - w j l| ≤ ∑ j' : Fin n, ∑ l : Fin r, |w i l - w j' l| :=
      Finset.single_le_sum (f := fun j' : Fin n => ∑ l : Fin r, |w i l - w j' l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j' : Fin n, ∑ l : Fin r, |w i l - w j' l| ≤
        ∑ i' : Fin n, ∑ j' : Fin n, ∑ l : Fin r, |w i' l - w j' l| :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, ∑ l : Fin r, |w i' l - w j' l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (M - 1) * M ^ k = M ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hlt_pow : |∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0),
      (w i k - w j k) * M ^ k.val| < M ^ k0.val := by
    calc |∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (w i k - w j k) * M ^ k.val|
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), |(w i k - w j k) * M ^ k.val| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin r => k < k0), (M - 1) * M ^ k.val := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hM_pos.le _)]
          exact mul_le_mul_of_nonneg_right (by have := hbd_each k; omega) (pow_nonneg hM_pos.le _)
      _ ≤ ∑ l ∈ Finset.range k0.val, (M - 1) * M ^ l := by
          have hsub : (Finset.univ.filter (fun k : Fin r => k < k0)).image Fin.val ⊆ Finset.range k0.val := by
            intro l hl
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          rw [← Finset.sum_image (f := fun l => (M - 1) * M ^ l)
            (g := Fin.val) (fun a _ b _ h => Fin.ext h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by omega) (pow_nonneg hM_pos.le _)
      _ = M ^ k0.val - 1 := hgeom k0.val
      _ < M ^ k0.val := by omega
  have hge_pow : M ^ k0.val ≤ |(w i k0 - w j k0) * M ^ k0.val| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hM_pos.le _)]
    have h1 : 1 ≤ |w i k0 - w j k0| := Int.one_le_abs hk0_ne
    simpa using mul_le_mul_of_nonneg_right h1 (pow_nonneg hM_pos.le _)
  rw [hsplit, abs_neg] at hge_pow
  omega

/-- Over an algebraically closed field, any `x ∈ G` satisfying `deep c 1 x` commutes with
every central torus element `T w t` (`∀ d ∈ D, ev t d.1 = 1`). -/
lemma comm_of_deep {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    (hmd : RPar.Roots.Shape G w D)
    {c : Fin n → ℤ} (hco : ∀ a : Kˣ, ∃ g ∈ G, g.val = Matrix.diagonal fun i => (a ^ c i).val)
    {t : Fin r → Kˣ} (ht : ∀ d ∈ D, TcV.ev t d.1 = 1)
    {x : (Matrix (Fin n) (Fin n) K)ˣ} (hx : x ∈ G)
    (hd : RPar.deep c 1 x.val) : Commute x.val (TcV.T w t) := by
  classical
  obtain ⟨gT, hgT, heT⟩ := hmd.2.2.2.2.1 t
  have hgT_inv : gT.inv = Matrix.diagonal fun k => ((TcV.ev t (w k))⁻¹).val := by
    have hmul : gT.val * Matrix.diagonal (fun k => ((TcV.ev t (w k))⁻¹).val) = 1 := by
      rw [heT, TcV.T, Matrix.diagonal_mul_diagonal]
      ext a b; by_cases h : a = b
      · subst h; simp [mul_inv_cancel₀ (TcV.ev t (w a)).ne_zero]
      · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
    have := congrArg (gT.inv * ·) hmul
    simpa [← mul_assoc, gT.inv_val] using this.symm
  let x' : (Matrix (Fin n) (Fin n) K)ˣ := gT * x * gT⁻¹
  have hx'_val : ∀ i j, x'.val i j = ((TcV.ev t (w i - w j)).val) * x.val i j := fun i j => by
    change (gT.val * x.val * gT.inv) i j = _
    rw [heT, hgT_inv, TcV.T, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [mul_left_comm _ (x.val i j), ← Units.val_mul, mul_comm (x.val i j),
      show (TcV.ev t (w i)) * (TcV.ev t (w j))⁻¹ = TcV.ev t (w i - w j) by
        simp [TcV.ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib]]
  have heq : x'.val = x.val := by
    by_contra hne
    let bad : Finset (Fin n × Fin n) := Finset.univ.filter fun p => x'.val p.1 p.2 ≠ x.val p.1 p.2
    have hbad : bad.Nonempty := by
      by_contra hnb
      apply hne; ext i j
      by_contra hij
      exact hnb ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
    let vals : Finset ℤ := bad.image fun p => c p.1 - c p.2
    let m : ℤ := vals.min' (hbad.image _)
    obtain ⟨⟨i0, j0⟩, hmem, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hbad.image _))
    have hdiff_ne : x'.val i0 j0 ≠ x.val i0 j0 := (Finset.mem_filter.mp hmem).2
    have hm_pos : 0 < m := by
      by_contra hle
      push_neg at hle
      have h1 : x.val i0 j0 = (1 : Matrix (Fin n) (Fin n) K) i0 j0 :=
        hd.entry (show c i0 - c j0 < 1 by rw [hm_eq]; omega)
      rw [hx'_val, h1] at hdiff_ne
      by_cases hij : i0 = j0
      · subst hij; simp [TcV.ev] at hdiff_ne
      · simp [Matrix.one_apply_ne hij] at hdiff_ne
    have hlt_eq : ∀ i j, c i - c j < m → x'.val i j = x.val i j := fun i j hij => by
      by_contra hnd
      have hle : m ≤ c i - c j := Finset.min'_le vals _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, rfl⟩)
      omega
    let z : (Matrix (Fin n) (Fin n) K)ˣ := x' * x⁻¹
    have hzG : z ∈ G := G.mul_mem (G.mul_mem (G.mul_mem hgT hx) (G.inv_mem hgT)) (G.inv_mem hx)
    have hxinv_eq : x.inv = x.val⁻¹ := (Matrix.inv_eq_right_inv x.val_inv).symm
    have hdi : RPar.deep c 1 x.inv := hxinv_eq ▸ hd.inv (by norm_num)
    have hz_sub : z.val - 1 = (x'.val - x.val) * x.inv := by
      change x'.val * x.inv - 1 = _
      rw [sub_mul, x.val_inv]
    have hz_deep : ∀ i j, c i - c j < m → z.val i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
      intro i j hij
      rw [← sub_eq_zero]
      change (z.val - 1) i j = 0
      rw [hz_sub, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : c i - c k < m
      · rw [Matrix.sub_apply, hlt_eq i k h1, sub_self, zero_mul]
      · have h2 : c k - c j < 1 := by omega
        rw [hdi.entry h2]
        by_cases hkj : k = j
        · subst hkj; omega
        · rw [Matrix.one_apply_ne hkj, mul_zero]
    have hz_entry : z.val i0 j0 = x'.val i0 j0 - x.val i0 j0 := by
      have : (z.val - 1) i0 j0 = x'.val i0 j0 - x.val i0 j0 := by
        rw [hz_sub, Matrix.mul_apply]
        rw [Finset.sum_eq_single j0]
        · rw [Matrix.sub_apply, hdi.entry (by omega), Matrix.one_apply_eq, mul_one]
        · intro k _ hkj
          by_cases h1 : c i0 - c k < m
          · rw [Matrix.sub_apply, hlt_eq i0 k h1, sub_self, zero_mul]
          · rw [hdi.entry (by
                have : c i0 - c j0 = m := hm_eq
                omega),
              Matrix.one_apply_ne hkj, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ j0) hc
      have hne0 : i0 ≠ j0 := fun h => by subst h; simp at hm_eq; omega
      simpa [Matrix.sub_apply, Matrix.one_apply_ne hne0] using this
    let L : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => if c i - c j = m then z.val i j else 0
    have hL_lie : LiuWeyl.WG.lie (TcV.pts G) L := by
      intro f hf
      have hf' : ∀ g ∈ G, eval (cdMat g.val g.inv) (TcV.up f) = 0 := fun g hg => by
        rw [cdMat_eq_pt]
        exact (TcV.van_up f).mpr hf g hg
      have h0 := lie_of_deep hco hzG hm_pos hz_deep (TcV.up f) hf'
      rw [TcV.up, MvPolynomial.eval₂_rename] at h0
      have hfun : (fun z : Fin n × Fin n =>
          Polynomial.C (cdMat (1 : Matrix (Fin n) (Fin n) K) 1 (true, z.1, z.2)) +
          Polynomial.X * Polynomial.C (cdMat L (-L) (true, z.1, z.2))) =
        (fun z : Fin n × Fin n =>
          Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) z.1 z.2) +
          Polynomial.C (L z.1 z.2) * Polynomial.X) := funext fun ⟨a, b⟩ => by
        change Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) a b) +
          Polynomial.X * Polynomial.C (L a b) =
          Polynomial.C ((1 : Matrix (Fin n) (Fin n) K) a b) +
          Polynomial.C (L a b) * Polynomial.X
        rw [mul_comm Polynomial.X]
      exact (congrArg (fun g => (MvPolynomial.eval₂ Polynomial.C g f).coeff 1) hfun).symm.trans h0
    have hL_ne : L i0 j0 ≠ 0 := by
      have hm0 : c i0 - c j0 = m := hm_eq
      change (if c i0 - c j0 = m then z.val i0 j0 else 0) ≠ 0
      rw [if_pos hm0, hz_entry]
      exact sub_ne_zero.mpr hdiff_ne
    have hij0 : i0 ≠ j0 := fun h => by
      have hm0 : c i0 - c j0 = m := hm_eq
      subst h; simp at hm0; omega
    obtain ⟨b, hbD⟩ := RPar.Roots.witness hmd hL_lie hij0 hL_ne
    have hev1 : TcV.ev t (w i0 - w j0) = 1 := ht _ hbD
    apply hdiff_ne
    rw [hx'_val, hev1, Units.val_one, one_mul]
  have : gT.val * x.val = x.val * gT.val := by
    have h1 : gT.val * x.val * gT.inv = x.val := heq
    have h2 := congrArg (· * gT.val) h1
    simpa [mul_assoc, gT.inv_val] using h2
  rw [← heT]
  exact this.symm

/-- Exact characterization of the center of `G` over an algebraically closed field:
`g ∈ Z(G) ↔ ∃ t : Fin r → Kˣ, g.val.val = T w t ∧ ∀ d ∈ D, ev t d.1 = 1`. -/
lemma center_iff_torus {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) K)ˣ}
    (hmd : RPar.Roots.Shape G w D) (g : G) :
    g ∈ Subgroup.center G ↔ ∃ t : Fin r → Kˣ, g.val.val = TcV.T w t ∧ ∀ d ∈ D, TcV.ev t d.1 = 1 := by
  constructor
  · intro hg
    have hcomm : ∀ t : Fin r → Kˣ, Commute g.val.val (TcV.T w t) := fun t => by
      obtain ⟨h, hh, heh⟩ := hmd.2.2.2.2.1 t
      rw [← heh]
      have hc := Subgroup.mem_center_iff.mp hg ⟨h, hh⟩
      exact congrArg (fun u : G => u.val.val) hc.symm
    obtain ⟨t, ht⟩ := hmd.2.2.2.2.2.1 g.val g.property hcomm
    refine ⟨t, ht, fun d hd => ?_⟩
    obtain ⟨⟨hd_ne, A, hpin⟩, _, _⟩ := (hmd.2.2.2.2.2.2 d.1 d.2).mp hd
    obtain ⟨i, j, hA_ne, hwij⟩ := RPar.Roots.pinEntry hpin
    have hij : i ≠ j := fun e => hd_ne (by rw [← hwij, e, sub_self])
    have hA_lie : LiuWeyl.WG.lie (TcV.pts G) A := RPar.Roots.pinLie hpin
    have hA_wt : LiuWeyl.WY.OnWeight (TcV.pts G) (LiuWeyl.WG.wt i j) A := by
      intro a b hab v hv
      obtain ⟨b0, hb0⟩ := RPar.Roots.recoverDeg hmd.2.2.2.1 hv hmd
      have hsub : w a - w b = w i - w j := (hpin.2.1 a b hab).trans hwij.symm
      change v a - v b = v i - v j
      rw [← hb0 a, ← hb0 b, ← hb0 i, ← hb0 j, ← RPar.Roots.pair_sub, ← RPar.Roots.pair_sub, hsub]
    obtain ⟨R⟩ := LiuWeyl.WY.RootLine.exists_line (TcV.gd G) hmd.irr hmd.closed
      (RPar.Roots.torparam hmd) (RPar.Roots.maxt hmd) hA_lie hA_wt hij hA_ne
    obtain ⟨u, huG, hu_eq⟩ := R.u_mem 1
    have hcu : g.val.val * u.val = u.val * g.val.val :=
      congrArg (fun q : G => q.val.val) (Subgroup.mem_center_iff.mp hg ⟨u, huG⟩).symm
    rw [ht, hu_eq] at hcu
    have hent := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hcu
    rw [TcV.T, Matrix.diagonal_mul, Matrix.mul_diagonal, R.u_coord 1, mul_one] at hent
    have hne : A i j ≠ 0 := hA_ne
    have h1 : (TcV.ev t (w i)).val = (TcV.ev t (w j)).val :=
      mul_right_cancel₀ hne (by rw [hent, mul_comm])
    have h2 : TcV.ev t (w i) = TcV.ev t (w j) := Units.ext h1
    rw [← hwij, show TcV.ev t (w i - w j) = TcV.ev t (w i) / TcV.ev t (w j) by
      simp [TcV.ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib],
      h2, div_self']
  · rintro ⟨t, ht, hroot⟩
    apply Subgroup.mem_center_iff.mpr
    obtain ⟨v, hv⟩ := exists_separating_coweight w
    let e : Fin n → ℤ := RPar.Roots.degree w v
    have he_co : LiuWeyl.WY.co (TcV.pts G) e := hmd.co v
    have hco_pos : ∀ a : Kˣ, ∃ u ∈ G, u.val = Matrix.diagonal fun i => (a ^ e i).val :=
      fun a => he_co a
    have hco_neg : ∀ a : Kˣ, ∃ u ∈ G, u.val = Matrix.diagonal fun i => (a ^ (-e i)).val :=
      fun a => (TcV.gd G).co_neg he_co a
    have hcell_comm : ∀ x ∈ RPar.cell (TcV.pts G) e, Commute x (TcV.T w t) := by
      rintro _ ⟨⟨x, hxG, rfl⟩, hopen⟩
      let p : Matrix (Fin n) (Fin n) K := LiuWeyl.WN.reduce e x.val
      obtain ⟨pu, hpuG, hpu⟩ := RPar.reduceMem (TcV.gd G) hmd.closed he_co ⟨x, hxG, rfl⟩ hopen
      have hp_hi : LiuWeyl.WN.High e 0 p := LiuWeyl.WN.reduce_high e x.val
      have hl_lo : LiuWeyl.WN.Lower e (p * x.val) := LiuWeyl.WN.reduce_lower hopen
      let l : (Matrix (Fin n) (Fin n) K)ˣ := pu * x
      have hlG : l ∈ G := G.mul_mem hpuG hxG
      have hl_deep : RPar.deep (-e) 1 l.val := by
        apply RPar.deep_of_lower
        change LiuWeyl.WN.Lower e (pu.val * x.val)
        rwa [hpu]
      have hl_comm : Commute l.val (TcV.T w t) := comm_of_deep hmd hco_neg hroot hlG hl_deep
      let m : Matrix (Fin n) (Fin n) K := LiuWeyl.WC.ray e p 0
      obtain ⟨mu, hmuG, hmu⟩ := LiuWeyl.WC.ray_limit (TcV.gd G) hmd.closed he_co
        ⟨pu, hpuG, hpu⟩ hp_hi
      have hm_blk : LiuWeyl.WG.block e m := RPar.blk_ray hp_hi
      have hm_comm : Commute m (TcV.T w t) := by
        ext i j
        rw [TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases heij : e i = e j
        · rw [(hv i j).mp heij, mul_comm]
        · rw [hm_blk i j heij, zero_mul, mul_zero]
      let u : (Matrix (Fin n) (Fin n) K)ˣ := mu⁻¹ * pu
      have huG : u ∈ G := G.mul_mem (G.inv_mem hmuG) hpuG
      have hmu_v : mu.val = m := hmu
      have hm_inv_blk : LiuWeyl.WG.block e mu.inv := by
        have hmu_u : IsUnit m := hmu_v ▸ mu.isUnit
        have heqi : mu.inv = m⁻¹ := by
          rw [← hmu_v]; exact (Matrix.inv_eq_right_inv mu.val_inv).symm
        rw [heqi]
        exact RPar.blk_inv hm_blk hmu_u
      have hu_hi : LiuWeyl.WN.High e 0 u.val := by
        change LiuWeyl.WN.High e 0 (mu.inv * pu.val)
        rw [hpu]
        exact (RPar.blk_high hm_inv_blk).mul hp_hi
      have hu_deep : RPar.deep e 1 u.val := by
        apply RPar.deep.of_entry
        intro i j hij
        by_cases heij : e i = e j
        · have hdiag_p : ∀ a b, e a = e b → p a b = m a b := fun a b hab => by
            simp [m, LiuWeyl.WC.ray, hab]
          change (mu.inv * pu.val) i j = (1 : Matrix (Fin n) (Fin n) K) i j
          rw [hpu, Matrix.mul_apply]
          have h1 : ∑ k : Fin n, mu.inv i k * p k j = ∑ k : Fin n, mu.inv i k * m k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hik : e i = e k
            · rw [hdiag_p k j (hik.symm.trans heij)]
            · rw [hm_inv_blk i k hik, zero_mul, zero_mul]
          rw [h1, ← Matrix.mul_apply, ← show mu.val = m from hmu, mu.inv_val]
        · have hlt : e i < e j := lt_of_le_of_ne (by omega) heij
          have hne : i ≠ j := fun h => heij (congrArg e h)
          rw [hu_hi i j (sub_neg.mpr hlt), Matrix.one_apply_ne hne]
      have hu_comm : Commute u.val (TcV.T w t) := comm_of_deep hmd hco_pos hroot huG hu_deep
      have hcomm_x : Commute (mu.val * u.val) (TcV.T w t) := by
        rw [hmu]
        exact hm_comm.mul_left hu_comm
      have hx_fac : x = (mu * u)⁻¹ * l := by dsimp [u, l]; group
      rw [hx_fac, Units.val_mul]
      exact (Commute.units_inv_left hcomm_x).mul_left hl_comm
    have hvan_all : ∀ i j : Fin n,
        ∀ x ∈ TcV.pts G, (x * TcV.T w t - TcV.T w t * x) i j = 0 := fun i j => by
      let f : LiuWeyl.WG.P K n :=
        (∑ k : Fin n, X (i, k) * C ((TcV.T w t) k j)) -
        (∑ k : Fin n, C ((TcV.T w t) i k) * X (k, j))
      let q : LiuWeyl.WG.P K n := LiuWeyl.WN.cellPoly e (1 : Matrix (Fin n) (Fin n) K)
      have hprod : LiuWeyl.WG.zero (TcV.pts G) (f * q) := fun x hx => by
        change LiuWeyl.WG.ev x (f * q) = 0
        rw [map_mul]
        by_cases hq0 : LiuWeyl.WG.ev x q = 0
        · rw [hq0, mul_zero]
        · have hopen : LiuWeyl.WN.OpenCell e x := by
            simpa [q, LiuWeyl.WG.ev_self, one_mul] using
              (LiuWeyl.WN.cell_open e (1 : Matrix (Fin n) (Fin n) K) x).mp hq0
          have hc := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hcell_comm x ⟨hx, hopen⟩)
          have hf0 : LiuWeyl.WG.ev x f = 0 := by
            simp only [f, map_sub, map_sum, map_mul, LiuWeyl.WG.ev, aeval_X, aeval_C]
            change (∑ k, x i k * (TcV.T w t) k j) - (∑ k, (TcV.T w t) i k * x k j) = 0
            exact sub_eq_zero.mpr (by simpa [Matrix.mul_apply] using hc)
          rw [hf0, zero_mul]
      have hq_nz : ¬LiuWeyl.WG.zero (TcV.pts G) q := fun hz =>
        (LiuWeyl.WN.cell_open e (1 : Matrix (Fin n) (Fin n) K) 1).mpr
          (by simpa using LiuWeyl.WN.open_cell_one (E := K) e) (hz _ (TcV.gd G).one)
      have hf_zero : LiuWeyl.WG.zero (TcV.pts G) f :=
        (hmd.irr f q hprod).resolve_right hq_nz
      intro x hx
      have hf0 := hf_zero x hx
      simp only [f, LiuWeyl.WG.ev, map_sub, map_sum, map_mul, aeval_X, aeval_C, eval_X, eval_C] at hf0
      simpa [LiuWeyl.WG.coords, Matrix.sub_apply, Matrix.mul_apply] using hf0
    intro h
    apply Subtype.ext; apply Units.ext
    change (h.val * g.val).val = (g.val * h.val).val
    rw [Units.val_mul, Units.val_mul, ht]
    ext i j
    exact sub_eq_zero.mp (hvan_all i j h.val.val ⟨h.val, h.property, rfl⟩)

end BlockAndCenter

section ZModDescent

/-- In characteristic `p`, if `J_G ⊆ B[σ]` is the radical of an ideal generated over `ZMod p`,
then `J_G = (J_G ∩ (ZMod p)[σ]) · B[σ]`. -/
lemma radical_descent_zmod {p : ℕ} [Fact p.Prime] {σ B : Type*}
    [Field B] [CharP B p] (I0 : Ideal (MvPolynomial σ (ZMod p)))
    (J : Ideal (MvPolynomial σ B))
    (hJ : J = (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).radical) :
    letI : Algebra (ZMod p) B := ZMod.algebra B p
    let J0 : Ideal (MvPolynomial σ (ZMod p)) :=
      J.comap (MvPolynomial.map (algebraMap (ZMod p) B))
    J0.map (MvPolynomial.map (algebraMap (ZMod p) B)) = J := by
  classical
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  have hcast : ZMod.castHom (dvd_refl p) B = algebraMap (ZMod p) B := rfl
  intro J0
  let J' : Ideal (MvPolynomial σ B) := J0.map (MvPolynomial.map (algebraMap (ZMod p) B))
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  · have hI0_le : I0 ≤ J0 := by
      intro f hf
      change MvPolynomial.map (algebraMap (ZMod p) B) f ∈ J
      rw [hJ]
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ hf)
    have hI0B_le : I0.map (MvPolynomial.map (algebraMap (ZMod p) B)) ≤ J' :=
      Ideal.map_mono hI0_le
    -- Step 1: x^p ∈ J' → x ∈ J' (using linear independence of p-th powers over ZMod p).
    let b := Module.Basis.ofVectorSpace (ZMod p) B
    have hbp_li : LinearIndependent (ZMod p) (fun i => (b i) ^ p) := by
      rw [linearIndependent_iff']
      intro s c hsum i hi
      have hp_eq : (∑ j ∈ s, c j • b j) ^ p = ∑ j ∈ s, c j • (b j) ^ p := by
        rw [← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobenius_def]
        change (algebraMap (ZMod p) B (c j) * b j) ^ p = algebraMap (ZMod p) B (c j) * (b j) ^ p
        rw [mul_pow, ← map_pow, ZMod.pow_card]
      have h0 : (∑ j ∈ s, c j • b j) ^ p = 0 := hp_eq.trans hsum
      exact linearIndependent_iff'.mp b.linearIndependent s c
        ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h0) i hi
    have hpow_mem : ∀ x : MvPolynomial σ B, x ^ p ∈ J' → x ∈ J' := by
      intro x hxp
      have hfin : ∀ y : MvPolynomial σ B,
          ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex (ZMod p) B))
          (f : _ → MvPolynomial σ (ZMod p)),
          y = ∑ i ∈ s, C (b i) * MvPolynomial.map (algebraMap (ZMod p) B) (f i) := by
        intro y
        induction y using MvPolynomial.induction_on' with
        | add a c ha hc =>
          obtain ⟨sa, fa, rfl⟩ := ha
          obtain ⟨sc, fc, rfl⟩ := hc
          refine ⟨sa ∪ sc, fun i => (if i ∈ sa then fa i else 0) + (if i ∈ sc then fc i else 0), ?_⟩
          simp_rw [map_add, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
          · rw [← Finset.sum_subset Finset.subset_union_right]
            · exact Finset.sum_congr rfl fun i hi => by simp [hi]
            · intro i _ hi; simp [hi]
        | monomial α c =>
          let r := b.repr c
          refine ⟨r.support, fun i => monomial α (r i), ?_⟩
          have hc_eq : c = ∑ i ∈ r.support, algebraMap (ZMod p) B (r i) * b i := by
            have h1 := (b.linearCombination_repr c).symm
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
            exact h1.trans (Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _)
          have hmon_eq : monomial α c = C c * monomial α (1 : B) := by
            rw [C_mul_monomial, mul_one]
          rw [hmon_eq, hc_eq, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_monomial, map_mul, show C (algebraMap (ZMod p) B (r i)) * C (b i) * monomial α (1 : B) =
            C (b i) * (C (algebraMap (ZMod p) B (r i)) * monomial α (1 : B)) by ring,
            C_mul_monomial, mul_one]
      obtain ⟨s, f, rfl⟩ := hfin x
      have hxpow : (∑ i ∈ s, C (b i) * MvPolynomial.map (algebraMap (ZMod p) B) (f i)) ^ p =
          ∑ i ∈ s, C ((b i) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) := by
        rw [← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobenius_def, mul_pow, show (C (b i) : MvPolynomial σ B) ^ p = C ((b i) ^ p) from
          (C_pow (b i) p).symm,
          show (MvPolynomial.map (algebraMap (ZMod p) B) (f i)) ^ p =
            MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) from
          (map_pow (MvPolynomial.map (algebraMap (ZMod p) B)) (f i) p).symm]
      rw [hxpow] at hxp
      have hW_li : LinearIndependent (ZMod p) (fun i : s => (b i.val) ^ p) :=
        hbp_li.comp Subtype.val Subtype.val_injective
      let W : Submodule (ZMod p) B := Submodule.span (ZMod p) (Set.range fun i : s => (b i.val) ^ p)
      let bW : Module.Basis s (ZMod p) W :=
        Module.Basis.span hW_li
      obtain ⟨projW, hprojW⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
      have hfi_mem : ∀ i ∈ s, f i ∈ J0 := fun i hi => by
        let ℓ : B →ₗ[ZMod p] ZMod p := (bW.coord ⟨i, hi⟩).comp projW
        have hℓ_diag : ∀ j ∈ s, ℓ ((b j) ^ p) = if j = i then 1 else 0 := fun j hj => by
          have hmem : (b j) ^ p ∈ W := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
          have h1 : projW ((b j) ^ p) = ⟨(b j) ^ p, hmem⟩ :=
            LinearMap.congr_fun hprojW ⟨(b j) ^ p, hmem⟩
          change bW.coord ⟨i, hi⟩ (projW ((b j) ^ p)) = _
          rw [h1]
          have h2 : (⟨(b j) ^ p, hmem⟩ : W) = bW ⟨j, hj⟩ :=
            Subtype.ext (by change (b j) ^ p = (Module.Basis.span hW_li ⟨j, hj⟩).val; rw [Module.Basis.span_apply])
          rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, show (⟨j, hj⟩ : s) ≠ ⟨i, hi⟩ from fun e => hji (congrArg Subtype.val e)]
        have hret := liftCoeff_mul_map_mem ℓ (q := 1) hxp
        rw [one_mul, map_sum] at hret
        have heq_sum : ∑ j ∈ s, liftCoeff ℓ (C ((b j) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f j) ^ p)) =
            (f i) ^ p := by
          have hterm : ∀ j ∈ s, liftCoeff ℓ (C ((b j) ^ p) * MvPolynomial.map (algebraMap (ZMod p) B) ((f j) ^ p)) =
              if j = i then (f j) ^ p else 0 := fun j hj => by
            ext α
            rw [liftCoeff_coeff, coeff_C_mul, coeff_map,
              show (b j) ^ p * algebraMap (ZMod p) B (((f j) ^ p).coeff α) =
                ((f j) ^ p).coeff α • (b j) ^ p by rw [Algebra.smul_def, mul_comm],
              ℓ.map_smul, hℓ_diag j hj, smul_eq_mul]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i, if_pos hi]
        rw [heq_sum] at hret
        change MvPolynomial.map (algebraMap (ZMod p) B) (f i) ∈ J
        rw [hJ]
        have hfp : MvPolynomial.map (algebraMap (ZMod p) B) ((f i) ^ p) ∈ J := hret
        rw [map_pow] at hfp
        rw [hJ] at hfp
        obtain ⟨k, hk⟩ := hfp
        exact ⟨p * k, by rwa [pow_mul]⟩
      exact J'.sum_mem fun i hi => J'.mul_mem_left _ (Ideal.mem_map_of_mem _ (hfi_mem i hi))
    have hpow_iter : ∀ m : ℕ, ∀ x : MvPolynomial σ B, x ^ (p ^ m) ∈ J' → x ∈ J' := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        rw [pow_succ, pow_mul] at hx
        exact ih x (hpow_mem _ hx)
    intro x hx
    rw [hJ] at hx
    obtain ⟨k, hk⟩ := hx
    have hle : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    have hpk : x ^ (p ^ k) ∈ I0.map (MvPolynomial.map (algebraMap (ZMod p) B)) := by
      rw [show p ^ k = k + (p ^ k - k) by omega, pow_add]
      exact Ideal.mul_mem_right _ _ hk
    exact hpow_iter k x (hI0B_le hpk)

end ZModDescent

end ICCDL
end
end
