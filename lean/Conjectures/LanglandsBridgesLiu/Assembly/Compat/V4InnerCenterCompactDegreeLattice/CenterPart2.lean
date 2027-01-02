-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart2.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 a2496818d68c45b0b81a9ec0983628323e7f482ae5068ad98440c052e9800831.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy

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

def blockDetPoly (n : ℕ) (S : Finset (Fin n)) : MvPolynomial (Bool × Fin n × Fin n) ℤ :=
  Matrix.det (Matrix.of fun i j : S => X (true, i.val, j.val))

lemma eval_blockDetPoly {R : Type*} [CommRing R] {n : ℕ} (S : Finset (Fin n))
    (g : (Matrix (Fin n) (Fin n) R)ˣ) :
    eval₂ (Int.castRingHom R) (cdMat g.val g.inv) (blockDetPoly n S) =
      (g.val.submatrix (Subtype.val : S → Fin n) Subtype.val).det := by
  unfold blockDetPoly
  change (eval₂Hom (Int.castRingHom R) (cdMat g.val g.inv))
    (Matrix.det (Matrix.of fun i j : S => X (true, i.val, j.val))) = _
  rw [RingHom.map_det]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply, cdMat]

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
