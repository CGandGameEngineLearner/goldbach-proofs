import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
namespace Liuxiv.CompletedIntegralLevels
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A]
    [IsDedekindDomain B] [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]
    [Algebra.Etale A B] (p : Ideal A)

abbrev Whole (B : Type) [CommRing B] [Algebra A B] :=
  B ⊗[A] AdicCompletion p A

abbrev Piece (q : p.primesOver B) := AdicCompletion q.val B

def extendsPoint {C R : Type} [CommRing C] [CommRing R] [Algebra B C] [Algebra B R]
    (u : R) (f : C →+* Localization.Away u) : Prop :=
  ∃ g : C →ₐ[B] R, ∀ x, f x = algebraMap R (Localization.Away u) (g x)

-- Helper: factor compatibility for evalₐ
private lemma factor_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (r : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (AdicCompletion.evalₐ I n r) =
      AdicCompletion.evalₐ I m r := by
  have htr : AdicCompletion.transitionMap I R hle (r.val n) = r.val m := r.property hle
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (r.val n)
  have hm : r.val m = Submodule.Quotient.mk a := by rw [← htr, ← ha]; rfl
  rw [← AdicCompletion.factor_eval_eq_evalₐ I r (le_of_eq (Ideal.mul_top _)),
    ← AdicCompletion.factor_eval_eq_evalₐ I r (le_of_eq (Ideal.mul_top _))]
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)
    (Submodule.factor _ (r.val n)) = Submodule.factor _ (r.val m)
  rw [← ha, hm]
  rfl

-- Helper: Localization away from a tuple in a finite product commutes with the product
private lemma exists_localizationAwayPiEquiv {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] (t : ∀ i, R i) :
    ∃ e : Localization.Away t ≃+* ((i : ι) → Localization.Away (t i)),
      ∀ z i, e (algebraMap (∀ j, R j) (Localization.Away t) z) i =
        algebraMap (R i) (Localization.Away (t i)) (z i) := by
  classical
  let g0 : (∀ i, R i) →+* ((i : ι) → Localization.Away (t i)) :=
    RingHom.pi fun i => (algebraMap (R i) (Localization.Away (t i))).comp (Pi.evalRingHom R i)
  have hg0 : IsUnit (g0 t) := by
    refine isUnit_iff_exists_inv.mpr ⟨fun i =>
      ((IsLocalization.Away.algebraMap_isUnit (t i)).unit⁻¹ : (Localization.Away (t i))ˣ).val,
      funext fun i => ?_⟩
    exact (IsLocalization.Away.algebraMap_isUnit (t i)).mul_val_inv
  let toFunHom : Localization.Away t →+* ((i : ι) → Localization.Away (t i)) :=
    IsLocalization.Away.lift t (g := g0) hg0
  have htoFun_mk : ∀ (x : ∀ i, R i) (k : ℕ) (i : ι),
      toFunHom (IsLocalization.mk' (Localization.Away t) x (⟨t ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers t)) i =
        IsLocalization.mk' (Localization.Away (t i)) (x i)
          (⟨(t i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (t i)) := by
    intro x k i
    have hmul : toFunHom (algebraMap (∀ j, R j) (Localization.Away t) (t ^ k)) *
        toFunHom (IsLocalization.mk' (Localization.Away t) x
          (⟨t ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers t)) =
        toFunHom (algebraMap (∀ j, R j) (Localization.Away t) x) := by
      rw [← map_mul]
      exact congrArg toFunHom (IsLocalization.mk'_spec' (Localization.Away t) x
        (⟨t ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers t))
    have hmul_i := congrArg (fun f : (∀ j, Localization.Away (t j)) => f i) hmul
    simp only [Pi.mul_apply, toFunHom, IsLocalization.Away.lift_eq, g0, Pi.pow_apply, map_pow] at hmul_i
    have hu : IsUnit (algebraMap (R i) (Localization.Away (t i)) (t i) ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit (t i)).pow k
    have hspec : algebraMap (R i) (Localization.Away (t i)) (t i) ^ k *
        IsLocalization.mk' (Localization.Away (t i)) (x i)
          (⟨(t i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (t i)) =
        algebraMap (R i) (Localization.Away (t i)) (x i) := by
      rw [← map_pow]
      exact IsLocalization.mk'_spec' (Localization.Away (t i)) (x i)
        (⟨(t i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (t i))
    exact hu.mul_left_cancel (hmul_i.trans hspec.symm)
  have hbij : Function.Bijective toFunHom := by
    constructor
    · intro a b hab
      obtain ⟨⟨x₁, ⟨_, k₁, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) a
      obtain ⟨⟨x₂, ⟨_, k₂, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) b
      have hi : ∀ i : ι, ∃ m : ℕ, (t i) ^ m * (x₁ i * (t i) ^ k₂) = (t i) ^ m * (x₂ i * (t i) ^ k₁) := by
        intro i
        have h1 := congrArg (fun f : (∀ j, Localization.Away (t j)) => f i) hab
        rw [htoFun_mk, htoFun_mk] at h1
        have h2 := IsLocalization.mk'_eq_iff_eq'.mp h1
        obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (t i)) (Localization.Away (t i))).mp h2
        exact ⟨m, hm⟩
      choose m hm using hi
      let M : ℕ := Finset.univ.sup m
      rw [IsLocalization.mk'_eq_iff_eq',
        IsLocalization.eq_iff_exists (Submonoid.powers t) (Localization.Away t)]
      refine ⟨⟨t ^ M, ⟨M, rfl⟩⟩, funext fun i => ?_⟩
      have hle : m i ≤ M := Finset.le_sup (Finset.mem_univ i)
      have h1 := congrArg (fun z : R i => (t i) ^ (M - m i) * z) (hm i)
      change (t i) ^ M * (x₁ i * (t i) ^ k₂) = (t i) ^ M * (x₂ i * (t i) ^ k₁)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_assoc]
      exact h1
    · intro y
      have hi : ∀ i : ι, ∃ (x : R i) (k : ℕ),
          IsLocalization.mk' (Localization.Away (t i)) x
            (⟨(t i) ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (t i)) = y i := by
        intro i
        obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers (t i)) (y i)
        exact ⟨x, k, hx⟩
      choose x k hk using hi
      let N : ℕ := Finset.univ.sup k
      let num : ∀ i, R i := fun i => x i * (t i) ^ (N - k i)
      refine ⟨IsLocalization.mk' (Localization.Away t) num
        (⟨t ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers t), funext fun i => ?_⟩
      rw [htoFun_mk, ← hk i, IsLocalization.mk'_eq_iff_eq',
        IsLocalization.eq_iff_exists (Submonoid.powers (t i)) (Localization.Away (t i))]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul, num]
      have hle : k i ≤ N := Finset.le_sup (Finset.mem_univ i)
      calc x i * (t i) ^ (N - k i) * (t i) ^ k i
          = x i * ((t i) ^ (N - k i) * (t i) ^ k i) := by ring
        _ = x i * (t i) ^ N := by rw [← pow_add, Nat.sub_add_cancel hle]
  refine ⟨RingEquiv.ofBijective toFunHom hbij, fun z i => ?_⟩
  change toFunHom (algebraMap (∀ j, R j) (Localization.Away t) z) i = _
  simp only [toFunHom, IsLocalization.Away.lift_eq, g0]
  rfl

-- Helper: in a Dedekind domain, a nonzero element is a non-zero-divisor in AdicCompletion q B
private lemma algebraMap_mem_nonZeroDivisors_adicCompletion {R : Type*} [CommRing R]
    [IsDedekindDomain R] (q : Ideal R) [hq : q.IsPrime] (hqne : q ≠ ⊥)
    {b : R} (hb : b ≠ 0) :
    algebraMap R (AdicCompletion q R) b ∈ nonZeroDivisors (AdicCompletion q R) := by
  classical
  rw [mem_nonZeroDivisors_iff_right]
  intro x hbx
  rw [mul_comm] at hbx
  apply AdicCompletion.ext_evalₐ
  intro n
  have hqmax : q.IsMaximal := hq.isMaximal hqne
  have hspan_ne : Ideal.span ({b} : Set R) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hb
  let F := UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({b} : Set R))
  let v : ℕ := Multiset.count q F
  have hfact : ∃ J : Ideal R, Ideal.span ({b} : Set R) = q ^ v * J ∧ ¬ J ≤ q := by
    have hprod : Associated (F.prod) (Ideal.span ({b} : Set R)) :=
      UniqueFactorizationMonoid.prod_normalizedFactors hspan_ne
    have hprod_eq : F.prod = Ideal.span ({b} : Set R) := associated_iff_eq.mp hprod
    let G := F.filter (· ≠ q)
    have hF_eq : F = Multiset.replicate v q + G := by
      ext r
      by_cases hr : r = q
      · subst hr; simp [G, v]
      · simp [G, hr]
        intro hmem
        exact hr (Multiset.eq_of_mem_replicate hmem)
    refine ⟨G.prod, ?_, ?_⟩
    · rw [← hprod_eq, hF_eq, Multiset.prod_add, Multiset.prod_replicate]
    · intro hle
      have hprime_G : ∃ r ∈ G, r ≤ q := by
        by_contra hall
        push Not at hall
        have hcop : ∀ r ∈ G, IsCoprime r q := by
          intro r hr
          have hr_irred : Irreducible r :=
            UniqueFactorizationMonoid.irreducible_of_normalized_factor r (Multiset.mem_of_mem_filter hr)
          have hr_prime : r.IsPrime := (Ideal.isPrime_of_prime hr_irred.prime)
          have hr_ne_bot : r ≠ ⊥ := hr_irred.ne_zero
          have hr_max : r.IsMaximal := hr_prime.isMaximal hr_ne_bot
          exact Ideal.isCoprime_of_isMaximal (fun heq => (Multiset.mem_filter.mp hr).2 heq)
        have hcop_gen : ∀ M : Multiset (Ideal R), (∀ r ∈ M, IsCoprime r q) → IsCoprime M.prod q := by
          intro M
          induction M using Multiset.induction_on with
          | empty => intro _; exact isCoprime_one_left
          | cons r s ih =>
            intro hM
            rw [Multiset.prod_cons]
            exact (hM r (Multiset.mem_cons_self r s)).mul_left
              (ih fun a ha => hM a (Multiset.mem_cons_of_mem ha))
        have htop : G.prod ⊔ q = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (hcop_gen G hcop)
        rw [sup_eq_right.mpr hle] at htop
        exact hqmax.ne_top htop
      rcases hprime_G with ⟨r, hrG, hrle⟩
      have hr_irred : Irreducible r :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor r (Multiset.mem_of_mem_filter hrG)
      have hr_max : r.IsMaximal := (Ideal.isPrime_of_prime hr_irred.prime).isMaximal hr_irred.ne_zero
      have hreq : r = q := hr_max.eq_of_le hqmax.ne_top hrle
      exact (Multiset.mem_filter.mp hrG).2 hreq
  obtain ⟨J, hJ_eq, hJ_notle⟩ := hfact
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ q (n + v) x)
  have hby_mem : b * y ∈ q ^ (n + v) := by
    have h0 : AdicCompletion.evalₐ q (n + v) (algebraMap R (AdicCompletion q R) b * x) = 0 := by
      rw [hbx, map_zero]
    rw [map_mul, ← hy] at h0
    have hb_eval : AdicCompletion.evalₐ q (n + v) (algebraMap R (AdicCompletion q R) b) =
        Ideal.Quotient.mk (q ^ (n + v)) b := AlgHom.commutes (AdicCompletion.evalₐ q (n + v)) b
    rw [hb_eval, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  have hdiv : Ideal.span ({b} : Set R) * Ideal.span ({y} : Set R) ≤ q ^ (n + v) := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact hby_mem
  rw [hJ_eq, mul_assoc, pow_add, mul_comm (q ^ n)] at hdiv
  have hqv_ne : q ^ v ≠ ⊥ := pow_ne_zero v hqne
  have hJy : J * Ideal.span ({y} : Set R) ≤ q ^ n := by
    rw [← Ideal.dvd_iff_le] at hdiv ⊢
    rcases hdiv with ⟨K, hK⟩
    refine ⟨K, mul_left_cancel₀ hqv_ne ?_⟩
    rw [mul_assoc] at hK
    exact hK
  have hJ_cop_q : IsCoprime J q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hJ_notle (le_sup_left.trans (hqmax.eq_of_le hne le_sup_right).symm.le)
  have hJ_cop_qn : IsCoprime J (q ^ n) := hJ_cop_q.pow_right
  have hy_mem : y ∈ q ^ n := by
    have h1 : Ideal.span ({y} : Set R) ≤ q ^ n := by
      have h2 : (J ⊔ q ^ n) * Ideal.span ({y} : Set R) ≤ q ^ n := by
        rw [show J ⊔ q ^ n = J + q ^ n from rfl, add_mul, show J * Ideal.span {y} + q ^ n * Ideal.span {y} =
          J * Ideal.span {y} ⊔ q ^ n * Ideal.span {y} from rfl, sup_le_iff]
        exact ⟨hJy, Ideal.mul_le_left⟩
      rw [Ideal.isCoprime_iff_sup_eq.mp hJ_cop_qn, Ideal.top_mul] at h2
      exact h2
    exact (Ideal.span_singleton_le_iff_mem (q ^ n)).mp h1
  -- Finally, evalₐ q n x = factor (evalₐ q (n + v) x) = mk (q ^ n) y = 0
  have htrans := factor_evalₐ q (Nat.le_add_right n v) x
  rw [← htrans, ← hy, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hy_mem, map_zero]

theorem localLevels (hp : p.IsPrime) (hne : p ≠ ⊥) :
    ∃ e : Whole p B ≃ₐ[B] ((q : p.primesOver B) → Piece p q),
      (∀ (q : p.primesOver B) (b : B) (r : AdicCompletion p A) (n : ℕ) (a : A),
        AdicCompletion.evalₐ p n r = Ideal.Quotient.mk (p ^ n) a →
        AdicCompletion.evalₐ q.val n (e (b ⊗ₜ[A] r) q) =
          Ideal.Quotient.mk (q.val ^ n) (b * algebraMap A B a)) ∧
      ∀ a ∈ p, a ≠ 0 →
        let u := algebraMap B (Whole p B) (algebraMap A B a)
        let t := fun q : p.primesOver B => algebraMap B (Piece p q) (algebraMap A B a)
        ∃ d : Localization.Away u ≃+* ((q : p.primesOver B) → Localization.Away (t q)),
          (∀ z q, d (algebraMap _ _ z) q =
            algebraMap (Piece p q) (Localization.Away (t q)) (e z q)) ∧
          (Function.Injective (algebraMap (Whole p B) (Localization.Away u))) ∧
          (∀ q, Function.Injective (algebraMap (Piece p q) (Localization.Away (t q)))) ∧
          ∀ (C : Type) [CommRing C] [Algebra B C] (f : C →+* Localization.Away u),
            (∀ b : B, f (algebraMap B C b) =
              algebraMap (Whole p B) _ (algebraMap B (Whole p B) b)) →
            (extendsPoint (B := B) u f ↔ ∀ q, extendsPoint (B := B) (t q)
              ((Pi.evalRingHom (fun j => Localization.Away (t j)) q).comp
                (d.toRingHom.comp f))) := by
  classical
  have _ : True :=
    (fun (_ : IsDedekindDomain A) (_ : IsDedekindDomain B) (_ : FaithfulSMul A B)
      (_ : Module.Finite A B) (_ : Algebra.Etale A B) => trivial)
      inferInstance inferInstance inferInstance inferInstance inferInstance
  -- Step 1: pB = p.map (algebraMap A B) is nonzero and factors over p.primesOver B
  let pB : Ideal B := p.map (algebraMap A B)
  have hpB_ne : pB ≠ ⊥ := by
    intro h0
    obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 : algebraMap A B a ∈ pB := Ideal.mem_map_of_mem (algebraMap A B) hap
    rw [h0, Ideal.mem_bot] at h1
    exact ha0 ((FaithfulSMul.algebraMap_injective A B) (h1.trans (map_zero _).symm))
  have hpmax : p.IsMaximal := hp.isMaximal hne
  have hq_prime : ∀ q : p.primesOver B, q.val.IsPrime := fun q => q.2.1
  have hq_ne_bot : ∀ q : p.primesOver B, q.val ≠ ⊥ := by
    intro q h0
    have hover : q.val.comap (algebraMap A B) = p := q.2.2.over.symm
    rw [h0] at hover
    have hker : Ideal.comap (algebraMap A B) ⊥ = ⊥ := by
      ext x; simp
    rw [hker] at hover
    exact hne hover.symm
  have hq_max : ∀ q : p.primesOver B, q.val.IsMaximal := fun q =>
    (hq_prime q).isMaximal (hq_ne_bot q)
  have hpB_le_q : ∀ q : p.primesOver B, pB ≤ q.val := by
    intro q
    rw [Ideal.map_le_iff_le_comap]
    exact q.2.2.over.le
  -- Unique factorization of pB in Dedekind domain B
  let F := UniqueFactorizationMonoid.normalizedFactors pB
  have hF_prod : F.prod = pB := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hpB_ne)
  have hmem_F_iff : ∀ q : Ideal B, q ∈ F ↔ q ∈ p.primesOver B := by
    intro q
    constructor
    · intro hqF
      have hirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF
      have hqp : q.IsPrime := Ideal.isPrime_of_prime hirr.prime
      have hqle : pB ≤ q := by
        rw [← Ideal.dvd_iff_le, ← hF_prod]
        exact Multiset.dvd_prod hqF
      have hple : p ≤ q.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.mp hqle
      have hcomap_ne_top : q.comap (algebraMap A B) ≠ ⊤ := by
        intro htop
        have h1 : (1 : A) ∈ q.comap (algebraMap A B) := htop.symm ▸ trivial
        rw [Ideal.mem_comap, map_one] at h1
        exact hqp.ne_top ((Ideal.eq_top_iff_one q).mpr h1)
      have hover : p = q.comap (algebraMap A B) := hpmax.eq_of_le hcomap_ne_top hple
      exact ⟨hqp, ⟨hover⟩⟩
    · intro hqP
      have hqp : q.IsPrime := hqP.1
      have hqne : q ≠ ⊥ := hq_ne_bot ⟨q, hqP⟩
      have hqle : pB ≤ q := hpB_le_q ⟨q, hqP⟩
      rw [← Ideal.dvd_iff_le, ← hF_prod] at hqle
      have hqprime : Prime q := Ideal.prime_of_isPrime hqne hqp
      obtain ⟨r, hrF, hqr⟩ := hqprime.exists_mem_multiset_dvd hqle
      have hr_irr : Irreducible r := UniqueFactorizationMonoid.irreducible_of_normalized_factor r hrF
      have hr_max : r.IsMaximal := (Ideal.isPrime_of_prime hr_irr.prime).isMaximal hr_irr.ne_zero
      have hrle : r ≤ q := Ideal.dvd_iff_le.mp hqr
      have heq : r = q := hr_max.eq_of_le hqp.ne_top hrle
      exact heq ▸ hrF
  have hfin_primes : Set.Finite (p.primesOver B) := by
    refine F.toFinset.finite_toSet.subset fun q hq => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (hmem_F_iff q).mpr hq
  let : Fintype (p.primesOver B) := hfin_primes.fintype
  let mult : p.primesOver B → ℕ := fun q => Multiset.count q.val F
  have hmult_pos : ∀ q : p.primesOver B, 0 < mult q := fun q =>
    Multiset.count_pos.mpr ((hmem_F_iff q.val).mpr q.2)
  have hpB_eq_prod : pB = ∏ q : p.primesOver B, q.val ^ mult q := by
    rw [← hF_prod]
    have h1 : F = ∑ q : p.primesOver B, Multiset.replicate (mult q) q.val := by
      ext r
      rw [Multiset.count_sum']
      by_cases hr : r ∈ p.primesOver B
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp [mult]
        · intro q _ hne'
          have hne_val : q.val ≠ r := fun h => hne' (Subtype.ext h)
          simp [Multiset.count_replicate, hne_val]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have h0 : Multiset.count r F = 0 := Multiset.count_eq_zero.mpr (fun h => hr ((hmem_F_iff r).mp h))
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne_val : q.val ≠ r := fun h => hr (h ▸ q.2)
        simp [Multiset.count_replicate, hne_val]
    conv_lhs => rw [h1, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun q _ => by simp
  have hpB_pow_eq_iInf : ∀ n : ℕ, pB ^ n = ⨅ q : p.primesOver B, q.val ^ (mult q * n) := by
    intro n
    rw [hpB_eq_prod, ← Finset.prod_pow]
    have hcop : Pairwise (fun q₁ q₂ : p.primesOver B => IsCoprime (q₁.val ^ (mult q₁ * n)) (q₂.val ^ (mult q₂ * n))) := by
      intro q₁ q₂ hne'
      have h1 : IsCoprime q₁.val q₂.val :=
        Ideal.isCoprime_of_isMaximal (fun h => hne' (Subtype.ext h))
      exact (h1.pow_left).pow_right
    have h1 : (∏ q : p.primesOver B, (q.val ^ mult q) ^ n) =
        ∏ q : p.primesOver B, q.val ^ (mult q * n) :=
      Finset.prod_congr rfl fun q _ => (pow_mul _ _ _).symm
    rw [h1]
    have hprod_inf := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      (J := fun q : p.primesOver B => q.val ^ (mult q * n))
      (fun q₁ _ q₂ _ hne' => hcop hne')
    simpa using hprod_inf
  -- Step 2: Build the B-algebra map e_hom : Whole p B →ₐ[B] ((q : p.primesOver B) → Piece p q)
  let toPieceA : ∀ q : p.primesOver B, AdicCompletion p A →ₐ[A] Piece p q := fun q =>
    AdicCompletion.liftAlgHom q.val
      (fun n =>
        (Ideal.Quotient.liftₐ (p ^ n) ((Ideal.Quotient.mkₐ A (q.val ^ n)).comp (Algebra.ofId A B))
          (fun a ha => by
            simp only [AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
              Ideal.Quotient.eq_zero_iff_mem]
            have hle : pB ^ n ≤ q.val ^ n := pow_le_pow_left' (hpB_le_q q) n
            have hmem : algebraMap A B a ∈ pB ^ n := by
              rw [← Ideal.map_pow]
              exact Ideal.mem_map_of_mem (algebraMap A B) ha
            exact hle hmem)).comp (AdicCompletion.evalₐ p n))
      (fun {m n} hle => by
        ext r
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ p n r)
        have hm : AdicCompletion.evalₐ p m r = Ideal.Quotient.mk (p ^ m) a := by
          rw [← factor_evalₐ p hle r, ← ha, Ideal.Quotient.factor_mk]
        simp only [AlgHom.comp_apply, ← ha, hm, Ideal.Quotient.liftₐ_apply,
          Ideal.Quotient.factorₐ_apply]
        rfl)
  let e_q : ∀ q : p.primesOver B, Whole p B →ₐ[B] Piece p q := fun q =>
    AlgHom.liftEquiv A B (AdicCompletion p A) (Piece p q) (toPieceA q)
  let e_hom : Whole p B →ₐ[B] ((q : p.primesOver B) → Piece p q) :=
    AlgHom.pi e_q
  have he_eval : ∀ (q : p.primesOver B) (b : B) (r : AdicCompletion p A) (n : ℕ) (a : A),
      AdicCompletion.evalₐ p n r = Ideal.Quotient.mk (p ^ n) a →
      AdicCompletion.evalₐ q.val n (e_hom (b ⊗ₜ[A] r) q) =
        Ideal.Quotient.mk (q.val ^ n) (b * algebraMap A B a) := by
    intro q b r n a hr
    change AdicCompletion.evalₐ q.val n (b • toPieceA q r) = _
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, AdicCompletion.evalₐ_liftAlgHom]
    simp only [AlgHom.comp_apply, hr, Ideal.Quotient.liftₐ_apply, map_mul]
    rfl
  -- Step 3: Prove e_hom is bijective by factoring through AdicCompletion p B!
  have he_bij : Function.Bijective e_hom := by
    -- Linear equiv Φ : Whole p B ≃ₗ[A] AdicCompletion p B
    let Φ : Whole p B ≃ₗ[A] AdicCompletion p B :=
      (TensorProduct.comm A B (AdicCompletion p A)).trans
        ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian p B).restrictScalars A)
    -- Map Ψ : AdicCompletion p B → ((q : p.primesOver B) → Piece p q)
    have hge_smul : ∀ n : ℕ,
        (pB ^ n).restrictScalars A ≤ (p ^ n • (⊤ : Submodule A B) : Submodule A B) := by
      intro n x hx
      change x ∈ pB ^ n at hx
      rw [← Ideal.map_pow] at hx
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
        (fun b _ _ h1 => by
          have hB : ∀ y ∈ p ^ n • (⊤ : Submodule A B), b * y ∈ p ^ n • (⊤ : Submodule A B) := by
            intro y hy
            refine Submodule.smul_induction_on hy ?_ (fun _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
            intro a ha z _
            have hmul : b * (a • z) = a • (b * z) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
            rw [hmul]
            exact Submodule.smul_mem_smul ha Submodule.mem_top
          exact hB _ h1) hx
      rintro _ ⟨a, ha, rfl⟩
      have : algebraMap A B a = a • (1 : B) := by rw [Algebra.smul_def, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hsmul_eq' : ∀ n : ℕ,
        (p ^ n • (⊤ : Submodule A B) : Submodule A B) = (pB ^ n).restrictScalars A := by
      intro n
      refine le_antisymm ?_ (hge_smul n)
      rw [Submodule.smul_le]
      intro a ha b _
      rw [Algebra.smul_def, ← Ideal.map_pow]
      exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem (algebraMap A B) ha)
    let proj_qn : ∀ (q : p.primesOver B) (n : ℕ),
        B ⧸ (p ^ n • (⊤ : Submodule A B)) →ₗ[A] B ⧸ q.val ^ n := fun q n =>
      Submodule.mapQ (p ^ n • (⊤ : Submodule A B)) ((q.val ^ n).restrictScalars A) LinearMap.id
        (by
          rw [hsmul_eq' n]
          exact fun x hx => pow_le_pow_left' (hpB_le_q q) n hx)
    let Ψ : AdicCompletion p B → ((q : p.primesOver B) → Piece p q) := fun x q =>
      ⟨fun n => (Submodule.factor (le_of_eq (Ideal.mul_top (q.val ^ n)).symm))
          (proj_qn q n (AdicCompletion.eval p B n x)),
        fun {m n} hmn => by
          obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B n x)
          have htr : AdicCompletion.transitionMap p B hmn (AdicCompletion.eval p B n x) =
              AdicCompletion.eval p B m x := x.property hmn
          have hm : AdicCompletion.eval p B m x = Submodule.Quotient.mk b := by
            rw [← htr, ← hb]; rfl
          dsimp only
          rw [← hb, hm]
          rfl⟩
    have hΨ_eval : ∀ (x : AdicCompletion p B) (q : p.primesOver B) (n : ℕ),
        AdicCompletion.evalₐ q.val n (Ψ x q) = proj_qn q n (AdicCompletion.eval p B n x) := by
      intro x q n
      rw [← AdicCompletion.factor_eval_eq_evalₐ q.val _ (le_of_eq (Ideal.mul_top _))]
      obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B n x)
      change Submodule.factor (le_of_eq (Ideal.mul_top (q.val ^ n)))
          (Submodule.factor (le_of_eq (Ideal.mul_top (q.val ^ n)).symm)
            (proj_qn q n (AdicCompletion.eval p B n x))) =
        proj_qn q n (AdicCompletion.eval p B n x)
      rw [← hb]
      rfl
    have hcomp_eq : ∀ z : Whole p B, e_hom z = Ψ (Φ z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ =>
        funext q
        refine AdicCompletion.ext_evalₐ fun n => ?_
        have hΨ_add : ∀ u v : AdicCompletion p B,
            AdicCompletion.evalₐ q.val n (Ψ (u + v) q) =
              AdicCompletion.evalₐ q.val n (Ψ u q) + AdicCompletion.evalₐ q.val n (Ψ v q) := by
          intro u v
          rw [hΨ_eval, hΨ_eval, hΨ_eval, map_add, map_add]
        rw [map_add, Pi.add_apply, map_add, h₁, h₂, map_add, hΨ_add]
      | tmul b r =>
        funext q
        refine AdicCompletion.ext_evalₐ fun n => ?_
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ p n r)
        rw [he_eval q b r n a ha.symm, hΨ_eval]
        have hΦ : AdicCompletion.eval p B n (Φ (b ⊗ₜ[A] r)) =
            Submodule.Quotient.mk (b * algebraMap A B a) := by
          change (r • AdicCompletion.of p B b).val n = _
          rw [AdicCompletion.smul_eval, AdicCompletion.val_smul_eq_evalₐ_smul, ← ha]
          change (a • Submodule.Quotient.mk b : B ⧸ (p ^ n • (⊤ : Submodule A B))) = _
          rw [← Submodule.Quotient.mk_smul]
          congr 1
          rw [Algebra.smul_def, mul_comm]
        rw [hΦ]
        rfl
    have hΨ_bij : Function.Bijective Ψ := by
      constructor
      · intro x₁ x₂ hx
        apply AdicCompletion.ext
        intro n
        obtain ⟨b₁, hb₁⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B n x₁)
        obtain ⟨b₂, hb₂⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B n x₂)
        change AdicCompletion.eval p B n x₁ = AdicCompletion.eval p B n x₂
        rw [← hb₁, ← hb₂, Submodule.Quotient.eq, hsmul_eq' n]
        change b₁ - b₂ ∈ pB ^ n
        rw [hpB_pow_eq_iInf n, Ideal.mem_iInf]
        intro q
        have hqn : mult q * n ≥ n := Nat.le_mul_of_pos_left n (hmult_pos q)
        obtain ⟨c₁, hc₁⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B (mult q * n) x₁)
        obtain ⟨c₂, hc₂⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval p B (mult q * n) x₂)
        have h1_eq : AdicCompletion.evalₐ q.val (mult q * n) (Ψ x₁ q) =
            AdicCompletion.evalₐ q.val (mult q * n) (Ψ x₂ q) := by rw [hx]
        rw [hΨ_eval, hΨ_eval, ← hc₁, ← hc₂] at h1_eq
        have hc_diff : c₁ - c₂ ∈ q.val ^ (mult q * n) := by
          have : Ideal.Quotient.mk (q.val ^ (mult q * n)) c₁ = Ideal.Quotient.mk (q.val ^ (mult q * n)) c₂ := h1_eq
          exact Ideal.Quotient.eq.mp this
        have htr1 : c₁ - b₁ ∈ pB ^ n := by
          have htr : AdicCompletion.transitionMap p B hqn (AdicCompletion.eval p B (mult q * n) x₁) =
              AdicCompletion.eval p B n x₁ := x₁.property hqn
          rw [← hc₁, ← hb₁] at htr
          have hsub : Submodule.Quotient.mk (p := p ^ n • (⊤ : Submodule A B)) c₁ =
              Submodule.Quotient.mk (p := p ^ n • (⊤ : Submodule A B)) b₁ := htr
          rwa [Submodule.Quotient.eq, hsmul_eq' n] at hsub
        have htr2 : c₂ - b₂ ∈ pB ^ n := by
          have htr : AdicCompletion.transitionMap p B hqn (AdicCompletion.eval p B (mult q * n) x₂) =
              AdicCompletion.eval p B n x₂ := x₂.property hqn
          rw [← hc₂, ← hb₂] at htr
          have hsub : Submodule.Quotient.mk (p := p ^ n • (⊤ : Submodule A B)) c₂ =
              Submodule.Quotient.mk (p := p ^ n • (⊤ : Submodule A B)) b₂ := htr
          rwa [Submodule.Quotient.eq, hsmul_eq' n] at hsub
        have hle_q : pB ^ n ≤ q.val ^ (mult q * n) := by
          rw [hpB_pow_eq_iInf n]
          exact iInf_le (fun j : p.primesOver B => j.val ^ (mult j * n)) q
        have hcomb : b₁ - b₂ = (c₁ - c₂) - (c₁ - b₁) + (c₂ - b₂) := by ring
        rw [hcomb]
        exact (q.val ^ (mult q * n)).add_mem
          ((q.val ^ (mult q * n)).sub_mem hc_diff (hle_q htr1)) (hle_q htr2)
      · intro y
        have hcrt : ∀ n : ℕ, ∃ b : B, ∀ q : p.primesOver B,
            Ideal.Quotient.mk (q.val ^ (mult q * n)) b = AdicCompletion.evalₐ q.val (mult q * n) (y q) := by
          intro n
          have hcop : Pairwise (fun q₁ q₂ : p.primesOver B =>
              IsCoprime (q₁.val ^ (mult q₁ * n)) (q₂.val ^ (mult q₂ * n))) := by
            intro q₁ q₂ hne'
            exact ((Ideal.isCoprime_of_isMaximal (fun h => hne' (Subtype.ext h))).pow_left).pow_right
          let eCRT := Ideal.quotientInfRingEquivPiQuotient (fun q : p.primesOver B => q.val ^ (mult q * n)) hcop
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
            (eCRT.symm (fun q => AdicCompletion.evalₐ q.val (mult q * n) (y q)))
          refine ⟨b, fun q => ?_⟩
          have h1 := congrArg (fun f : (∀ j : p.primesOver B, B ⧸ j.val ^ (mult j * n)) => f q)
            (eCRT.apply_symm_apply (fun j => AdicCompletion.evalₐ j.val (mult j * n) (y j)))
          rw [← hb] at h1
          exact h1
        choose b hb using hcrt
        let x : AdicCompletion p B :=
          ⟨fun n => Submodule.Quotient.mk (b n), fun {m n} hmn => by
            change Submodule.Quotient.mk (p := p ^ m • (⊤ : Submodule A B)) (b n) =
              Submodule.Quotient.mk (p := p ^ m • (⊤ : Submodule A B)) (b m)
            rw [Submodule.Quotient.eq, hsmul_eq' m]
            change b n - b m ∈ pB ^ m
            rw [hpB_pow_eq_iInf m, Ideal.mem_iInf]
            intro q
            rw [← Ideal.Quotient.eq]
            have hle_mq : mult q * m ≤ mult q * n := Nat.mul_le_mul_left (mult q) hmn
            have h1 := factor_evalₐ q.val hle_mq (y q)
            rw [← hb n q, Ideal.Quotient.factor_mk] at h1
            rw [hb m q, ← h1]⟩
        refine ⟨x, funext fun q => AdicCompletion.ext_evalₐ fun n => ?_⟩
        rw [hΨ_eval]
        change Ideal.Quotient.mk (q.val ^ n) (b n) = AdicCompletion.evalₐ q.val n (y q)
        have hle_mq : n ≤ mult q * n := Nat.le_mul_of_pos_left n (hmult_pos q)
        have h1 := factor_evalₐ q.val hle_mq (y q)
        rw [← hb n q, Ideal.Quotient.factor_mk] at h1
        exact h1
    have hcomp_fun : (e_hom : Whole p B → ((q : p.primesOver B) → Piece p q)) = Ψ ∘ Φ :=
      funext hcomp_eq
    rw [hcomp_fun]
    exact hΨ_bij.comp Φ.bijective
  let e : Whole p B ≃ₐ[B] ((q : p.primesOver B) → Piece p q) := AlgEquiv.ofBijective e_hom he_bij
  refine ⟨e, he_eval, ?_⟩
  -- Step 4: Localization away from u, injectivity, and extendsPoint equivalence
  intro a ha_mem ha_ne u t
  have haB_ne : algebraMap A B a ≠ 0 := fun h0 =>
    ha_ne ((FaithfulSMul.algebraMap_injective A B) (h0.trans (map_zero _).symm))
  have ht_nzd : ∀ q : p.primesOver B, t q ∈ nonZeroDivisors (Piece p q) := fun q =>
    algebraMap_mem_nonZeroDivisors_adicCompletion q.val (hq_ne_bot q) haB_ne
  have ht_inj : ∀ q : p.primesOver B, Function.Injective (algebraMap (Piece p q) (Localization.Away (t q))) :=
    fun q => IsLocalization.injective (Localization.Away (t q)) (Submonoid.powers_le.mpr (ht_nzd q))
  have he_u : e u = t := by
    funext q
    have hc := e.commutes (algebraMap A B a)
    exact congrArg (fun f : (∀ j : p.primesOver B, Piece p j) => f q) hc
  have hu_nzd : u ∈ nonZeroDivisors (Whole p B) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hzu
    rw [mul_comm] at hzu
    apply e.injective
    funext q
    have h1 := congrArg (fun w : (∀ j : p.primesOver B, Piece p j) => w q) (congrArg e hzu)
    rw [map_mul, map_zero, he_u] at h1
    exact (mem_nonZeroDivisors_iff_right.mp (ht_nzd q)) (e z q) (by rw [mul_comm]; exact h1)
  have hu_inj : Function.Injective (algebraMap (Whole p B) (Localization.Away u)) :=
    IsLocalization.injective (Localization.Away u) (Submonoid.powers_le.mpr hu_nzd)
  let e_loc : Localization.Away u ≃+* Localization.Away t :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers u) (T := Submonoid.powers t)
      (Localization.Away u) (Localization.Away t) e.toRingEquiv
      (by
        ext y
        simp only [Submonoid.mem_map]
        constructor
        · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, by rw [map_pow]; exact congrArg (· ^ k) he_u.symm⟩
        · rintro ⟨k, rfl⟩
          exact ⟨u ^ k, ⟨k, rfl⟩, by rw [map_pow]; exact congrArg (· ^ k) he_u⟩)
  obtain ⟨e_pi, he_pi⟩ := exists_localizationAwayPiEquiv t
  let d : Localization.Away u ≃+* ((q : p.primesOver B) → Localization.Away (t q)) :=
    e_loc.trans e_pi
  have hd_alg : ∀ (z : Whole p B) (q : p.primesOver B),
      d (algebraMap (Whole p B) (Localization.Away u) z) q =
        algebraMap (Piece p q) (Localization.Away (t q)) (e z q) := by
    intro z q
    change e_pi (e_loc (algebraMap (Whole p B) (Localization.Away u) z)) q = _
    have h1 : e_loc (algebraMap (Whole p B) (Localization.Away u) z) =
        algebraMap (∀ j, Piece p j) (Localization.Away t) (e z) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [h1]
    exact he_pi (e z) q
  refine ⟨d, hd_alg, hu_inj, ht_inj, ?_⟩
  intro C _ _ f hf_B
  constructor
  · rintro ⟨g, hg⟩ q
    refine ⟨(Pi.evalAlgHom B (fun j => Piece p j) q).comp (e.toAlgHom.comp g), fun x => ?_⟩
    change d (f x) q = algebraMap (Piece p q) (Localization.Away (t q)) (e (g x) q)
    rw [hg x, hd_alg]
  · intro hall
    choose g hg using hall
    let g_all : C →ₐ[B] Whole p B :=
      e.symm.toAlgHom.comp (AlgHom.pi g)
    refine ⟨g_all, fun x => ?_⟩
    apply d.injective
    ext q
    rw [hd_alg]
    have h1 : e (g_all x) q = g q x := by
      change e (e.symm (fun j => g j x)) q = g q x
      rw [e.apply_symm_apply]
    rw [h1]
    exact hg q x

end Liuxiv.CompletedIntegralLevels
end
