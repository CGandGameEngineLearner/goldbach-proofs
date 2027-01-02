import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.EtaleSectionCore
import Mathlib.RingTheory.AdicCompletion.Algebra

noncomputable section
namespace Liuxiv.SelectedGraphCompletion
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (s : B →ₐ[A] (A ⧸ I))

def Split (L : Ideal B) : Prop :=
  RingHom.ker s.toRingHom ⊔ L = ⊤ ∧
  RingHom.ker s.toRingHom ⊓ L = I.map (algebraMap A B)

private lemma ker_tensor_quot_eq_map {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) :
    RingHom.ker (Algebra.TensorProduct.includeRight (R := A) (A := A ⧸ I) (B := B)).toRingHom =
      I.map (algebraMap A B) := by
  let J := I.map (algebraMap A B)
  let fA : (A ⧸ I) →ₐ[A] (B ⧸ J) := {
    toRingHom := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
    commutes' := fun _ => rfl
  }
  let ψ : ((A ⧸ I) ⊗[A] B) →ₐ[A] (B ⧸ J) :=
    Algebra.TensorProduct.lift fA (Ideal.Quotient.mkₐ A J) (fun _ _ => mul_comm _ _)
  have hψ_tmul : ∀ b : B, ψ ((1 : A ⧸ I) ⊗ₜ[A] b) = Ideal.Quotient.mk J b := fun b => by
    exact (Algebra.TensorProduct.lift_tmul fA (Ideal.Quotient.mkₐ A J)
      (fun _ _ => mul_comm _ _) 1 b).trans (by simp)
  refine le_antisymm ?_ ?_
  · intro b hb
    have hb0 : Algebra.TensorProduct.includeRight (R := A) (A := A ⧸ I) (B := B) b = 0 :=
      RingHom.mem_ker.mp hb
    have h0 : ψ ((1 : A ⧸ I) ⊗ₜ[A] b) = 0 := by
      change ψ (Algebra.TensorProduct.includeRight (R := A) (A := A ⧸ I) (B := B) b) = 0
      rw [hb0, map_zero]
    rw [hψ_tmul b, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (1 : A ⧸ I) ⊗ₜ[A] (algebraMap A B a) = 0
    have h1 : (1 : A ⧸ I) ⊗ₜ[A] (algebraMap A B a) =
        (algebraMap A (A ⧸ I) a) ⊗ₜ[A] (1 : B) := by
      rw [← mul_one (algebraMap A B a), ← Algebra.smul_def, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have h0 : algebraMap A (A ⧸ I) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [h1, h0, TensorProduct.zero_tmul]

theorem residual [Module.Finite A B] [Algebra.Etale A B] (t : B →ₐ[A] (A ⧸ I)) :
    ∃! L, Split I t L := by
  have _ : Module.Finite A B := inferInstance
  let R := A ⧸ I
  let S := R ⊗[A] B
  have : Algebra.Etale R S := inferInstance
  let sbar : S →ₐ[R] R :=
    Algebra.TensorProduct.lift (AlgHom.id R R) t (fun _ _ => mul_comm _ _)
  obtain ⟨e, he, _, hker_sbar, _⟩ := Algebra.Etale.exists_idempotent_core sbar
  let π : B →ₐ[A] S := Algebra.TensorProduct.includeRight
  have hπ_surj : Function.Surjective π := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rcases hx with ⟨b₁, rfl⟩
      rcases hy with ⟨b₂, rfl⟩
      exact ⟨b₁ + b₂, map_add π b₁ b₂⟩
    | tmul r b =>
      rcases Ideal.Quotient.mk_surjective r with ⟨a, rfl⟩
      refine ⟨algebraMap A B a * b, ?_⟩
      change (1 : R) ⊗ₜ[A] (algebraMap A B a * b) = Ideal.Quotient.mk I a ⊗ₜ[A] b
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
  have hsbar_π : ∀ b : B, sbar (π b) = t b := fun b =>
    (Algebra.TensorProduct.lift_tmul (AlgHom.id R R) t (fun _ _ => mul_comm _ _) 1 b).trans
      (by simp)
  have hker_t : RingHom.ker t.toRingHom = (RingHom.ker sbar.toRingHom).comap π.toRingHom := by
    ext b
    simp only [RingHom.mem_ker, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hsbar_π]
  let L : Ideal B := (Ideal.span ({e} : Set S)).comap π.toRingHom
  have hsplit : Split I t L := by
    constructor
    · rw [Ideal.eq_top_iff_one]
      rcases hπ_surj e with ⟨bₑ, hbₑ⟩
      have h1 : (1 - bₑ) + bₑ = 1 := sub_add_cancel 1 bₑ
      rw [← h1]
      refine Ideal.add_mem _ ?_ ?_
      · refine Ideal.mem_sup_left ?_
        rw [hker_t, Ideal.mem_comap, hker_sbar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, map_one, hbₑ]
        exact Ideal.subset_span rfl
      · refine Ideal.mem_sup_right ?_
        rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hbₑ]
        exact Ideal.subset_span rfl
    · rw [← ker_tensor_quot_eq_map I]
      ext b
      constructor
      · intro hb
        have h1 : π b ∈ Ideal.span ({1 - e} : Set S) := by
          have hk : b ∈ RingHom.ker t.toRingHom := hb.1
          rw [hker_t, Ideal.mem_comap] at hk
          rw [hker_sbar] at hk
          exact hk
        have h2 : π b ∈ Ideal.span ({e} : Set S) := hb.2
        rw [Ideal.mem_span_singleton] at h1 h2
        rcases h1 with ⟨u, hu⟩
        rcases h2 with ⟨v, hv⟩
        have hmul : π b * e = 0 := by
          rw [hu, mul_assoc, mul_comm u e, ← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]
        have hfix : π b * e = π b := by
          rw [hv, mul_assoc, mul_comm v e, ← mul_assoc, he.eq]
        exact hfix.symm.trans hmul
      · intro h0
        have hπ0 : π b = 0 := h0
        refine ⟨?_, ?_⟩
        · change b ∈ RingHom.ker t.toRingHom
          rw [hker_t]
          change π b ∈ RingHom.ker sbar.toRingHom
          rw [hker_sbar, hπ0]
          exact Ideal.zero_mem _
        · change π b ∈ Ideal.span ({e} : Set S)
          rw [hπ0]
          exact Ideal.zero_mem _
  refine ⟨L, hsplit, fun L' hL' => ?_⟩
  have hle : ∀ {L₁ L₂ : Ideal B}, Split I t L₁ → Split I t L₂ → L₂ ≤ L₁ := by
    intro L₁ L₂ h₁ h₂ x hx
    have htop : (1 : B) ∈ RingHom.ker t.toRingHom ⊔ L₁ := by rw [h₁.1]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨k, hk, l₁, hl₁, hkl⟩
    have hx1 : x = x * k + x * l₁ := by rw [← mul_add, hkl, mul_one]
    rw [hx1]
    refine L₁.add_mem ?_ (L₁.mul_mem_left x hl₁)
    have hxk : x * k ∈ RingHom.ker t.toRingHom ⊓ L₂ :=
      ⟨(RingHom.ker t.toRingHom).mul_mem_left x hk, L₂.mul_mem_right k hx⟩
    rw [h₂.2, ← h₁.2] at hxk
    exact hxk.2
  exact le_antisymm (hle hsplit hL') (hle hL' hsplit)

private lemma ideal_pow_factor_surj {R : Type} [CommRing R] (K : Ideal R) (n : ℕ)
    (hn : 1 ≤ n) :
    Function.Surjective (Ideal.quotientMap (I := K ^ n) (J := K) (RingHom.id R)
      (by
        rw [Ideal.comap_id]
        exact Ideal.pow_le_self (by omega))) := by
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨r, rfl⟩
  exact ⟨Ideal.Quotient.mk (K ^ n) r, rfl⟩

private lemma ideal_pow_factor_nilpotent {R : Type} [CommRing R] (K : Ideal R) (n : ℕ)
    (hn : 1 ≤ n) :
    IsNilpotent (RingHom.ker (Ideal.quotientMap (I := K ^ n) (J := K) (RingHom.id R)
      (by
        rw [Ideal.comap_id]
        exact Ideal.pow_le_self (by omega)))) := by
  let f := Ideal.quotientMap (I := K ^ n) (J := K) (RingHom.id R) (by
    rw [Ideal.comap_id]
    exact Ideal.pow_le_self (by omega))
  refine ⟨n, ?_⟩
  rw [Ideal.zero_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hle : (RingHom.ker f) ^ n ≤ Ideal.map (Ideal.Quotient.mk (K ^ n)) (K ^ n) := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    intro z hz
    rcases Ideal.Quotient.mk_surjective z with ⟨r, rfl⟩
    have hr : r ∈ K := by
      have : f (Ideal.Quotient.mk (K ^ n) r) = 0 := hz
      change Ideal.Quotient.mk K r = 0 at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    exact Ideal.mem_map_of_mem _ hr
  have hx' := hle hx
  have hbot : Ideal.map (Ideal.Quotient.mk (K ^ n)) (K ^ n) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  rw [hbot] at hx'
  exact hx'

theorem discs [Module.Finite A B] [Algebra.Etale A B] (L : Ideal B) (h : Split I s L) :
    let K := RingHom.ker s.toRingHom
    let J := I.map (algebraMap A B)
    (∀ n : ℕ, ∃ e : (A ⧸ I ^ n) ≃+* (B ⧸ K ^ n),
      ∀ a : A, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a)) ∧
    (∀ n : ℕ, ∃ d : (B ⧸ J ^ n) ≃+* ((B ⧸ K ^ n) × (B ⧸ L ^ n)),
      ∀ b : B, d (Ideal.Quotient.mk _ b) = (Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ b)) ∧
    (∃ E : AdicCompletion I A ≃+* AdicCompletion K B,
      ∀ x n (a : A), AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ a →
        AdicCompletion.evalₐ K n (E x) = Ideal.Quotient.mk _ (algebraMap A B a)) ∧
    (∃ D : AdicCompletion J B ≃+* (AdicCompletion K B × AdicCompletion L B),
      ∀ x n (b : B), AdicCompletion.evalₐ J n x = Ideal.Quotient.mk _ b →
        AdicCompletion.evalₐ K n (D x).1 = Ideal.Quotient.mk _ b ∧
        AdicCompletion.evalₐ L n (D x).2 = Ideal.Quotient.mk _ b) := by
  have _ : Module.Finite A B := inferInstance
  intro K J
  have hJK : J ≤ K := by
    change I.map (algebraMap A B) ≤ RingHom.ker s.toRingHom
    rw [← h.2]
    exact inf_le_left
  have hI_le_K : ∀ n : ℕ, I ^ n ≤ Ideal.comap (algebraMap A B) (K ^ n) := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJK n
  have hpart1 : ∀ n : ℕ, ∃ e : (A ⧸ I ^ n) ≃+* (B ⧸ K ^ n),
      ∀ a : A, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a) := by
    intro n
    let φ : (A ⧸ I ^ n) →+* (B ⧸ K ^ n) :=
      Ideal.quotientMap (K ^ n) (algebraMap A B) (hI_le_K n)
    have hφ_mk : ∀ a : A, φ (Ideal.Quotient.mk (I ^ n) a) =
        Ideal.Quotient.mk (K ^ n) (algebraMap A B a) := fun _ => rfl
    cases n with
    | zero =>
      have htopA : (I ^ 0 : Ideal A) = ⊤ := (pow_zero I).trans Ideal.one_eq_top
      have htopB : (K ^ 0 : Ideal B) = ⊤ := (pow_zero K).trans Ideal.one_eq_top
      have : Subsingleton (A ⧸ I ^ 0) := ⟨fun x y => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        rw [Ideal.Quotient.eq, htopA]; trivial⟩
      have : Subsingleton (B ⧸ K ^ 0) := ⟨fun x y => by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        rw [Ideal.Quotient.eq, htopB]; trivial⟩
      let ψ : (B ⧸ K ^ 0) →+* (A ⧸ I ^ 0) := {
        toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
      }
      exact ⟨RingEquiv.ofRingHom φ ψ (by ext; exact Subsingleton.elim _ _)
        (by ext; exact Subsingleton.elim _ _), hφ_mk⟩
    | succ m =>
      let n := m + 1
      have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
      let qA_ring : (A ⧸ I ^ n) →+* (A ⧸ I) :=
        Ideal.quotientMap I (RingHom.id A) (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by omega))
      let qA : (A ⧸ I ^ n) →ₐ[A] (A ⧸ I) := {
        toRingHom := qA_ring
        commutes' := fun _ => rfl
      }
      have hqA_surj : Function.Surjective qA := ideal_pow_factor_surj I n hn
      have hqA_nilp : IsNilpotent (RingHom.ker qA.toRingHom) := ideal_pow_factor_nilpotent I n hn
      let sn : B →ₐ[A] (A ⧸ I ^ n) :=
        Algebra.FormallySmooth.liftOfSurjective s qA hqA_surj hqA_nilp
      have hsn_comp : ∀ b : B, qA (sn b) = s b :=
        Algebra.FormallySmooth.liftOfSurjective_apply s qA hqA_surj hqA_nilp
      have hKn_ker : K ^ n ≤ RingHom.ker sn.toRingHom := by
        have hK_le : K ≤ Ideal.comap sn.toRingHom (RingHom.ker qA.toRingHom) := by
          intro b hb
          change qA (sn b) = 0
          rw [hsn_comp b]
          exact hb
        have hmap : Ideal.map sn.toRingHom (K ^ n) ≤ (RingHom.ker qA.toRingHom) ^ n := by
          rw [Ideal.map_pow]
          refine Ideal.pow_right_mono ?_ n
          rw [Ideal.map_le_iff_le_comap]
          exact hK_le
        have hnil : (RingHom.ker qA.toRingHom) ^ n = ⊥ := by
          have hle : (RingHom.ker qA.toRingHom) ^ n ≤ Ideal.map (Ideal.Quotient.mk (I ^ n)) (I ^ n) := by
            rw [Ideal.map_pow]
            refine Ideal.pow_right_mono ?_ n
            intro z hz
            rcases Ideal.Quotient.mk_surjective z with ⟨a, rfl⟩
            have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
            exact Ideal.mem_map_of_mem _ ha
          have hbot : Ideal.map (Ideal.Quotient.mk (I ^ n)) (I ^ n) = ⊥ := by
            rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
          exact le_bot_iff.mp (hle.trans hbot.le)
        rw [hnil] at hmap
        rw [← Ideal.map_eq_bot_iff_le_ker]
        exact le_bot_iff.mp hmap
      let ψ : (B ⧸ K ^ n) →+* (A ⧸ I ^ n) := Ideal.Quotient.lift (K ^ n) sn.toRingHom hKn_ker
      have hψφ : ψ.comp φ = RingHom.id (A ⧸ I ^ n) := by
        apply Ideal.Quotient.ringHom_ext
        ext a
        change sn (algebraMap A B a) = Ideal.Quotient.mk (I ^ n) a
        exact sn.commutes a
      have hφψ : φ.comp ψ = RingHom.id (B ⧸ K ^ n) := by
        let qB_ring : (B ⧸ K ^ n) →+* (B ⧸ K) :=
          Ideal.quotientMap K (RingHom.id B) (by rw [Ideal.comap_id]; exact Ideal.pow_le_self (by omega))
        let qB : (B ⧸ K ^ n) →ₐ[A] (B ⧸ K) := {
          toRingHom := qB_ring
          commutes' := fun _ => rfl
        }
        have hqB_nilp : IsNilpotent (RingHom.ker qB.toRingHom) := ideal_pow_factor_nilpotent K n hn
        let g1 : B →ₐ[A] (B ⧸ K ^ n) := {
          toRingHom := φ.comp sn.toRingHom
          commutes' := fun a => by
            change φ (sn (algebraMap A B a)) = Ideal.Quotient.mk (K ^ n) (algebraMap A B a)
            rw [sn.commutes a]
            rfl
        }
        let g2 : B →ₐ[A] (B ⧸ K ^ n) := (Ideal.Quotient.mkₐ A (K ^ n)).comp (AlgHom.id A B)
        have hagree : qB.comp g1 = qB.comp g2 := by
          ext b
          change qB_ring (φ (sn b)) = Ideal.Quotient.mk K b
          rcases Ideal.Quotient.mk_surjective (sn b) with ⟨a, ha⟩
          rw [← ha]
          change Ideal.Quotient.mk K (algebraMap A B a) = Ideal.Quotient.mk K b
          rw [Ideal.Quotient.eq]
          change s (algebraMap A B a - b) = 0
          rw [map_sub, s.commutes a, ← hsn_comp b, ← ha]
          exact sub_self _
        have huniq : g1 = g2 := Algebra.FormallyUnramified.lift_unique' qB hqB_nilp g1 g2 hagree
        apply Ideal.Quotient.ringHom_ext
        ext b
        exact AlgHom.congr_fun huniq b
      exact ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, hφ_mk⟩
  have hpart2 : ∀ n : ℕ, ∃ d : (B ⧸ J ^ n) ≃+* ((B ⧸ K ^ n) × (B ⧸ L ^ n)),
      ∀ b : B, d (Ideal.Quotient.mk _ b) = (Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ b) := by
    intro n
    have hcop : IsCoprime (K ^ n) (L ^ n) := (Ideal.isCoprime_iff_sup_eq.mpr h.1).pow
    have hJ_eq : J = K * L := by
      change I.map (algebraMap A B) = RingHom.ker s.toRingHom * L
      rw [← h.2, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr h.1)]
    have hJn : J ^ n = K ^ n ⊓ L ^ n := by
      rw [hJ_eq, mul_pow, Ideal.mul_eq_inf_of_isCoprime hcop]
    let e1 : (B ⧸ J ^ n) ≃+* (B ⧸ (K ^ n ⊓ L ^ n)) := Ideal.quotEquivOfEq hJn
    let e2 : (B ⧸ (K ^ n ⊓ L ^ n)) ≃+* ((B ⧸ K ^ n) × (B ⧸ L ^ n)) :=
      Ideal.quotientInfEquivQuotientProd (K ^ n) (L ^ n) hcop
    refine ⟨e1.trans e2, fun b => ?_⟩
    rfl
  choose en hen using hpart1
  choose dn hdn using hpart2
  have heval_trans : ∀ {R : Type} [CommRing R] (M : Ideal R) {m n : ℕ} (hmn : m ≤ n)
      (w : AdicCompletion M R) (r : R),
      AdicCompletion.evalₐ M n w = Ideal.Quotient.mk (M ^ n) r →
      AdicCompletion.evalₐ M m w = Ideal.Quotient.mk (M ^ m) r := by
    intro R _ M m n hmn w r hr
    have h1 : AdicCompletion.evalₐ M n (algebraMap R (AdicCompletion M R) r - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hr.symm
    have h2 : AdicCompletion.eval M R n (algebraMap R (AdicCompletion M R) r - w) = 0 := by
      rw [← AdicCompletion.factor_evalₐ_eq_eval _ _ (le_of_eq (by rw [smul_eq_mul, Ideal.mul_top]))]
      rw [h1, map_zero]
    have h3 : AdicCompletion.eval M R m (algebraMap R (AdicCompletion M R) r - w) = 0 := by
      have htr := AdicCompletion.transitionMap_comp_eval_apply M R hmn
        (algebraMap R (AdicCompletion M R) r - w)
      rw [AdicCompletion.eval_apply, ← htr]
      change AdicCompletion.transitionMap M R hmn
        (AdicCompletion.eval M R n (algebraMap R (AdicCompletion M R) r - w)) = 0
      rw [h2, map_zero]
    have h4 : AdicCompletion.evalₐ M m (algebraMap R (AdicCompletion M R) r - w) = 0 := by
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (by rw [smul_eq_mul, Ideal.mul_top]))]
      rw [h3, map_zero]
    rw [map_sub, sub_eq_zero] at h4
    exact h4.symm
  let E_toSeq (x : AdicCompletion I A) : AdicCompletion.AdicCauchySequence K B :=
    ⟨fun n => algebraMap A B (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)).choose,
      fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
        have hm := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I m x)).choose_spec
        have hn := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)).choose_spec
        have hsub : (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I m x)).choose -
            (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)).choose ∈ I ^ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hm]
          exact heval_trans I hmn x _ hn.symm
        exact hI_le_K m hsub⟩
  let E_toFun (x : AdicCompletion I A) : AdicCompletion K B := AdicCompletion.mkₐ K (E_toSeq x)
  have hE_to_eval : ∀ (x : AdicCompletion I A) (n : ℕ),
      AdicCompletion.evalₐ K n (E_toFun x) = en n (AdicCompletion.evalₐ I n x) := by
    intro x n
    change AdicCompletion.evalₐ K n (AdicCompletion.mkₐ K (E_toSeq x)) = _
    rw [AdicCompletion.evalₐ_mkₐ]
    have ha := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)).choose_spec
    rw [← ha, hen n]
  let E_to : AdicCompletion I A →+* AdicCompletion K B := {
    toFun := E_toFun
    map_one' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_to_eval, map_one, map_one, map_one]
    map_mul' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_to_eval, map_mul, map_mul, map_mul, hE_to_eval, hE_to_eval]
    map_zero' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_to_eval, map_zero, map_zero, map_zero]
    map_add' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_to_eval, map_add, map_add, map_add, hE_to_eval, hE_to_eval]
  }
  let E_invSeq (y : AdicCompletion K B) : AdicCompletion.AdicCauchySequence I A :=
    ⟨fun n => (Ideal.Quotient.mk_surjective ((en n).symm (AdicCompletion.evalₐ K n y))).choose,
      fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
          map_sub, sub_eq_zero]
        apply (en m).injective
        have hm := (Ideal.Quotient.mk_surjective ((en m).symm (AdicCompletion.evalₐ K m y))).choose_spec
        have hn_spec := (Ideal.Quotient.mk_surjective ((en n).symm (AdicCompletion.evalₐ K n y))).choose_spec
        rw [hm, RingEquiv.apply_symm_apply, hen m]
        have hn : AdicCompletion.evalₐ K n y = Ideal.Quotient.mk (K ^ n) (algebraMap A B
            (Ideal.Quotient.mk_surjective ((en n).symm (AdicCompletion.evalₐ K n y))).choose) := by
          have := congrArg (en n) hn_spec
          rw [RingEquiv.apply_symm_apply, hen n] at this
          exact this.symm
        exact heval_trans K hmn y _ hn⟩
  let E_invFun (y : AdicCompletion K B) : AdicCompletion I A := AdicCompletion.mkₐ I (E_invSeq y)
  have hE_inv_eval : ∀ (y : AdicCompletion K B) (n : ℕ),
      AdicCompletion.evalₐ I n (E_invFun y) = (en n).symm (AdicCompletion.evalₐ K n y) := by
    intro y n
    change AdicCompletion.evalₐ I n (AdicCompletion.mkₐ I (E_invSeq y)) = _
    rw [AdicCompletion.evalₐ_mkₐ]
    exact (Ideal.Quotient.mk_surjective ((en n).symm (AdicCompletion.evalₐ K n y))).choose_spec
  let E_inv : AdicCompletion K B →+* AdicCompletion I A := {
    toFun := E_invFun
    map_one' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_inv_eval, map_one, map_one, map_one]
    map_mul' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_inv_eval, map_mul, map_mul, map_mul, hE_inv_eval, hE_inv_eval]
    map_zero' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_inv_eval, map_zero, map_zero, map_zero]
    map_add' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hE_inv_eval, map_add, map_add, map_add, hE_inv_eval, hE_inv_eval]
  }
  let E : AdicCompletion I A ≃+* AdicCompletion K B := RingEquiv.ofRingHom E_to E_inv
    (RingHom.ext fun y => AdicCompletion.ext_evalₐ (by
      intro n
      change AdicCompletion.evalₐ K n (E_toFun (E_invFun y)) = AdicCompletion.evalₐ K n y
      rw [hE_to_eval, hE_inv_eval, RingEquiv.apply_symm_apply]))
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ (by
      intro n
      change AdicCompletion.evalₐ I n (E_invFun (E_toFun x)) = AdicCompletion.evalₐ I n x
      rw [hE_inv_eval, hE_to_eval, RingEquiv.symm_apply_apply]))
  have hJL : J ≤ L := by
    change I.map (algebraMap A B) ≤ L
    rw [← h.2]
    exact inf_le_right
  let D_to1Seq (x : AdicCompletion J B) : AdicCompletion.AdicCauchySequence K B :=
    ⟨fun n => (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose,
      fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hm := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)).choose_spec
        have hn := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose_spec
        have hsub : (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)).choose -
            (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose ∈ J ^ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hm]
          exact heval_trans J hmn x _ hn.symm
        exact Ideal.pow_right_mono hJK m hsub⟩
  let D_to1Fun (x : AdicCompletion J B) : AdicCompletion K B := AdicCompletion.mkₐ K (D_to1Seq x)
  have hD_to1_eval : ∀ (x : AdicCompletion J B) (n : ℕ),
      AdicCompletion.evalₐ K n (D_to1Fun x) = (dn n (AdicCompletion.evalₐ J n x)).1 := by
    intro x n
    change AdicCompletion.evalₐ K n (AdicCompletion.mkₐ K (D_to1Seq x)) = _
    rw [AdicCompletion.evalₐ_mkₐ]
    have hb := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose_spec
    rw [← hb, hdn n]
  let D_to2Seq (x : AdicCompletion J B) : AdicCompletion.AdicCauchySequence L B :=
    ⟨fun n => (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose,
      fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hm := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)).choose_spec
        have hn := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose_spec
        have hsub : (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)).choose -
            (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose ∈ J ^ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hm]
          exact heval_trans J hmn x _ hn.symm
        exact Ideal.pow_right_mono hJL m hsub⟩
  let D_to2Fun (x : AdicCompletion J B) : AdicCompletion L B := AdicCompletion.mkₐ L (D_to2Seq x)
  have hD_to2_eval : ∀ (x : AdicCompletion J B) (n : ℕ),
      AdicCompletion.evalₐ L n (D_to2Fun x) = (dn n (AdicCompletion.evalₐ J n x)).2 := by
    intro x n
    change AdicCompletion.evalₐ L n (AdicCompletion.mkₐ L (D_to2Seq x)) = _
    rw [AdicCompletion.evalₐ_mkₐ]
    have hb := (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)).choose_spec
    rw [← hb, hdn n]
  let D_to1 : AdicCompletion J B →+* AdicCompletion K B := {
    toFun := D_to1Fun
    map_one' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to1_eval, map_one, map_one, Prod.fst_one, map_one]
    map_mul' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to1_eval, map_mul, map_mul, Prod.fst_mul, map_mul, hD_to1_eval, hD_to1_eval]
    map_zero' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to1_eval, map_zero, map_zero, Prod.fst_zero, map_zero]
    map_add' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to1_eval, map_add, map_add, Prod.fst_add, map_add, hD_to1_eval, hD_to1_eval]
  }
  let D_to2 : AdicCompletion J B →+* AdicCompletion L B := {
    toFun := D_to2Fun
    map_one' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to2_eval, map_one, map_one, Prod.snd_one, map_one]
    map_mul' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to2_eval, map_mul, map_mul, Prod.snd_mul, map_mul, hD_to2_eval, hD_to2_eval]
    map_zero' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to2_eval, map_zero, map_zero, Prod.snd_zero, map_zero]
    map_add' := fun x y => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_to2_eval, map_add, map_add, Prod.snd_add, map_add, hD_to2_eval, hD_to2_eval]
  }
  let D_to : AdicCompletion J B →+* (AdicCompletion K B × AdicCompletion L B) :=
    RingHom.prod D_to1 D_to2
  let D_invSeq (p : AdicCompletion K B × AdicCompletion L B) :
      AdicCompletion.AdicCauchySequence J B :=
    ⟨fun n => (Ideal.Quotient.mk_surjective
        ((dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2))).choose,
      fun {m n} hmn => by
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem,
          map_sub, sub_eq_zero]
        apply (dn m).injective
        have hm := (Ideal.Quotient.mk_surjective
          ((dn m).symm (AdicCompletion.evalₐ K m p.1, AdicCompletion.evalₐ L m p.2))).choose_spec
        have hn := (Ideal.Quotient.mk_surjective
          ((dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2))).choose_spec
        rw [hm, RingEquiv.apply_symm_apply, hdn m]
        have hpair : (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2) =
            (Ideal.Quotient.mk (K ^ n) (Ideal.Quotient.mk_surjective
              ((dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2))).choose,
             Ideal.Quotient.mk (L ^ n) (Ideal.Quotient.mk_surjective
              ((dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2))).choose) := by
          have := congrArg (dn n) hn
          rw [RingEquiv.apply_symm_apply, hdn n] at this
          exact this.symm
        exact Prod.ext
          (heval_trans K hmn p.1 _ (Prod.mk.inj hpair).1)
          (heval_trans L hmn p.2 _ (Prod.mk.inj hpair).2)⟩
  let D_invFun (p : AdicCompletion K B × AdicCompletion L B) : AdicCompletion J B :=
    AdicCompletion.mkₐ J (D_invSeq p)
  have hD_inv_eval : ∀ (p : AdicCompletion K B × AdicCompletion L B) (n : ℕ),
      AdicCompletion.evalₐ J n (D_invFun p) =
        (dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2) := by
    intro p n
    change AdicCompletion.evalₐ J n (AdicCompletion.mkₐ J (D_invSeq p)) = _
    rw [AdicCompletion.evalₐ_mkₐ]
    exact (Ideal.Quotient.mk_surjective
      ((dn n).symm (AdicCompletion.evalₐ K n p.1, AdicCompletion.evalₐ L n p.2))).choose_spec
  let D_inv : (AdicCompletion K B × AdicCompletion L B) →+* AdicCompletion J B := {
    toFun := D_invFun
    map_one' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_inv_eval, Prod.fst_one, Prod.snd_one, map_one, map_one]
      have h1 : ((1 : B ⧸ K ^ n), (1 : B ⧸ L ^ n)) = 1 := rfl
      rw [h1, map_one, map_one]
    map_mul' := fun p q => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_inv_eval, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul,
        ← Prod.mk_mul_mk, map_mul, map_mul, hD_inv_eval, hD_inv_eval]
    map_zero' := by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_inv_eval, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
      have h0 : ((0 : B ⧸ K ^ n), (0 : B ⧸ L ^ n)) = 0 := rfl
      rw [h0, map_zero, map_zero]
    map_add' := fun p q => by
      apply AdicCompletion.ext_evalₐ; intro n
      rw [hD_inv_eval, Prod.fst_add, Prod.snd_add, map_add, map_add,
        ← Prod.mk_add_mk, map_add, map_add, hD_inv_eval, hD_inv_eval]
  }
  let D : AdicCompletion J B ≃+* (AdicCompletion K B × AdicCompletion L B) :=
    RingEquiv.ofRingHom D_to D_inv
      (RingHom.ext fun p => Prod.ext
        (AdicCompletion.ext_evalₐ (by
          intro n
          change AdicCompletion.evalₐ K n (D_to1Fun (D_invFun p)) = AdicCompletion.evalₐ K n p.1
          rw [hD_to1_eval, hD_inv_eval, RingEquiv.apply_symm_apply]))
        (AdicCompletion.ext_evalₐ (by
          intro n
          change AdicCompletion.evalₐ L n (D_to2Fun (D_invFun p)) = AdicCompletion.evalₐ L n p.2
          rw [hD_to2_eval, hD_inv_eval, RingEquiv.apply_symm_apply])))
      (RingHom.ext fun x => AdicCompletion.ext_evalₐ (by
        intro n
        change AdicCompletion.evalₐ J n (D_invFun (D_to1Fun x, D_to2Fun x)) =
          AdicCompletion.evalₐ J n x
        rw [hD_inv_eval, hD_to1_eval, hD_to2_eval, Prod.mk.eta, RingEquiv.symm_apply_apply]))
  refine ⟨fun n => ⟨en n, hen n⟩, fun n => ⟨dn n, hdn n⟩, ⟨E, fun x n a ha => ?_⟩,
    ⟨D, fun x n b hb => ?_⟩⟩
  · change AdicCompletion.evalₐ K n (E_toFun x) = Ideal.Quotient.mk (K ^ n) (algebraMap A B a)
    rw [hE_to_eval, ha, hen n a]
  · constructor
    · change AdicCompletion.evalₐ K n (D_to1Fun x) = Ideal.Quotient.mk (K ^ n) b
      rw [hD_to1_eval, hb, hdn n b]
    · change AdicCompletion.evalₐ L n (D_to2Fun x) = Ideal.Quotient.mk (L ^ n) b
      rw [hD_to2_eval, hb, hdn n b]

end Liuxiv.SelectedGraphCompletion
