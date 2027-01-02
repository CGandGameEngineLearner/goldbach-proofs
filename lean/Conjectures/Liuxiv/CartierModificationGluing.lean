import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section
namespace Liuxiv.CartierModificationGluing
open scoped TensorProduct

variable {R : Type} [CommRing R] (t : R)

abbrev Hat := AdicCompletion (Ideal.span {t}) R

private theorem ideal_span_pow (n : ℕ) :
    (Ideal.span ({t} : Set R)) ^ n = Ideal.span ({t ^ n} : Set R) := by
  rw [Ideal.span_singleton_pow]

private theorem mem_span_pow_iff (n : ℕ) (r : R) :
    r ∈ (Ideal.span ({t} : Set R)) ^ n ↔ ∃ q : R, r = t ^ n * q := by
  rw [ideal_span_pow, Ideal.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨q, hq⟩⟩

private theorem evalₐ_transition {m n : ℕ} (hmn : m ≤ n) (w : Hat t) (r : R)
    (hr : Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ n) r =
      AdicCompletion.evalₐ (Ideal.span {t}) n w) :
    Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ m) r =
      AdicCompletion.evalₐ (Ideal.span {t}) m w := by
  have hle : (Ideal.span ({t} : Set R)) ^ n ≤ (Ideal.span ({t} : Set R)) ^ m :=
    Ideal.pow_le_pow_right hmn
  have h1 : AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap R (Hat t) r - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hr
  have h2 : AdicCompletion.eval (Ideal.span {t}) R n (algebraMap R (Hat t) r - w) = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval _ _ (le_of_eq (by rw [smul_eq_mul, Ideal.mul_top]))]
    rw [h1, map_zero]
  have h3 : AdicCompletion.eval (Ideal.span {t}) R m (algebraMap R (Hat t) r - w) = 0 := by
    have htr := AdicCompletion.transitionMap_comp_eval_apply (Ideal.span {t}) R hmn
      (algebraMap R (Hat t) r - w)
    rw [AdicCompletion.eval_apply, ← htr]
    change AdicCompletion.transitionMap (Ideal.span {t}) R hmn
      (AdicCompletion.eval (Ideal.span {t}) R n (algebraMap R (Hat t) r - w)) = 0
    rw [h2, map_zero]
  have h4 : AdicCompletion.evalₐ (Ideal.span {t}) m (algebraMap R (Hat t) r - w) = 0 := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (by rw [smul_eq_mul, Ideal.mul_top]))]
    rw [h3, map_zero]
  rw [map_sub, sub_eq_zero] at h4
  exact h4

private theorem hat_eval_one_zero_dvd (ht : IsRegular t) (w : Hat t)
    (hw : AdicCompletion.evalₐ (Ideal.span {t}) 1 w = 0) :
    ∃ c : Hat t, w = algebraMap R (Hat t) t * c := by
  classical
  have hlift : ∀ k : ℕ, ∃ r : R,
      Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (k + 1)) r =
        AdicCompletion.evalₐ (Ideal.span {t}) (k + 1) w := fun k =>
    Ideal.Quotient.mk_surjective _
  choose r hr using hlift
  have hdvd : ∀ k : ℕ, ∃ c : R, r k = t * c := by
    intro k
    have h1 : Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ 1) (r k) = 0 := by
      rw [evalₐ_transition t (Nat.succ_le_succ (Nat.zero_le k)) w (r k) (hr k), hw]
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at h1
    exact h1
  choose c hc using hdvd
  have hcompat : ∀ {m n : ℕ} (_ : m ≤ n),
      c m ≡ c n [SMOD ((Ideal.span ({t} : Set R)) ^ m • (⊤ : Submodule R R))] := by
    intro m n hmn
    have htrans : Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (m + 1)) (r n) =
        Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (m + 1)) (r m) := by
      rw [evalₐ_transition t (Nat.succ_le_succ hmn) w (r n) (hr n), ← hr m]
    have hmem : r n - r m ∈ (Ideal.span ({t} : Set R)) ^ (m + 1) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact htrans
    rw [mem_span_pow_iff] at hmem
    obtain ⟨q, hq⟩ := hmem
    rw [hc n, hc m, ← mul_sub, pow_succ', mul_assoc] at hq
    have hsub : c n - c m = t ^ m * q := ht.left hq
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff]
    exact ⟨-q, by rw [← neg_sub, hsub, mul_neg]⟩
  let seq : AdicCompletion.AdicCauchySequence (Ideal.span ({t} : Set R)) R :=
    ⟨c, fun hmn => hcompat hmn⟩
  let cHat : Hat t := AdicCompletion.mkₐ (Ideal.span {t}) seq
  refine ⟨cHat, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro k
  rw [map_mul, AdicCompletion.evalₐ_mkₐ]
  cases k with
  | zero =>
    have hsub : Subsingleton (R ⧸ (Ideal.span ({t} : Set R)) ^ 0) := by
      rw [pow_zero]
      exact Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
    exact Subsingleton.elim _ _
  | succ k =>
    rw [← hr k, hc k]
    change Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (k + 1)) (t * c k) =
      Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (k + 1)) t *
      Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (k + 1)) (c (k + 1))
    rw [← map_mul, Ideal.Quotient.eq]
    have hstep := hcompat (Nat.le_succ k)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff] at hstep
    obtain ⟨q, hq⟩ := hstep
    rw [mem_span_pow_iff]
    refine ⟨q, ?_⟩
    calc t * c k - t * c (k + 1)
        = t * (c k - c (k + 1)) := by ring
      _ = t * (t ^ k * q) := by rw [hq]
      _ = t ^ (k + 1) * q := by rw [pow_succ']; ring

private theorem hat_eval_zero_dvd (ht : IsRegular t) :
    ∀ (n : ℕ) (w : Hat t), AdicCompletion.evalₐ (Ideal.span {t}) n w = 0 →
      ∃ c : Hat t, w = (algebraMap R (Hat t) t) ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro w _
    exact ⟨w, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    intro w hw
    have hw1 : AdicCompletion.evalₐ (Ideal.span {t}) 1 w = 0 := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1) w)
      have h1 := evalₐ_transition t (Nat.succ_le_succ (Nat.zero_le n)) w r hr
      rw [hw] at hr
      rw [Ideal.Quotient.eq_zero_iff_mem] at hr
      have hr1 : r ∈ (Ideal.span ({t} : Set R)) ^ 1 :=
        Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le n)) hr
      rw [← h1, Ideal.Quotient.eq_zero_iff_mem]
      exact hr1
    obtain ⟨w₁, hw₁⟩ := hat_eval_one_zero_dvd t ht w hw1
    have hw₁n : AdicCompletion.evalₐ (Ideal.span {t}) n w₁ = 0 := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1) w₁)
      have htrans := evalₐ_transition t (Nat.le_succ n) w₁ r hr
      have hw0 : Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (n + 1)) (t * r) = 0 := by
        rw [map_mul, hr]
        have := congrArg (AdicCompletion.evalₐ (Ideal.span {t}) (n + 1)) hw₁
        rw [map_mul, hw] at this
        exact this.symm
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_pow_iff] at hw0
      obtain ⟨q, hq⟩ := hw0
      rw [pow_succ', mul_assoc] at hq
      have hrq : r = t ^ n * q := ht.left hq
      rw [← htrans, Ideal.Quotient.eq_zero_iff_mem, mem_span_pow_iff]
      exact ⟨q, hrq⟩
    obtain ⟨c, hc⟩ := ih w₁ hw₁n
    refine ⟨c, ?_⟩
    rw [hw₁, hc, pow_succ', mul_assoc]

private theorem hat_isRegular (ht : IsRegular t) : IsRegular (algebraMap R (Hat t) t) := by
  have hleft : IsLeftRegular (algebraMap R (Hat t) t) := by
    intro c₁ c₂ h
    have hsub : algebraMap R (Hat t) t * (c₁ - c₂) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact h
    apply sub_eq_zero.mp
    apply AdicCompletion.ext_evalₐ
    intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalₐ (Ideal.span {t}) (k + 1) (c₁ - c₂))
    have htrans := evalₐ_transition t (Nat.le_succ k) (c₁ - c₂) r hr
    have htr : Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ (k + 1)) (t * r) = 0 := by
      rw [map_mul, hr]
      have h2 := congrArg (AdicCompletion.evalₐ (Ideal.span {t}) (k + 1)) hsub
      rw [map_mul, map_zero] at h2
      exact h2
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_pow_iff] at htr
    obtain ⟨q, hq⟩ := htr
    rw [pow_succ', mul_assoc] at hq
    have hrq : r = t ^ k * q := ht.left hq
    rw [map_zero, ← htrans, Ideal.Quotient.eq_zero_iff_mem, mem_span_pow_iff]
    exact ⟨q, hrq⟩
  exact ⟨hleft, fun a b hab => hleft (by dsimp only at hab ⊢; rw [mul_comm, hab, mul_comm])⟩

variable (U P : Type) [CommRing U] [CommRing P] [Algebra R U] [Algebra R P]
    [Algebra (Hat t) P] [IsScalarTower R (Hat t) P]

theorem square [IsLocalization.Away t U] [IsLocalization.Away (algebraMap R (Hat t) t) P]
    (ht : IsRegular t) :
    (∃! f : U →ₐ[R] P, ∀ r : R, f (algebraMap R U r) = algebraMap R P r) ∧
    ∀ f : U →ₐ[R] P,
      (∀ z : P, ∃ u : U, ∃ c : Hat t, z = f u - algebraMap (Hat t) P c) ∧
      ∀ u : U, ∀ c : Hat t, f u = algebraMap (Hat t) P c →
        ∃! r : R, algebraMap R U r = u ∧ algebraMap R (Hat t) r = c := by
  have htUnit : IsUnit (algebraMap R P t) := by
    rw [IsScalarTower.algebraMap_apply R (Hat t) P]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap R (Hat t) t)
  have hU_inj : Function.Injective (algebraMap R U) :=
    IsLocalization.injective U (Submonoid.powers_le.mpr (IsRegular.mem_nonZeroDivisors ht))
  have hHat_inj : Function.Injective (algebraMap (Hat t) P) :=
    IsLocalization.injective P
      (Submonoid.powers_le.mpr (IsRegular.mem_nonZeroDivisors (hat_isRegular t ht)))
  constructor
  · let f₀ : U →ₐ[R] P :=
      { IsLocalization.Away.lift t htUnit with
        commutes' := fun r => IsLocalization.Away.lift_eq t htUnit r }
    refine ⟨f₀, fun r => IsLocalization.Away.lift_eq t htUnit r, fun g _ => ?_⟩
    exact IsLocalization.algHom_ext (Submonoid.powers t) (AlgHom.ext fun r => by
      change g (algebraMap R U r) = f₀ (algebraMap R U r)
      rw [g.commutes, f₀.commutes])
  · intro f
    have hft : f (algebraMap R U t) = algebraMap (Hat t) P (algebraMap R (Hat t) t) := by
      rw [f.commutes, IsScalarTower.algebraMap_apply R (Hat t) P]
    constructor
    · intro z
      obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hz⟩ :=
        IsLocalization.surj (Submonoid.powers (algebraMap R (Hat t) t)) z
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {t}) n y)
      have hdiff0 : AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap R (Hat t) r - y) = 0 := by
        rw [map_sub, ← hr]
        exact sub_self _
      obtain ⟨c, hc⟩ := hat_eval_zero_dvd t ht n (algebraMap R (Hat t) r - y) hdiff0
      have hy : y = algebraMap R (Hat t) r - (algebraMap R (Hat t) t) ^ n * c := by
        rw [← hc]
        abel
      let u : U := IsLocalization.mk' U r ⟨t ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers t) n⟩
      refine ⟨u, c, ?_⟩
      have htnUnit : IsUnit ((algebraMap (Hat t) P (algebraMap R (Hat t) t)) ^ n) :=
        (IsLocalization.Away.algebraMap_isUnit (algebraMap R (Hat t) t)).pow n
      apply htnUnit.mul_right_cancel
      have hfu : f u * (algebraMap (Hat t) P (algebraMap R (Hat t) t)) ^ n =
          algebraMap (Hat t) P (algebraMap R (Hat t) r) := by
        have hu : u * algebraMap R U (t ^ n) = algebraMap R U r := by
          rw [mul_comm]
          exact IsLocalization.mk'_spec' U r ⟨t ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers t) n⟩
        have hfu' := congrArg f hu
        rw [map_mul, map_pow, map_pow, f.commutes, f.commutes,
          IsScalarTower.algebraMap_apply R (Hat t) P,
          IsScalarTower.algebraMap_apply R (Hat t) P] at hfu'
        exact hfu'
      calc z * (algebraMap (Hat t) P (algebraMap R (Hat t) t)) ^ n
          = algebraMap (Hat t) P y := by
            simpa only [map_pow] using hz
        _ = algebraMap (Hat t) P (algebraMap R (Hat t) r) -
              (algebraMap (Hat t) P (algebraMap R (Hat t) t)) ^ n * algebraMap (Hat t) P c := by
            rw [hy, map_sub, map_mul, map_pow]
        _ = (f u - algebraMap (Hat t) P c) *
              (algebraMap (Hat t) P (algebraMap R (Hat t) t)) ^ n := by
            rw [sub_mul, hfu, mul_comm (algebraMap (Hat t) P c)]
    · intro u c huc
      obtain ⟨⟨r₀, ⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers t) u
      have hEq : algebraMap (Hat t) P (algebraMap R (Hat t) r₀) =
          algebraMap (Hat t) P ((algebraMap R (Hat t) t) ^ n * c) := by
        have h1 := congrArg f hu
        dsimp only at h1
        rw [map_mul, huc, map_pow, map_pow, hft, f.commutes,
          IsScalarTower.algebraMap_apply R (Hat t) P] at h1
        rw [map_mul, map_pow, mul_comm]
        exact h1.symm
      have hHatEq : algebraMap R (Hat t) r₀ = (algebraMap R (Hat t) t) ^ n * c :=
        hHat_inj hEq
      have heval : AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap R (Hat t) r₀) = 0 := by
        rw [hHatEq, map_mul, map_pow]
        have ht0 : (AdicCompletion.evalₐ (Ideal.span {t}) n (algebraMap R (Hat t) t)) ^ n = 0 := by
          change (Ideal.Quotient.mk ((Ideal.span ({t} : Set R)) ^ n) t) ^ n = 0
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_span_pow_iff]
          exact ⟨1, (mul_one _).symm⟩
        rw [ht0, zero_mul]
      have hr₀mem : r₀ ∈ (Ideal.span ({t} : Set R)) ^ n := by
        rwa [← Ideal.Quotient.eq_zero_iff_mem]
      rw [mem_span_pow_iff] at hr₀mem
      obtain ⟨r, hr⟩ := hr₀mem
      have hru : algebraMap R U r = u := by
        have htnU : IsUnit (algebraMap R U (t ^ n)) := by
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit t).pow n
        apply htnU.mul_right_cancel
        rw [← map_mul, mul_comm r, ← hr]
        exact hu.symm
      have hrc : algebraMap R (Hat t) r = c := by
        have hreg := (hat_isRegular t ht).pow n
        apply hreg.left
        dsimp only
        rw [← map_pow, ← map_mul, ← hr, hHatEq, map_pow]
      refine ⟨r, ⟨hru, hrc⟩, fun r' ⟨hr'u, _⟩ => hU_inj (hr'u.trans hru.symm)⟩

variable (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem flatSquare [IsLocalization.Away t U] [IsLocalization.Away (algebraMap R (Hat t) t) P]
    [Module.Flat R B] (ht : IsRegular t) (f : U →ₐ[R] P) :
    Function.Injective (fun b : B => (1 : U) ⊗ₜ[R] b) ∧
    ∀ u : U ⊗[R] B, ∀ c : Hat t ⊗[R] B,
      Algebra.TensorProduct.map f (AlgHom.id R B) u =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R B) c →
      ∃! b : B, u = 1 ⊗ₜ[R] b ∧ c = 1 ⊗ₜ[R] b := by
  have hsq := (square t U P ht).2 f
  have hU_inj : Function.Injective (algebraMap R U) :=
    IsLocalization.injective U (Submonoid.powers_le.mpr (IsRegular.mem_nonZeroDivisors ht))
  have h1_inj : Function.Injective (fun b : B => (1 : U) ⊗ₜ[R] b) := by
    have hmap := Module.Flat.rTensor_preserves_injective_linearMap
      (M := B) (Algebra.linearMap R U) hU_inj
    intro b₁ b₂ hb
    have h' : LinearMap.rTensor B (Algebra.linearMap R U) ((1 : R) ⊗ₜ[R] b₁) =
        LinearMap.rTensor B (Algebra.linearMap R U) ((1 : R) ⊗ₜ[R] b₂) := by
      simpa only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one] using hb
    have heq := hmap h'
    have hlin := congrArg (TensorProduct.lid R B) heq
    simpa only [TensorProduct.lid_tmul, one_smul] using hlin
  refine ⟨h1_inj, fun u c huc => ?_⟩
  let g₁ : R →ₗ[R] U × Hat t := (Algebra.linearMap R U).prod (Algebra.linearMap R (Hat t))
  let g₂ : U × Hat t →ₗ[R] P := f.toLinearMap.comp (LinearMap.fst R U (Hat t)) -
    (IsScalarTower.toAlgHom R (Hat t) P).toLinearMap.comp (LinearMap.snd R U (Hat t))
  have hexact : Function.Exact g₁ g₂ := by
    intro ⟨u₀, c₀⟩
    simp only [Set.mem_range, g₁, g₂, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', sub_eq_zero]
    constructor
    · intro h
      obtain ⟨r, hr, _⟩ := hsq.2 u₀ c₀ h
      exact ⟨r, Prod.ext hr.1 hr.2⟩
    · rintro ⟨r, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      change f (algebraMap R U r) = algebraMap (Hat t) P (algebraMap R (Hat t) r)
      rw [f.commutes, IsScalarTower.algebraMap_apply R (Hat t) P]
  have hexactB : Function.Exact (g₁.rTensor B) (g₂.rTensor B) :=
    Module.Flat.rTensor_exact B hexact
  let prodTo : (U × Hat t) ⊗[R] B →ₗ[R] (U ⊗[R] B) × (Hat t ⊗[R] B) :=
    (LinearMap.rTensor B (LinearMap.fst R U (Hat t))).prod
      (LinearMap.rTensor B (LinearMap.snd R U (Hat t)))
  let prodInv : (U ⊗[R] B) × (Hat t ⊗[R] B) →ₗ[R] (U × Hat t) ⊗[R] B :=
    (LinearMap.rTensor B (LinearMap.inl R U (Hat t))).comp
        (LinearMap.fst R (U ⊗[R] B) (Hat t ⊗[R] B)) +
      (LinearMap.rTensor B (LinearMap.inr R U (Hat t))).comp
        (LinearMap.snd R (U ⊗[R] B) (Hat t ⊗[R] B))
  have hprod_to_tmul : ∀ (u₀ : U) (c₀ : Hat t) (b : B),
      prodTo ((u₀, c₀) ⊗ₜ[R] b) = (u₀ ⊗ₜ[R] b, c₀ ⊗ₜ[R] b) := fun _ _ _ => rfl
  have hprod_inv_to : prodInv.comp prodTo = LinearMap.id := by
    apply TensorProduct.ext'
    rintro ⟨u₀, c₀⟩ b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hprod_to_tmul, prodInv, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.rTensor_tmul, LinearMap.inl_apply,
      LinearMap.inr_apply, ← TensorProduct.add_tmul, Prod.mk_add_mk, add_zero, zero_add]
  have hprod_to_inv : prodTo.comp prodInv = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u₁, c₁⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, prodInv, LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_add]
    have h1 : prodTo (LinearMap.rTensor B (LinearMap.inl R U (Hat t)) u₁) = (u₁, 0) := by
      induction u₁ using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.mk_add_mk, add_zero]
      | tmul u₀ b =>
        simp only [LinearMap.rTensor_tmul, LinearMap.inl_apply, hprod_to_tmul,
          TensorProduct.zero_tmul]
    have h2 : prodTo (LinearMap.rTensor B (LinearMap.inr R U (Hat t)) c₁) = (0, c₁) := by
      induction c₁ using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.mk_add_mk, add_zero]
      | tmul c₀ b =>
        simp only [LinearMap.rTensor_tmul, LinearMap.inr_apply, hprod_to_tmul,
          TensorProduct.zero_tmul]
    rw [h1, h2, Prod.mk_add_mk, add_zero, zero_add]
  let prodEquiv : (U × Hat t) ⊗[R] B ≃ₗ[R] (U ⊗[R] B) × (Hat t ⊗[R] B) :=
    LinearEquiv.ofLinearMap prodTo prodInv hprod_to_inv hprod_inv_to
  let x : (U × Hat t) ⊗[R] B := prodEquiv.symm (u, c)
  have hg2x : g₂.rTensor B x = 0 := by
    have hcomp : g₂.rTensor B =
        ((Algebra.TensorProduct.map f (AlgHom.id R B)).toLinearMap.comp
          (LinearMap.fst R (U ⊗[R] B) (Hat t ⊗[R] B)) -
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R B)).toLinearMap.comp
          (LinearMap.snd R (U ⊗[R] B) (Hat t ⊗[R] B))).comp prodEquiv.toLinearMap := by
      apply TensorProduct.ext'
      rintro ⟨u₀, c₀⟩ b
      change (g₂ (u₀, c₀)) ⊗ₜ[R] b =
        (Algebra.TensorProduct.map f (AlgHom.id R B)) (prodTo ((u₀, c₀) ⊗ₜ[R] b)).1 -
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R B))
          (prodTo ((u₀, c₀) ⊗ₜ[R] b)).2
      simp only [hprod_to_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, g₂,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        AlgHom.toLinearMap_apply, TensorProduct.sub_tmul]
    rw [hcomp, LinearMap.comp_apply, LinearEquiv.coe_coe, prodEquiv.apply_symm_apply]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      AlgHom.toLinearMap_apply, sub_eq_zero]
    exact huc
  obtain ⟨y, hy⟩ := (hexactB x).mp hg2x
  let b : B := TensorProduct.lid R B y
  have hyb : y = (1 : R) ⊗ₜ[R] b := by
    simpa only [b, TensorProduct.lid_symm_apply] using ((TensorProduct.lid R B).symm_apply_apply y).symm
  have hpair : prodEquiv (g₁.rTensor B ((1 : R) ⊗ₜ[R] b)) = (u, c) := by
    rw [← hyb, hy, prodEquiv.apply_symm_apply]
  have hpair_eval : prodEquiv (g₁.rTensor B ((1 : R) ⊗ₜ[R] b)) = (1 ⊗ₜ[R] b, 1 ⊗ₜ[R] b) := by
    change prodTo ((algebraMap R U 1, algebraMap R (Hat t) 1) ⊗ₜ[R] b) = (1 ⊗ₜ[R] b, 1 ⊗ₜ[R] b)
    rw [map_one, map_one, hprod_to_tmul]
  rw [hpair_eval, Prod.mk.injEq] at hpair
  refine ⟨b, ⟨hpair.1.symm, hpair.2.symm⟩, fun b' ⟨hb'u, _⟩ => ?_⟩
  exact h1_inj (hb'u.symm.trans hpair.1.symm)

theorem glue [IsLocalization.Away t U] [IsLocalization.Away (algebraMap R (Hat t) t) P]
    [Module.Flat R A] [Module.Flat R B] (ht : IsRegular t) (f : U →ₐ[R] P)
    (e : (U ⊗[R] A) ≃ₐ[U] (U ⊗[R] B))
    (d : (Hat t ⊗[R] A) ≃ₐ[Hat t] (Hat t ⊗[R] B)) :
    (∀ a : A, Algebra.TensorProduct.map f (AlgHom.id R B) (e (1 ⊗ₜ[R] a)) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R B)
        (d (1 ⊗ₜ[R] a))) ↔
    ∃! g : A ≃ₐ[R] B, ∀ a : A,
      e (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] g a ∧ d (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] g a := by
  have hB := flatSquare t U P B ht f
  have hA := flatSquare t U P A ht f
  constructor
  · intro hcompat
    have hex : ∀ a : A, ∃! b : B, e (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] b ∧ d (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] b :=
      fun a => hB.2 _ _ (hcompat a)
    choose gFun hgSpec hgUniq using hex
    have hcompat_inv : ∀ b : B,
        Algebra.TensorProduct.map f (AlgHom.id R A) (e.symm (1 ⊗ₜ[R] b)) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R A)
          (d.symm (1 ⊗ₜ[R] b)) := by
      intro b
      let fMapA := Algebra.TensorProduct.map f (AlgHom.id R A)
      let fMapB := Algebra.TensorProduct.map f (AlgHom.id R B)
      let pMapA := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R A)
      let pMapB := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R (Hat t) P) (AlgHom.id R B)
      let toP : (P ⊗[R] A) →ₐ[R] (P ⊗[R] B) :=
        Algebra.TensorProduct.lift
          (Algebra.TensorProduct.includeLeft : P →ₐ[R] P ⊗[R] B)
          (fMapB.comp ((e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
          (fun _ _ => mul_comm _ _)
      let invP : (P ⊗[R] B) →ₐ[R] (P ⊗[R] A) :=
        Algebra.TensorProduct.lift
          (Algebra.TensorProduct.includeLeft : P →ₐ[R] P ⊗[R] A)
          (fMapA.comp ((e.symm.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))
          (fun _ _ => mul_comm _ _)
      have htoP_tmul : ∀ (p : P) (a : A),
          toP (p ⊗ₜ[R] a) = (p ⊗ₜ[R] (1 : B)) * fMapB (e (1 ⊗ₜ[R] a)) := fun p a =>
        Algebra.TensorProduct.lift_tmul _ _ _ p a
      have hinvP_tmul : ∀ (p : P) (b : B),
          invP (p ⊗ₜ[R] b) = (p ⊗ₜ[R] (1 : A)) * fMapA (e.symm (1 ⊗ₜ[R] b)) := fun p b =>
        Algebra.TensorProduct.lift_tmul _ _ _ p b
      have htoP_fMap : ∀ w : U ⊗[R] A, toP (fMapA w) = fMapB (e w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | tmul u a =>
          have heu : e (u ⊗ₜ[R] a) = (u ⊗ₜ[R] (1 : B)) * e (1 ⊗ₜ[R] a) := by
            have h1 : u ⊗ₜ[R] a = u • ((1 : U) ⊗ₜ[R] a) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [h1, map_smul]
            change u • e (1 ⊗ₜ[R] a) = _
            rw [Algebra.smul_def]
            rfl
          rw [heu, map_mul]
          simp only [fMapA, fMapB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, htoP_tmul]
      have htoP_pMap : ∀ w : Hat t ⊗[R] A, toP (pMapA w) = pMapB (d w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | tmul c a =>
          have hdc : d (c ⊗ₜ[R] a) = (c ⊗ₜ[R] (1 : B)) * d (1 ⊗ₜ[R] a) := by
            have h1 : c ⊗ₜ[R] a = (c ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] a) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
            rw [h1, map_mul]
            have hc1 : d (c ⊗ₜ[R] (1 : A)) = c ⊗ₜ[R] (1 : B) := d.commutes c
            rw [hc1]
          rw [hdc, map_mul]
          simp only [pMapA, pMapB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, htoP_tmul]
          rw [hcompat a]
      have htoP_inj : Function.Injective toP := by
        apply Function.LeftInverse.injective (g := invP)
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul p a =>
          rw [htoP_tmul, (hgSpec a).1]
          simp only [fMapB, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hinvP_tmul]
          have heinv : e.symm (1 ⊗ₜ[R] gFun a) = 1 ⊗ₜ[R] a := by
            rw [← (hgSpec a).1, e.symm_apply_apply]
          rw [heinv]
          simp only [fMapA, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 : toP (fMapA (e.symm (1 ⊗ₜ[R] b))) = 1 ⊗ₜ[R] b := by
        rw [htoP_fMap, e.apply_symm_apply]
        simp only [fMapB, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      have h2 : toP (pMapA (d.symm (1 ⊗ₜ[R] b))) = 1 ⊗ₜ[R] b := by
        rw [htoP_pMap, d.apply_symm_apply]
        simp only [pMapB, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      exact htoP_inj (h1.trans h2.symm)
    have hexInv : ∀ b : B, ∃! a : A,
        e.symm (1 ⊗ₜ[R] b) = 1 ⊗ₜ[R] a ∧ d.symm (1 ⊗ₜ[R] b) = 1 ⊗ₜ[R] a :=
      fun b => hA.2 _ _ (hcompat_inv b)
    choose gInv hgInvSpec _ using hexInv
    let g : A ≃ₐ[R] B :=
      { toFun := gFun
        invFun := gInv
        left_inv := fun a => by
          apply hA.1
          dsimp only
          rw [← (hgInvSpec (gFun a)).1, ← (hgSpec a).1, e.symm_apply_apply]
        right_inv := fun b => by
          apply hB.1
          dsimp only
          rw [← (hgSpec (gInv b)).1, ← (hgInvSpec b).1, e.apply_symm_apply]
        map_mul' := fun a₁ a₂ => by
          apply hB.1
          calc (1 : U) ⊗ₜ[R] gFun (a₁ * a₂)
              = e (1 ⊗ₜ[R] (a₁ * a₂)) := (hgSpec (a₁ * a₂)).1.symm
            _ = e ((1 ⊗ₜ[R] a₁) * (1 ⊗ₜ[R] a₂)) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            _ = e (1 ⊗ₜ[R] a₁) * e (1 ⊗ₜ[R] a₂) := map_mul e _ _
            _ = (1 ⊗ₜ[R] gFun a₁) * (1 ⊗ₜ[R] gFun a₂) := by
                rw [(hgSpec a₁).1, (hgSpec a₂).1]
            _ = 1 ⊗ₜ[R] (gFun a₁ * gFun a₂) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        map_add' := fun a₁ a₂ => by
          apply hB.1
          calc (1 : U) ⊗ₜ[R] gFun (a₁ + a₂)
              = e (1 ⊗ₜ[R] (a₁ + a₂)) := (hgSpec (a₁ + a₂)).1.symm
            _ = e (1 ⊗ₜ[R] a₁ + 1 ⊗ₜ[R] a₂) := by rw [TensorProduct.tmul_add]
            _ = e (1 ⊗ₜ[R] a₁) + e (1 ⊗ₜ[R] a₂) := map_add e _ _
            _ = (1 ⊗ₜ[R] gFun a₁) + (1 ⊗ₜ[R] gFun a₂) := by
                rw [(hgSpec a₁).1, (hgSpec a₂).1]
            _ = 1 ⊗ₜ[R] (gFun a₁ + gFun a₂) := by rw [TensorProduct.tmul_add]
        commutes' := fun r => by
          apply hB.1
          calc (1 : U) ⊗ₜ[R] gFun (algebraMap R A r)
              = e (1 ⊗ₜ[R] algebraMap R A r) := (hgSpec (algebraMap R A r)).1.symm
            _ = e (algebraMap U (U ⊗[R] A) (algebraMap R U r)) := by
                congr 1
                change (1 : U) ⊗ₜ[R] algebraMap R A r = (algebraMap R U r) ⊗ₜ[R] (1 : A)
                rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                  TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
            _ = algebraMap U (U ⊗[R] B) (algebraMap R U r) := e.commutes _
            _ = (1 : U) ⊗ₜ[R] algebraMap R B r := by
                change (algebraMap R U r) ⊗ₜ[R] (1 : B) = (1 : U) ⊗ₜ[R] algebraMap R B r
                rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
                  ← Algebra.algebraMap_eq_smul_one] }
    refine ⟨g, fun a => hgSpec a, fun g' hg' => ?_⟩
    ext a
    exact hgUniq a (g' a) (hg' a)
  · rintro ⟨g, hg, _⟩ a
    rw [(hg a).1, (hg a).2]
    simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

end Liuxiv.CartierModificationGluing
