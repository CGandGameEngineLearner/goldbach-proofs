import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748SelmerRankCertificate

/-! The size of the quotient by λ on a module with a free part and finite torsion. -/

namespace OEIS.A060748

open scoped NumberField

/-- Multiplication by a scalar on a finite module has kernel and cokernel of the same size. -/
private theorem card_scalar_cokernel {R T : Type*} [CommRing R] [AddCommGroup T]
    [Module R T] [Finite T] (a : R) :
    Nat.card (T ⧸ LinearMap.range (a • (LinearMap.id : T →ₗ[R] T))) =
      Nat.card (LinearMap.ker (a • (LinearMap.id : T →ₗ[R] T))) := by
  let f : T →ₗ[R] T := a • LinearMap.id
  change Nat.card (T ⧸ f.range) = Nat.card f.ker
  have hr := Nat.card_congr f.quotKerEquivRange.toEquiv
  have h := Submodule.card_eq_card_quotient_mul_card f.ker
  rw [hr] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  calc
    Nat.card (T ⧸ f.range) * Nat.card f.range =
        Nat.card f.range * Nat.card (T ⧸ f.range) := Nat.mul_comm _ _
    _ = Nat.card T := (Submodule.card_eq_card_quotient_mul_card f.range).symm
    _ = Nat.card f.ker * Nat.card f.range := h

/-- For a free module of rank `r` times a finite module `T`, the quotient by
the image of multiplication by `a` has the expected product cardinality. -/
theorem card_split_scalar_cokernel {R T : Type*} [CommRing R] [AddCommGroup T]
    [Module R T] [Finite T] (r : ℕ) (a : R) :
    Nat.card (((Fin r → R) × T) ⧸
      LinearMap.range (a • (LinearMap.id : ((Fin r → R) × T) →ₗ[R] _))) =
      Nat.card (R ⧸ Ideal.span {a}) ^ r *
        Nat.card (LinearMap.ker (a • (LinearMap.id : T →ₗ[R] T))) := by
  classical
  let I : Ideal R := Ideal.span {a}
  let f : T →ₗ[R] T := a • LinearMap.id
  let q : (Fin r → R) →ₗ[R] (Fin r → (R ⧸ (I : Submodule R R))) :=
    LinearMap.pi (fun i => I.mkQ.comp (LinearMap.proj i))
  let g := q.prodMap f.range.mkQ
  have hg : Function.Surjective g := by
    rintro ⟨x, t⟩
    choose y hy using fun i => I.mkQ_surjective (x i)
    obtain ⟨u, hu⟩ := f.range.mkQ_surjective t
    exact ⟨(y, u), Prod.ext (funext hy) hu⟩
  have hker : g.ker = LinearMap.range
      (a • (LinearMap.id : ((Fin r → R) × T) →ₗ[R] _)) := by
    ext z
    rcases z with ⟨x, t⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (q x, f.range.mkQ t) = 0 ↔ ∃ y : (Fin r → R) × T, a • y = (x, t)
    rw [Prod.mk_eq_zero]
    have hx : q x = 0 ↔ ∀ i, a ∣ x i := by
      rw [funext_iff]
      exact forall_congr' fun i =>
        (Submodule.Quotient.mk_eq_zero I).trans Ideal.mem_span_singleton
    have ht : f.range.mkQ t = 0 ↔ ∃ u : T, a • u = t :=
      (Submodule.Quotient.mk_eq_zero f.range).trans LinearMap.mem_range
    rw [hx, ht]
    constructor
    · rintro ⟨hx, u, hu⟩
      choose y hy using hx
      exact ⟨(y, u), Prod.ext (funext fun i => (hy i).symm) hu⟩
    · rintro ⟨⟨y, u⟩, hy⟩
      exact ⟨fun i => ⟨y i, (congrArg (fun z : (Fin r → R) × T => z.1 i) hy).symm⟩,
        u, congrArg Prod.snd hy⟩
  rw [← hker, Nat.card_congr (g.quotKerEquivOfSurjective hg).toEquiv,
    Nat.card_prod, Nat.card_fun, Nat.card_fin, card_scalar_cokernel]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- With an order-three contribution from the finite part, a descent embedding
into the local-condition kernel bounds the free rank. -/
theorem rank_bound_of_lambda_cokernel_embedding {K T I J : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    [AddCommGroup T] [Module (𝓞 K) T] [Finite T] [Fintype I]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (r : ℕ)
    (ht : 3 ≤ Nat.card (LinearMap.ker ((hζ.toInteger - 1) •
      (LinearMap.id : T →ₗ[𝓞 K] T))))
    (A : Matrix J I (ZMod 3))
    (e : (((Fin r → 𝓞 K) × T) ⧸ LinearMap.range
      ((hζ.toInteger - 1) • (LinearMap.id : ((Fin r → 𝓞 K) × T) →ₗ[𝓞 K] _))) ↪
        A.mulVecLin.ker) :
    r + 1 ≤ Fintype.card I - A.rank := by
  apply rank_succ_le_of_selmerKernel_embedding A _ e
  rw [card_split_scalar_cokernel, hζ.card_quotient_toInteger_sub_one,
    hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide : (3 : ℕ) ≠ 2)]
  change 3 ^ (r + 1) ≤ 3 ^ r * _
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ ht

end OEIS.A060748

#print axioms OEIS.A060748.card_split_scalar_cokernel
#print axioms OEIS.A060748.rank_bound_of_lambda_cokernel_embedding
