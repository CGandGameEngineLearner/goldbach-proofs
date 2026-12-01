import New.Congruences.BrumerStark.HilbertFrobeniusInterpolation
import New.Congruences.BrumerStark.HilbertInertiaPolynomial

/-! # Inertial roots at a classical Hilbert specialization

The classical attachment and the representations at the auxiliary weights read the
same Hecke polynomials. Evaluating at a prescribed family eigenvalue gives a scalar
which Chebotarev interpolates. A root on a separating set of weights is therefore a
root on the classical representation, including at a degenerate matrix chart.
-/

open New Matrix NumberField Polynomial

namespace ERH.DKRibet

/-- A root at a specified Galois element specializes using only the Hecke polynomials
at good primes. Each weight can exclude its own finite set of places. -/
theorem isRoot_at_weight_of_good_frobenius
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (bad : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (a v)) * X + C (point i (b v)))
    (g : Gal(Ω/F)) (x : R) {J : Set ι}
    (hsep : Function.Injective fun t : R ↦ fun j : J ↦ point j.1 t)
    (hroot : ∀ j ∈ J, (r j g).val.charpoly.IsRoot (point j x)) :
    ∀ i, (r i g).val.charpoly.IsRoot (point i x) := by
  let f (i : ι) (s : Gal(Ω/F)) :=
    point i x ^ 2 - (r i s).val.trace * point i x + (r i s).val.det
  have eval_charpoly (i : ι) (s : Gal(Ω/F)) :
      (r i s).val.charpoly.eval (point i x) = f i s := by
    simp [f, Matrix.charpoly_fin_two]
  have continuous_f i : Continuous (f i) :=
    (continuous_const.sub ((Units.continuous_val.comp (hr i)).matrix_trace.mul
      continuous_const)).add (Units.continuous_val.comp (hr i)).matrix_det
  have allSep : Function.Injective fun t : R ↦ fun i ↦ point i t :=
    fun _ _ e ↦ hsep (funext fun j ↦ congrFun e j.1)
  obtain ⟨T, -, hT, -⟩ := exists_continuous_frobenius_interpolant point hpoint allSep
    f continuous_f bad (fun v ↦ x ^ 2 - a v * x + b v) (by
      intro i v hv A hA s hs
      rw [← eval_charpoly, hgood i v hv A hA s hs]
      simp)
  have hzero : T g = 0 := by
    apply hsep
    funext j
    change point j.1 (T g) = point j.1 0
    rw [hT, map_zero, ← eval_charpoly]
    exact hroot _ j.2
  intro i
  change (r i g).val.charpoly.eval (point i x) = 0
  rw [eval_charpoly, ← hT, hzero, map_zero]

/-- For the geometric contragredient of the arithmetic attachment, at every inertia
element raised to the order of the nebentype, the roots are the negative cyclotomic
weight and one. Only the source weights require an unramified ordinary quotient. -/
theorem geometric_inertia_charpoly_at_weight
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (r : ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (bad : ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, IsPlaceOver A v →
      ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (a v)) * X + C (point i (b v)))
    (i : ι) {ψ ε : Gal(Ω/F) →* (PadicAlgCl p)ˣ} {n e : ℕ} (hψ : ψ ^ e = 1)
    (hdet : ∀ g, (r i g).val.det = ((ψ g * ε g ^ n : (PadicAlgCl p)ˣ) : PadicAlgCl p))
    (I : Subgroup Gal(Ω/F)) {J : Set ι}
    (hsep : Function.Injective fun t : R ↦ fun j : J ↦ point j.1 t)
    (hord : ∀ j ∈ J, ∃ M : GL (Fin 2) (PadicAlgCl p), ∀ s ∈ I,
      (M⁻¹ * r j s * M).val 1 0 = 0 ∧ (M⁻¹ * r j s * M).val 1 1 = 1)
    (t : Gal(Ω/F)) (ht : t ∈ I) :
    (r i ((t ^ e)⁻¹)).val.transpose.charpoly =
      (X - C ((((ε t) ^ (-(n : ℤ))) ^ e : (PadicAlgCl p)ˣ) : PadicAlgCl p)) * (X - C 1) := by
  let s := (t ^ e)⁻¹
  have root := isRoot_at_weight_of_good_frobenius point hpoint r hr bad a b hgood s 1 hsep
    (fun j hj ↦ by
      obtain ⟨M, hM⟩ := hord j hj
      obtain ⟨h₁₀, h₁₁⟩ := hM s (I.inv_mem (I.pow_mem ht e))
      rw [(diagonal_and_charpoly_of_quotient M (r j s) 1 h₁₀ h₁₁).2]
      simp) i
  have trace : (r i s).val.trace = 1 + (r i s).val.det := by
    simp [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at root
    linear_combination -root
  have htψ : ψ t ^ e = 1 := DFunLike.congr_fun hψ t
  have hz : ((ε t ^ e)⁻¹) ^ n = (ε t ^ (-(n : ℤ))) ^ e := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have det : (r i s).val.det = (((ε t ^ (-(n : ℤ))) ^ e : (PadicAlgCl p)ˣ) : PadicAlgCl p) := by
    rw [hdet]
    simp only [s, map_inv, map_pow, htψ, inv_one, one_mul, hz]
  rw [Matrix.charpoly_transpose, Matrix.charpoly_fin_two, trace, det, map_add, map_one]
  ring

end ERH.DKRibet
