import Conjectures.LanglandsBridges.Assembly.Geometry.FieldExtension
open IsFractionRing
namespace LiuRoot
variable {R F : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F]

omit [UniqueFactorizationMonoid R] in
theorem odd_factor {p a b d u v : R} (hp : Prime p) (hd : Squarefree d)
    (hpd : p ∣ d) (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) (hab : IsRelPrime a b)
    (e : d * (b^2 * v) = a^2 * u) : False := by
  have ha : p ∣ a := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (e ▸ dvd_mul_of_dvd_left hpd _)).resolve_right hu)
  have hb : ¬p ∣ b := fun h => hp.not_isUnit (hab ha h)
  have h : p * p ∣ d * (b^2 * v) := by
    rw [e, sq a]
    exact dvd_mul_of_dvd_left (mul_dvd_mul ha ha) _
  obtain ⟨m,hm⟩ := hpd
  rw [hm,mul_assoc] at h
  have hm' := (hp.dvd_or_dvd ((mul_dvd_mul_iff_left hp.ne_zero).mp h)).resolve_right
    (fun h => hb (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h).resolve_right hv)))
  apply hp.not_isUnit
  apply hd p
  rw [hm]
  exact mul_dvd_mul (dvd_refl p) hm'

theorem local_even_square (q : F) (hq : q ≠ 0)
    (units : ∀ u : R, IsUnit u → ∃ x : R, x ^ 2 = u)
    (loc : ∀ p : R, Prime p → ∃ (t : F) (u v : R),
      ¬ p ∣ u ∧ ¬ p ∣ v ∧ q * algebraMap R F v = t^2 * algebraMap R F u) :
    ∃ x : F, x ^ 2 = q := by
  obtain ⟨r,d,hr,hd⟩ := IsFractionRing.exists_sq_mul_squarefree R q
  have nr : r ≠ 0 := by intro h; apply hq; rw [← hr,h]; ring
  have ud : IsUnit d := by
    by_contra bad
    obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor bad hd.ne_zero
    obtain ⟨t,u,v,hu,hv,h⟩ := loc p hp.prime
    let a := num R (t/r)
    let b : R := den R (t/r)
    have hb : algebraMap R F b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den R (t/r)).property
    have ha : algebraMap R F a * r = t * algebraMap R F b :=
      (div_eq_div_iff hb nr).mp (mk'_num_den' R (t/r))
    apply odd_factor hp.prime hd hpd hu hv (num_den_reduced R (t/r))
    apply IsFractionRing.injective R F
    change algebraMap R F (d * (b^2 * v)) = algebraMap R F (a^2 * u)
    simp only [map_mul,map_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 nr)
    calc
      _ = (r^2 * algebraMap R F d) * algebraMap R F v * (algebraMap R F b)^2 := by ring
      _ = (algebraMap R F a * r)^2 * algebraMap R F u := by rw [hr,h,ha]; ring
      _ = _ := by ring
  obtain ⟨x,hx⟩ := units d ud
  exact ⟨r * algebraMap R F x,by rw [mul_pow,← map_pow,hx,hr]⟩
end LiuRoot
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace LiuRoot
variable {Y : Scheme.{0}} [IsIntegral Y]

theorem at_prime_unit {W : Y.Opens} [Nonempty W] (hw : IsAffineOpen W)
    (P : PrimeSpectrum Γ(Y,W)) (V : Y.Opens) [Nonempty V] (hy : hw.fromSpec P ∈ V)
    (s : Γ(Y,V)) (hs : IsUnit s) :
    ∃ u v : Γ(Y,W), u ∉ P.asIdeal ∧ v ∉ P.asIdeal ∧
      gen V s * gen W v = gen W u := by
  have hx : hw.fromSpec P ∈ W := by
    change hw.fromSpec P ∈ (W : Set Y)
    rw [← hw.range_fromSpec]
    exact ⟨P,rfl⟩
  let x := hw.fromSpec P
  let A := Y.presheaf.stalk x
  let : Algebra Γ(Y,W) A := (Y.presheaf.germ W x hx).hom.toAlgebra
  have hloc : IsLocalization.AtPrime A P.asIdeal := hw.isLocalization_stalk' P hx
  let t := Y.presheaf.germ V x hy s
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj P.asIdeal.primeCompl t
  change t * algebraMap Γ(Y,W) A v.val = algebraMap Γ(Y,W) A u at h
  have hu : IsUnit (algebraMap Γ(Y,W) A u) := by
    rw [← h]
    exact (hs.map (Y.presheaf.germ V x hy).hom).mul (IsLocalization.map_units A v)
  refine ⟨u,v.val,(IsLocalization.AtPrime.isUnit_to_map_iff A P.asIdeal u).mp hu,v.property,?_⟩
  have e := congrArg (algebraMap A Y.functionField) h
  rw [map_mul] at e
  have ev (b : Γ(Y,W)) : algebraMap A Y.functionField (algebraMap Γ(Y,W) A b) = gen W b :=
    Y.algebraMap_germ_eq_germToFunctionField hx b
  have et : algebraMap A Y.functionField t = gen V s :=
    Y.algebraMap_germ_eq_germToFunctionField hy s
  rw [et,ev,ev] at e
  exact e
end LiuRoot
end
