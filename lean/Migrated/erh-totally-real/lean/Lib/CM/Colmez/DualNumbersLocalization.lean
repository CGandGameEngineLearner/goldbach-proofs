import Lib.CM.Colmez.ChartChange

/-!
# The dual numbers of a localisation

For a commutative ring `R`, an element `g` and a localisation `S` of `R` away from `g`, the ring
`S[ε]` of dual numbers, as an algebra over `R[ε]` by `New.Arakelov.dualMap`, is the localisation
of `R[ε]` away from `g` (`isLocalizationAway_dual`). So `Spec S[ε]` is the basic open `D(g)` of
`Spec R[ε]`.
-/

noncomputable section

namespace New.Arakelov

open TrivSqZeroExt

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- `S[ε]` as an algebra over `R[ε]`. -/
abbrev dualAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Algebra (TrivSqZeroExt R R) (TrivSqZeroExt S S) :=
  (dualMap (algebraMap R S)).toAlgebra

/-- **The dual numbers of a localisation away from `g` are the localisation of the dual numbers
away from `g`.** -/
theorem isLocalizationAway_dual (g : R) [IsLocalization.Away g S] :
    @IsLocalization.Away (TrivSqZeroExt R R) _ (inl g) (TrivSqZeroExt S S) _ (dualAlgebra R S) := by
  let := dualAlgebra R S
  have h_alg (x : TrivSqZeroExt R R) : algebraMap (TrivSqZeroExt R R) (TrivSqZeroExt S S) x =
      inl (algebraMap R S x.fst) + inr (algebraMap R S x.snd) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have hu : IsUnit (algebraMap R S (g ^ n)) :=
      IsLocalization.map_units S (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    have : algebraMap (TrivSqZeroExt R R) (TrivSqZeroExt S S) ((inl g : TrivSqZeroExt R R) ^ n) =
        inl (algebraMap R S (g ^ n)) := by
      rw [h_alg]
      ext <;> simp
    rw [this]
    exact isUnit_inl_iff.2 hu
  · intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) z.fst
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) z.snd
    simp only at ha hb
    refine ⟨⟨inl (a * g ^ k) + inr (b * g ^ n), ⟨(inl g) ^ (n + k), n + k, rfl⟩⟩, ?_⟩
    simp only [h_alg]
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero, fst_pow, map_mul, map_pow,
        ← ha]
      ring
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, add_zero, fst_pow, snd_add, snd_inl,
        snd_inr, zero_add, map_mul, map_pow, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, snd_pow_of_smul_comm, ← hb, mul_zero, smul_zero, map_zero]
      ring
  · intro x y hxy
    rw [h_alg, h_alg] at hxy
    have h1 : algebraMap R S x.fst = algebraMap R S y.fst := by
      have := congrArg fst hxy
      simpa only [fst_add, fst_inl, fst_inr, add_zero] using this
    have h2 : algebraMap R S x.snd = algebraMap R S y.snd := by
      have := congrArg snd hxy
      simpa only [snd_add, snd_inl, snd_inr, zero_add] using this
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) h1
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g) h2
    simp only at hn hk
    refine ⟨⟨(inl g) ^ (n + k), n + k, rfl⟩, ?_⟩
    have e1 : g ^ (n + k) * x.fst = g ^ (n + k) * y.fst := by
      rw [pow_add, mul_right_comm, hn, mul_right_comm]
    have e2 : g ^ (n + k) * x.snd = g ^ (n + k) * y.snd := by
      rw [pow_add, mul_assoc, hk, mul_assoc]
    have hp : ((inl g : TrivSqZeroExt R R) ^ (n + k)) = inl (g ^ (n + k)) := by
      ext <;> simp
    simp only [hp]
    ext
    · simpa using e1
    · simpa using e2

end New.Arakelov
