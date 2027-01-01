import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.ScalarIndex

/- Inlined from the local atk_lang_v2_p1W/CharacterMass.lean. -/
namespace ScaleMeasure
open GlobalSeries AdelicHN ConstantTerm StripMeasure IsDedekindDomain Unfold
open scoped Classical
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {m q : ℕ}
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ}

def modulus (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ) (m : ℕ)
    (hq : 1 < q) : (Adele R S F)ˣ →* ℂ where
  toFun z := (q : ℂ)^((m : ℤ)*volumeDeg v w (central m z))
  map_one' := by
    rw [show central m (1 : (Adele R S F)ˣ) = 1 from Units.ext Matrix.diagonal_one,
        volume_unit _ _ (Subgroup.one_mem _),mul_zero,zpow_zero]
  map_mul' x y := by
    have hc : central m (x*y) = central m x * central m y := (torus_mul _ _).symm
    rw [hc,volume_mul,mul_add,zpow_add₀ (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℂ) ≠ 0)]

lemma uniform_formula (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)
    (m : ℕ) (hq : 1 < q) (hu : uniformScale u) (hd : 0 < delta w) :
    (((q ^ (delta w).toNat) ^ (m*m) : ℕ) : ℂ) * modulus v w m hq u = 1 := by
  have h : volumeDeg v w (central m u) = -(delta w * m) := by
    have t := volume_scale v w hu (fun _ : Fin m => (1 : ℤ))
    simpa [scaleDiag,central] using t
  change _ * (q : ℂ) ^ ((m : ℤ)*volumeDeg v w (central m u)) = 1
  rw [h,Nat.cast_pow,Nat.cast_pow,← pow_mul,← zpow_natCast, Nat.cast_mul,
    Int.toNat_of_nonneg hd.le,Nat.cast_mul,← zpow_add₀ (by exact_mod_cast (show q ≠ 0 by omega) : (q : ℂ) ≠ 0),
    show delta w * ((m : ℤ)*m) + m * -(delta w * m) = 0 by ring,zpow_zero]

lemma good_index {z : (Adele R S F)ˣ}
    (hi : Decomposes (integers R S F) m)
    (hj : ∀ g, Finite (J (rationals (AdelicHN.diag (F := F) R S) (m+m))
      (Maximal (integers R S F) m) (Mid _ m) g))
    (hq : 1 < q) (hz : z.val ∈ integers R S F)
    (he : (idx (integers R S F) m z : ℂ) * modulus v w m hq z = 1) :
    z ∈ good (massN (AdelicHN.diag R S) (Maximal (integers R S F) m)) (modulus v w m hq) := by
  intro g
  rw [← change_scalar hi hj hz g,← mul_assoc,mul_comm _ (idx _ _ _ : ℂ),he,one_mul]

end
end ScaleMeasure

/- Inlined from the local atk_lang_v2_p1W/ScalarMass.lean. -/
namespace ScaleMeasure
open GlobalSeries AdelicHN ConstantTerm StripMeasure IsDedekindDomain Unfold
open scoped Classical
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {m q : ℕ}
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ}

set_option maxHeartbeats 1600000 in
theorem scalar_mass [Infinite F]
    (hq : 1 < q) (hp : ProductFormula v (weight (S := S) q) F)
    (hd : 0 < delta (weight (S := S) q)) (hr : finiteResidues R)
    (hs : ∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I.absNorm = q ^ n)
    (ha : partProperty R S F) (hu : uniformScale u)
    (hi : Decomposes (integers R S F) m)
    (hj : ∀ g, Finite (J (rationals (AdelicHN.diag (F := F) R S) (m+m))
      (Maximal (integers R S F) m) (Mid _ m) g))
    (z : (Adele R S F)ˣ) :
    z ∈ good (massN (AdelicHN.diag R S) (Maximal (integers R S F) m))
      (modulus v (weight (S := S) q) m hq) := by
  let O := integers R S F
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  let w := weight (S := S) q
  let M := massN φ (Maximal O m)
  let c : (Adele R S F)ˣ →* ℂ := modulus v w m hq
  let B := good M c
  have := base_infinite S F
  have rat (x : Fˣ) : scalar φ x ∈ B := by
    have hz := central_rat (m := m) φ x
    have hv : volumeDeg v w (central m (scalar φ x)) = 0 := by
      obtain ⟨y,hy⟩ := hz
      rw [← hy]
      exact volume_rat v w hp y
    have hc : c (scalar φ x) = 1 := by
      change (q : ℂ) ^ ((m : ℤ)*volumeDeg v w (central m (scalar φ x))) = 1
      rw [hv,mul_zero,zpow_zero]
    intro g
    change M (shift m (scalar φ x)*g) = c _ * M g
    rw [hc,one_mul]
    exact move_density radical_normal (shift_mem _ _) (pair_rat hz (Subgroup.one_mem _)) g
  have units (x : (Adele R S F)ˣ) (hx : x.val ∈ O) (hy : x.inv ∈ O) : x ∈ B := by
    apply good_index hi hj hq hx
    rw [unit_index hx hy,Nat.cast_one,one_mul]
    change (q : ℂ) ^ ((m : ℤ)*volumeDeg v w (central m x)) = 1
    rw [volume_unit _ _ (central_max hx hy),mul_zero,zpow_zero]
  have uni : u ∈ B := by
    have ht : u.val ∈ O := by
      rw [mem_integers]
      refine ⟨fun p => ?_,fun p => ?_⟩
      · rw [hu.1,map_one]
      · rw [hu.2,WithZero.exp_le_one_iff]; decide
    apply good_index hi hj hq ht
    obtain ⟨D⟩ := uniform_digits hq hs hd hu
    rw [digits_index D]
    exact uniform_formula v w m hq hu hd
  have frame := lattice_reduction v w 1 hp hd hr (finite_of_powers hq hs) ha hu
  obtain ⟨x,j,e⟩ := clear_family hu (fun _ : Unit => z.val)
  let a := u^j * scalar φ x
  have e' : (a*z).val ∈ O := e ()
  have h₁ : a ∈ B := B.mul_mem (B.zpow_mem uni j) (rat x)
  have h₂ : a*z ∈ B := by
    obtain ⟨n,hn,hb⟩ := period frame B uni rat units (a*z)
    exact from_power (q := q) (d := (m : ℤ) * volumeDeg v w (central m (a*z)))
      rfl (change_scalar hi hj e') hn hb
  exact (B.mul_mem_cancel_left h₁).mp h₂

end
end ScaleMeasure
