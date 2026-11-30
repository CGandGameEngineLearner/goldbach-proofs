import New.Congruences.BrumerStark.HilbertCuspidalIrreducibility
import New.Congruences.BrumerStark.HilbertLocalizedTrace

/-! # A good Frobenius on which the two diagonal readings have the same phase

Over a totally real field the squared ratio has parallel even infinity type.
On any finite idele some power of its value is a power of the rational norm.
Chebotarev supplies a Frobenius where the cyclotomically corrected ratio is
close to one in the p-adic topology. A torsion point in this ball is one, also
at p = 2. This picks the prime needed for the strict trace test.
-/

noncomputable section

open New NumberField Matrix New.BrumerStark Polynomial
open scoped Classical NumberField

namespace ERH.DKRibet

private theorem character_power_at_prime {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : AlgHeckeChar F) (b : ℤ) (hd : ∀ σ, θ.infinityType σ = -(2*b)) (v : FinPlace F) :
    ∃ N : ℕ, 0 < N ∧ (θ.character (locIdele v (uniformizer v)) : ℂ)^N =
      ((v.q : ℂ)^b)^(2*N) := by
  let y := locIdele v (uniformizer v)
  obtain ⟨N,hN,γ,hu,hγ⟩ := θ.exists_pow_eq_prod y
  have hp : ∏ σ : F →+* ℂ, σ γ.val = ((Algebra.norm ℚ γ.val : ℚ) : ℂ) :=
    ((RingHom.equivRatAlgHom F ℂ).prod_comp (· γ.val)).trans (Algebra.norm_eq_prod_embeddings ℚ ℂ γ.val).symm
  have hq : finIdeleAbs y = (v.q : ℝ)⁻¹ := by
    rw [finIdeleAbs_locIdele, norm_locField_eq_q_zpow (uniformizer v).ne_zero, v_uniformizer]; simp
  have normγ : ((|Algebra.norm ℚ γ.val| : ℚ) : ℝ) = (v.q : ℝ)^N := by
    have h := congrArg finIdeleAbs (div_mul_cancel (y^N) (principalIdele γ))
    rw [map_mul, show finIdeleAbs (y ^ N / principalIdele γ) = 1 from ideleAbs_finIdeleIncl_eq_one hu,
      one_mul, finIdeleAbs_principalIdele, Rat.cast_inv,map_pow,hq,inv_pow,_root_.inv_inj] at h
    exact h
  have hpow : ((Algebra.norm ℚ γ.val : ℚ) : ℂ)^(2*b) = ((v.q : ℂ)^N)^(2*b) := by
    have even : Even (2*b) := ⟨b,by ring⟩
    have hRat : |Algebra.norm ℚ γ.val| = (v.q : ℚ)^N := by exact_mod_cast normγ
    have h := congrArg (Rat.cast : ℚ → ℂ) ((even.zpow_abs (Algebra.norm ℚ γ.val)).symm.trans (congrArg (· ^ (2*b)) hRat))
    simpa only [Rat.cast_zpow, Rat.cast_pow, Rat.cast_natCast] using h
  refine ⟨N,hN,?_⟩
  change (θ.val.fst y : ℂ)^N = _
  rw [hγ]
  change (∏ σ : F →+* ℂ, (σ γ.val)^(-θ.infinityType σ)) = _
  simp only [hd, neg_neg, Finset.prod_zpow, hp, hpow]
  simp only [← zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  ring

/-- The good primes in a chosen set meet every open neighbourhood of the
identity in the absolute Galois group, even after excluding finitely many primes. -/
def HilbertFrobeniusNearOne {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    (T : Set (FinPlace F)) : Prop :=
  ∀ (U : Set Gal(Ω/F)), IsOpen U → 1 ∈ U → ∀ S : Finset (FinPlace F),
    ∃ v ∉ S, v ∈ T ∧ ∃ (A : ClosurePlace) (g : Gal(Ω/F)),
      IsPlaceOver A v ∧ g ∈ U ∧ IsFrob A v.q g

theorem hilbertFrobeniusNearOne_univ {F : Type} [Field F] [NumberField F] [Algebra F Ω] :
    HilbertFrobeniusNearOne (Set.univ : Set (FinPlace F)) := by
  intro U hU h1 S
  obtain ⟨v,hv,-,A,hA,g,hg,hf,-⟩ := New.chebotarev hU ⟨1,h1⟩ S.finite_toSet
  exact ⟨v,hv,Set.mem_univ _,A,g,hA,hg,hf⟩

/-- Outside any specified finite set is a Frobenius at which the ratio is
exactly a rational integral power of the positive residue cardinality. -/
theorem hilbert_exists_positive_ratio_frobenius_on
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p →+* ℂ)
    (δ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hδ : Continuous δ) (θ : AlgHeckeChar F)
    (evenWeight : ∀ σ, Even (θ.infinityType σ)) (S : Finset (FinPlace F))
    (T : Set (FinPlace F)) (dense : HilbertFrobeniusNearOne T)
    (matchFrob : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ι (δ g : PadicAlgCl p)^2 = (θ.character (locIdele v (uniformizer v)) : ℂ)) :
    ∃ (b : ℤ) (v : FinPlace F), (∀ σ, θ.infinityType σ = -(2*b)) ∧ v ∉ S ∧ v ∈ T ∧
      ∃ (A : ClosurePlace) (g : Gal(Ω/F)), IsPlaceOver A v ∧ IsFrob A v.q g ∧
        ι (δ g : PadicAlgCl p) = (v.q : ℂ)^b := by
  obtain ⟨d,hd⟩ := hilbert_character_parallel θ
  let σ₀ := (Classical.arbitrary (InfinitePlace F)).embedding
  obtain ⟨n,hn⟩ := evenWeight σ₀
  let b := -n
  have wt (σ) : θ.infinityType σ = -(2*b) := by rw [hd, ← hd σ₀,hn]; dsimp [b]; ring
  let _ : ThePrime p := ⟨⟩
  let ε : Gal(Ω/F) →* (PadicAlgCl p)ˣ := cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p
  have hε : Continuous ε := (continuous_algebraMap ℤ_[p] (PadicAlgCl p)).units_map.comp (continuous_cyclotomicChar p)
  let χ := δ / ε^b
  have hχ : Continuous χ := hδ.div' (hε.zpow b)
  let near := {g : Gal(Ω/F) | ‖(χ g : PadicAlgCl p) - 1‖ < ‖(p : PadicAlgCl p)‖}
  have hopen : IsOpen near := isOpen_lt (((Units.continuous_val.comp hχ).sub continuous_const).norm) continuous_const
  have hone : (1 : Gal(Ω/F)) ∈ near := by simp [near,Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]
  obtain ⟨v,hv,ht,A,g,hA,hnear,hf⟩ := dense near hopen hone (S ∪ (finite_natCast_mem (K := F) p).toFinset)
  simp only [Finset.mem_union,not_or,Set.Finite.mem_toFinset] at hv
  have hgood := hv.1
  have hcyc : (ε g : PadicAlgCl p) = v.q := by
    change algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicChar Ω p g).val = _
    rw [hf.cyclotomicChar_eq p (hA.valuation_natCast_eq_one_iff.mpr hv.2), map_natCast]
  obtain ⟨N,hN,hpow⟩ := character_power_at_prime θ b wt v
  have htor : (χ g : PadicAlgCl p)^(2*N) = 1 := by
    apply ι.injective
    simp only [χ, MonoidHom.div_apply, MonoidHom.zpow_apply, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
    rw [hcyc,map_pow,map_div₀,map_zpow₀,map_natCast,map_one,div_pow,
      pow_mul,matchFrob v hgood A hA g hf,hpow]
    exact div_self (pow_ne_zero _ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr v.q_ne_zero)))
  have eq := hilbert_torsion_eq_one_of_near (Nat.mul_pos (by decide) hN) _ hnear htor
  simp only [χ, MonoidHom.div_apply, MonoidHom.zpow_apply, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val] at eq
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (ε g).ne_zero), hcyc] at eq
  refine ⟨b,v,wt,hgood,ht,A,g,hA,hf,?_⟩
  rw [eq,map_zpow₀,map_natCast]

/-- Outside any specified finite set is a Frobenius at which the ratio is
exactly a rational integral power of the positive residue cardinality. -/
theorem hilbert_exists_positive_ratio_frobenius
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p →+* ℂ)
    (δ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hδ : Continuous δ) (θ : AlgHeckeChar F)
    (evenWeight : ∀ σ, Even (θ.infinityType σ)) (S : Finset (FinPlace F))
    (matchFrob : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
      ι (δ g : PadicAlgCl p)^2 = (θ.character (locIdele v (uniformizer v)) : ℂ)) :
    ∃ (b : ℤ) (v : FinPlace F), (∀ σ, θ.infinityType σ = -(2*b)) ∧ v ∉ S ∧
      ∃ (A : ClosurePlace) (g : Gal(Ω/F)), IsPlaceOver A v ∧ IsFrob A v.q g ∧
        ι (δ g : PadicAlgCl p) = (v.q : ℂ)^b := by
  obtain ⟨b,v,wt,hv,-,read⟩ := hilbert_exists_positive_ratio_frobenius_on ι δ hδ θ evenWeight S
    Set.univ hilbertFrobeniusNearOne_univ matchFrob
  exact ⟨b,v,wt,hv,read⟩

end ERH.DKRibet
