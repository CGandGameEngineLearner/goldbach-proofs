import Lib.ClassField.Global.NormTheorems
import Lib.ClassField.Global.Chebotarev

/-! # Finite-order abelian characters and cyclotomic inertia

An abelian character unramified at every finite prime has finite order. In
particular a nonzero power of the cyclotomic character acts nontrivially on
some inertia group above the coefficient prime. This is the part of local
cyclotomic ramification needed to distinguish the two ordinary Hilbert weights.
-/

open NumberField New Subgroup QuotientGroup
open scoped NumberField Topology

namespace ERH.DKRibet

/-- The narrow class group bound for a continuous abelian character that
kills all finite inertia groups. The target can be any Hausdorff group. -/
theorem finite_order_of_unramified_character {F : Type} [Field F] [EmbeddedNumberField F]
    {B : Type*} [CommGroup B] [TopologicalSpace B] [T1Space B]
    (χ : Gal(Ω/F) →* B) (hχ : Continuous χ)
    (unr : ∀ v : FinPlace F, inertiaGroup Gal(Ω/F) (placeOver v) ≤ χ.ker) : IsOfFinOrder χ := by
  let G := Gal(Ω/F)
  have closed : IsClosed (χ.ker : Set G) := isClosed_singleton.preimage hχ
  let ab : TopologicalAbelianization G →* B :=
    QuotientGroup.lift (commutator G).topologicalClosure χ
      (closure_minimal (Group.Abelianization.commutator_le_ker χ) closed)
  have closedAb : IsClosed ab.ker.carrier := (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.mp closed
  let H := (ab.comp (artinMap (K := F) G)).ker
  have units : idelesUnitOff ∅ ≤ H := by
    intro x hx
    change artinMap G x ∈ ab.ker
    apply QZChar.mem_of_forall_abelianLift closedAb
    intro θ hθ
    rw [abelianLift_artinMap_eq_finprod]
    apply finprod_eq_one_of_forall_eq_one
    intro v
    apply (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le θ).mpr
      (fun g hg ↦ hθ (g : TopologicalAbelianization G) (unr v hg))
    exact mem_idelesUnitOff.mp hx v (Set.notMem_empty v)
  have index := finiteIndex_idele_subgroup_of_isOpen H (Subgroup.isOpen_mono units (isOpen_idelesUnitOff _))
    (fun x hx ↦ by change ab (artinMap G (principalIdele x)) = 1; rw [artinMap_principalIdele_eq_one_of_isTotallyPositive hx, map_one])
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨H.index, index.index_ne_zero.pos, MonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨x, hx⟩ := artinMap_surjective (K := F) G (g : TopologicalAbelianization G)
  change ab (g : TopologicalAbelianization G) ^ H.index = 1
  rw [← hx, ← map_pow, ← map_pow]
  exact H.pow_index_mem x

/-- For every positive power, some inertia group above p has nontrivial
cyclotomic action to that power. The global proof also covers p = 2. -/
theorem exists_hilbert_cyclotomic_inertia {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ∃ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal ∧ ∃ g ∈ inertiaGroup Gal(Ω/F) (placeOver v),
      (cyclotomicChar Ω p g) ^ m ≠ 1 := by
  classical
  let _ : EmbeddedNumberField F := {}
  let C := cyclotomicChar (Γ := Gal(Ω/F)) Ω p
  by_contra! he
  have H := finite_order_of_unramified_character (C ^ m) ((continuous_cyclotomicChar p).pow m) (by
    intro v g hg
    change (C g) ^ m = 1
    by_cases hp : (p : 𝓞 F) ∈ v.asIdeal
    · exact he v hp g hg
    · have e : C g = 1 := cyclotomicChar_eq_one_of_mem_inertiaGroup p hg
        (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.mpr hp)
      rw [e, one_pow])
  obtain ⟨N, hN, h⟩ := H.exists_pow_eq_one
  have h₀ : Ideal.span {(p : 𝓞 F)} ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  obtain ⟨v, hv, -, A, hA, s, -, hf, -⟩ := New.chebotarev (K := F) isOpen_univ Set.univ_nonempty
    (Ideal.finite_factors h₀)
  have hp : (p : 𝓞 F) ∉ v.asIdeal := fun h ↦ hv (Ideal.dvd_span_singleton.mpr h)
  have eqn := congrArg (fun f : Gal(Ω/F) →* ℤ_[p]ˣ ↦ ((f s : ℤ_[p]ˣ) : ℤ_[p])) h
  change ((cyclotomicChar Ω p s : ℤ_[p]) ^ m) ^ N = 1 at eqn
  rw [hf.cyclotomicChar_eq p (hA.valuation_natCast_eq_one_iff.mpr hp), ← pow_mul] at eqn
  have bad : v.q ^ (m * N) = 1 := by exact_mod_cast eqn
  exact (one_lt_pow₀ v.one_lt_q (Nat.mul_pos hm hN).ne').ne' bad

/-- One place above p detects every positive power. Finiteness of the set
of such places permits a common multiple if each image had finite exponent. -/
theorem exists_hilbert_inertia_of_unbounded_cyclotomic_order (F : Type) [Field F] [NumberField F]
    [Algebra F Ω] (p : ℕ) [Fact p.Prime] :
    ∃ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal ∧ ∀ m : ℕ, 0 < m →
      ∃ g ∈ inertiaGroup Gal(Ω/F) (placeOver v), (cyclotomicChar Ω p g) ^ m ≠ 1 := by
  classical
  let P := {v : FinPlace F | (p : 𝓞 F) ∈ v.asIdeal}
  have hn : Ideal.span {(p : 𝓞 F)} ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have hfin : P.Finite := (Ideal.finite_factors hn).subset fun v hv ↦ Ideal.dvd_span_singleton.mpr hv
  let _ := hfin.fintype
  by_contra! h
  choose m hm hkill using fun v : P ↦ h v.val v.property
  let M := ∏ v : P, m v
  have hM : 0 < M := Finset.prod_pos fun v _ ↦ hm v
  obtain ⟨v, hv, g, hg, hne⟩ := exists_hilbert_cyclotomic_inertia (F := F) (p := p) hM
  let w : P := ⟨v, hv⟩
  obtain ⟨d, hd⟩ : m w ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ w)
  exact hne (by rw [hd, pow_mul, hkill w g hg, one_pow])

end ERH.DKRibet
