import Lib.CM.TateEmbeddingCosets
import Lib.General.NumberTheory.TotallyRealBase

/-! # Frobenius cycles in the actual Verlagerung formula

For a prolongation at an unramified rational prime, the embedding cosets
in one Frobenius cycle induce exactly one prime of E. The length of the
cycle is that prime's residue degree. -/

noncomputable section
open NumberField Finset QuotientGroup MulAction Subgroup New.Selmer
open scoped Classical Pointwise
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "M" => E →ₐ[ℚ] Ω
local notation "G" => Gal(Ω/ℚ)
local notation "Q" => G ⧸ tateFixer E
variable {p : ℕ} [hp : Fact p.Prime] (j : Ω →+* PadicAlgCl p)
local notation "Vj" => ValuationSubring.comap (intQpBar p) j

private def padicCosetEquiv : Q ≃ (E →ₐ[ℚ] PadicAlgCl p) :=
  (tateCosetEquiv E).trans (Equiv.ofBijective (fun ρ : M ↦ j.toRatAlgHom.comp ρ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ AlgHom.ext fun x ↦ j.injective (DFunLike.congr_fun h x),
        by rw [AlgHom.card, AlgHom.card]⟩))

/-- The finite prime of E read at a left coset in the transfer formula. -/
def tatePlace (q : Q) : FinPlace E := placeOfEmb (padicCosetEquiv E j q).toRingHom

theorem tatePlace_mem (q : Q) : tatePlace E j q ∈ finPlacesAbove E p :=
  (mem_finPlacesAbove_iff hp.out).mpr (natCast_mem_placeOfEmb _)

private theorem mem_tatePlace (q : Q) (x : 𝓞 E) :
    x ∈ (tatePlace E j q).asIdeal ↔ Vj ((tateCosetEquiv E q) (x : E)) < 1 := by
  rw [tatePlace, mem_placeOfEmb, comap_apply_lt_one_iff, valuation_intQpBar_lt_one_iff]
  rfl

private theorem card_fibre {w : FinPlace E} (hw : w ∈ finPlacesAbove E p) :
    Nat.card {q : Q // tatePlace E j q = w} = w.localDeg := by
  let equiv := (padicCosetEquiv E j).subtypeEquiv (p := fun q ↦ tatePlace E j q = w)
    (q := fun ρ ↦ placeOfEmb ρ.toRingHom = w) (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_placeOfEmb_eq_localDeg E hw

private theorem place_smul {s : G} (hs : s ∈ decompGroup G Vj) (q : Q) :
    tatePlace E j (s • q) = tatePlace E j q := by
  ext x
  rw [mem_tatePlace, mem_tatePlace, tateCosetEquiv_smul]
  exact Iff.of_eq (congrArg (· < 1) (decompGroup.val_smul hs ((tateCosetEquiv E q) (x : E))))

variable {g : G}
local notation "O" => orbitRel.Quotient (zpowers g) Q

private theorem orbit_to_fibre (hg : IsFrob Vj p g) (q : Q) :
    orbit (zpowers g) q ⊆ {r | tatePlace E j r = tatePlace E j q} := by
  rintro _ ⟨s, rfl⟩
  exact place_smul E j ((zpowers_le.mpr hg.mem_decompGroup) s.prop) q

private theorem degree_dvd_period (hg : IsFrob Vj p g) (q : Q) :
    (tatePlace E j q).asIdeal.inertiaDeg ℤ ∣ Function.minimalPeriod (g • ·) q := by
  let n := Function.minimalPeriod (g • ·) q
  let ρ := tateCosetEquiv E q
  have hq : g^n • q = q := (smul_iterate_apply g n q).symm.trans Function.iterate_minimalPeriod
  have he := congrArg (tateCosetEquiv E) hq
  rw [tateCosetEquiv_smul] at he
  apply ((tatePlace E j q).inertiaDeg_dvd_iff_forall_pow_eq
    ((mem_finPlacesAbove_iff hp.out).mp (tatePlace_mem E j q)) n).mpr
  intro x
  rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_tatePlace]
  have hint : IsIntegral ℤ (ρ (x : E)) := x.prop.map ρ.toRingHom.toIntAlgHom
  have hv : Vj (ρ (x : E)) ≤ 1 := (Vj).valuation_le_one ⟨_,Cohomology.algebraMap_ringOfIntegers_mem Vj (⟨_,hint⟩ : 𝓞 Ω)⟩
  have hh := (hg.pow n).valuation_sub_pow_lt_one hv
  have hx : (g^n) (ρ (x : E)) = ρ (x : E) := DFunLike.congr_fun he (x : E)
  change Vj ((g^n) (ρ (x : E)) - ρ (x : E) ^ p ^ n) < 1 at hh
  rw [hx] at hh
  change Vj (ρ ((x : E) - (x : E)^p^n)) < 1
  rwa [map_sub, map_pow]

/-- At an unramified place the whole fibre is a single Frobenius cycle of length f. -/
theorem tateFrobenius_fibre (hg : IsFrob Vj p g) (q : Q) (hu : (tatePlace E j q).asIdeal.ramificationIdx ℤ = 1) :
    Function.minimalPeriod (g • ·) q = (tatePlace E j q).asIdeal.inertiaDeg ℤ ∧
      orbit (zpowers g) q = {r | tatePlace E j r = tatePlace E j q} := by
  let S : Set Q := orbit (zpowers g) q
  let T : Set Q := {r | tatePlace E j r = tatePlace E j q}
  have hsub : S ⊆ T := orbit_to_fibre E j hg q
  have hcT : Nat.card T = (tatePlace E j q).asIdeal.inertiaDeg ℤ := by
    exact (card_fibre E j (tatePlace_mem E j q)).trans (by rw [FinPlace.localDeg, hu, one_mul])
  have hcS : Nat.card S = Function.minimalPeriod (g • ·) q := by
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card, MulAction.minimalPeriod_eq_card]
  have hspos : 0 < Function.minimalPeriod (g • ·) q := NeZero.pos _
  have hd := Nat.le_of_dvd hspos (degree_dvd_period E j hg q)
  have he : Nat.card S ≤ Nat.card T := (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub))
  have hcard : Nat.card S = Nat.card T := by omega
  exact ⟨hcS.symm.trans (hcard.trans hcT), Set.eq_of_subset_of_ncard_le hsub (by simpa [Set.ncard] using hcard.ge)⟩

/-- The prime over the orbit representative appearing in mathlib's transfer formula. -/
def tateOrbitPlace (o : O) : ↥(finPlacesAbove E p) :=
  ⟨tatePlace E j o.out,tatePlace_mem E j o.out⟩

/-- At an unramified rational prime Frobenius orbits correspond bijectively to the primes of E. -/
theorem bijective_tateOrbitPlace (hg : IsFrob Vj p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1) :
    Function.Bijective (tateOrbitPlace E j (g := g)) := by
  have ho (o : O) := (tateFrobenius_fibre E j hg o.out (hu _ (tatePlace_mem E j o.out))).2
  constructor
  · intro a b hab
    apply_fun Subtype.val at hab
    change tatePlace E j a.out = tatePlace E j b.out at hab
    have hor : a.out ∈ orbit (zpowers g) b.out := by rw [ho]; exact hab
    have he : (Quotient.mk'' a.out : O) = Quotient.mk'' b.out := Quotient.sound hor
    simpa only [Quotient.out_eq'] using he
  · intro w
    have hpos : 0 < Nat.card {q : Q // tatePlace E j q = w.val} := by
      rw [card_fibre E j w.prop, FinPlace.localDeg]
      exact Nat.mul_pos (w.val.asIdeal.ramificationIdx_pos ℤ) (w.val.asIdeal.inertiaDeg_pos ℤ)
    obtain ⟨q,hq⟩ := (Nat.card_pos_iff.mp hpos).1
    let o : O := Quotient.mk'' q
    refine ⟨o, Subtype.ext ?_⟩
    have hm : q ∈ orbit (zpowers g) o.out := Quotient.exact o.out_eq.symm
    rw [ho] at hm
    exact (show tatePlace E j q = tatePlace E j o.out from hm).symm.trans hq

/-- The conjugated return automorphism in the ordinary transfer. -/
def tateReturn (g : G) (q : Q) : Gal(Ω/E) :=
  tateFixerEquiv E ⟨q.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q * q.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem (tateFixer E) g q⟩

theorem isPlaceOver_tatePlace (q : Q) :
    IsPlaceOver (q.out⁻¹ • Vj) (tatePlace E j q) := by
  intro x
  rw [mem_tatePlace, smul_eq_comap, comap_apply_lt_one_iff]
  have he := congrArg (tateCosetEquiv E) (Quotient.out_eq' q)
  have hx : q.out (algebraMap E Ω (x : E)) = tateCosetEquiv E q (x : E) :=
    DFunLike.congr_fun he (x : E)
  simp only [inv_inv]
  exact hx ▸ Iff.rfl

/-- Every return term in Verlagerung is arithmetic Frobenius at its own prime of E. -/
theorem isFrob_tateReturn (hg : IsFrob Vj p g) (q : Q)
    (hu : (tatePlace E j q).asIdeal.ramificationIdx ℤ = 1) :
    IsFrob (q.out⁻¹ • Vj) (tatePlace E j q).q (tateReturn E g q) := by
  have he := (tateFrobenius_fibre E j hg q hu).1
  rw [(tatePlace E j q).q_eq_pow_inertiaDeg ((mem_finPlacesAbove_iff hp.out).mp
    (tatePlace_mem E j q)), ← he]
  have hf := (hg.pow (Function.minimalPeriod (g • ·) q)).conj q.out⁻¹
  rw [inv_inv] at hf
  exact ⟨hf.1, hf.2⟩

end New.CMType
