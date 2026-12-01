import New.Reduction.Data.TateRayTransfer
import Lib.CM.TateMarkedCycles
import Lib.CM.GoodPrimeReflexIdeal

/-! # The marked prime ideal and the return cycles on one prolongation

Use the physical type at the prime in the splitting field above the chosen
reflex prime. At residue degree one each occupied orbit contributes one
uniformizer, regardless of the residue degree in the splitting field. -/

noncomputable section
open NumberField Finset MulAction Subgroup QuotientGroup IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "G" => Gal(Ω/ℚ)
local notation "M" => E →ₐ[ℚ] Ω
local notation "Q" => G ⧸ tateFixer E
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local instance : Algebra L Ω := tateSplittingAlgebra E

variable {p : ℕ} [hp : Fact p.Prime] (j : Ω →+* PadicAlgCl p)
local notation "Vj" => ValuationSubring.comap (intQpBar p) j

/-- The prime of the normal closure defined by the same prolongation as the Tate cycles. -/
def tateSplittingPrime : FinPlace L := placeOfEmb (j.comp (algebraMap L Ω))

/-- The primes of E below the *marked* embeddings at that prolongation. -/
def tateMarkedPlaces : Finset (FinPlace E) :=
  univ.image fun v : InfinitePlace E ↦ FinPlace.comap (normalMark E v) (tateSplittingPrime E j)

def markCoset (v : InfinitePlace E) : Q := (tateCosetEquiv E).symm (tateMarkEquiv E v).val

theorem place_markCoset (v : InfinitePlace E) :
    tatePlace E j (markCoset E v) = FinPlace.comap (normalMark E v) (tateSplittingPrime E j) := by
  have hh (x : E) : (tateCosetEquiv E (markCoset E v)) x = algebraMap L Ω (normalMark E v x) := by
    rw [markCoset, Equiv.apply_symm_apply]
    apply isComplexConj_cmConj.choose.injective
    exact (tateComplexLift_on (Φ v).toRatAlgHom x).trans
      (tateComplexLift_on (galoisClosureC E).val (normalMark E v x)).symm
  ext x
  rw [tatePlace, FinPlace.mem_comap, tateSplittingPrime, mem_placeOfEmb, mem_placeOfEmb]
  change ‖j ((tateCosetEquiv E (markCoset E v)) (x : E))‖ < 1 ↔
    ‖j (algebraMap L Ω (normalMark E v (x : E)))‖ < 1
  rw [hh]

private theorem markCoset_iff (q : Q) :
    (∃ v, markCoset E v = q) ↔ tateCosetEquiv E q ∈ tateMarks E := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [markCoset, Equiv.apply_symm_apply]
    exact (tateMarkEquiv E v).prop
  · intro h
    obtain ⟨v,hv⟩ := (tateMarkEquiv E).surjective ⟨_,h⟩
    exact ⟨v,(tateCosetEquiv E).symm_apply_eq.mpr (congrArg Subtype.val hv)⟩

private theorem markCoset_inj : Function.Injective (markCoset E) :=
  (tateCosetEquiv E).symm.injective.comp (Subtype.val_injective.comp (tateMarkEquiv E).injective)

private theorem mark_on_fibre {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    {q r : Q} (he : tatePlace E j q = tatePlace E j r) :
    tateCosetEquiv E q ∈ tateMarks E ↔ tateCosetEquiv E r ∈ tateMarks E := by
  have hmem : q ∈ orbit (zpowers g) r := by
    rw [(tateFrobenius_fibre E j hF r (hu _ (tatePlace_mem E j r))).2]
    exact he
  obtain ⟨a, ha⟩ := hmem
  have hex : ∃ i : ℤ, g ^ i • r = q := by
    obtain ⟨i, hi⟩ := a.prop
    exact ⟨i, (congrArg (fun b : G ↦ b • r) hi).trans ha⟩
  obtain ⟨i, rfl⟩ := hex
  change tateCosetEquiv E ((g^i) • r) ∈ tateMarks E ↔ _
  have step (z : ℤ) := hg (tateCosetEquiv E (g^z • r))
  clear ha he
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_smul, tateCosetEquiv_smul]
    exact (hg _).trans ih
  | pred n ih =>
    have hh := step (-(n : ℤ)-1)
    rw [← tateCosetEquiv_smul, ← mul_smul, ← zpow_one_add, show 1 + (-(n : ℤ)-1) = -(n : ℤ) by omega] at hh
    exact hh.symm.trans ih

theorem tatePlace_marked_iff {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    (q : Q) :
    tatePlace E j q ∈ tateMarkedPlaces E j ↔ tateCosetEquiv E q ∈ tateMarks E := by
  simp only [tateMarkedPlaces,mem_image,mem_univ,true_and,← place_markCoset]
  constructor
  · rintro ⟨v,hv⟩
    exact (mark_on_fibre E j hF hu hg hv).mp ((markCoset_iff E _).mp ⟨v,rfl⟩)
  · intro h
    obtain ⟨v,rfl⟩ := (markCoset_iff E q).mpr h
    exact ⟨v,rfl⟩

theorem tateMark_count {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    (w : FinPlace E) :
    CMTypeNorm.typeCount (normalMark E) (tateSplittingPrime E j) w =
      if w ∈ tateMarkedPlaces E j then w.asIdeal.inertiaDeg ℤ else 0 := by
  by_cases hw : w ∈ tateMarkedPlaces E j
  · rw [ite_eq_left hw]
    obtain ⟨v,_,hv⟩ := mem_image.mp hw
    let q := markCoset E v
    have hq : tatePlace E j q = w := (place_markCoset E j v).trans hv
    let S := {v : InfinitePlace E // FinPlace.comap (normalMark E v) (tateSplittingPrime E j) = w}
    let T := {r : Q // tatePlace E j r = w}
    let f (v : S) : T := ⟨markCoset E v.val,(place_markCoset E j v.val).trans v.prop⟩
    have hf : Function.Injective f := fun a b he ↦ Subtype.ext (markCoset_inj E (congrArg Subtype.val he))
    have hs : Function.Surjective f := by
      intro r
      have hr := (tatePlace_marked_iff E j hF hu hg r.val).mp (by rw [r.prop]; exact hw)
      obtain ⟨v,hv⟩ := (markCoset_iff E r.val).mpr hr
      exact ⟨⟨v,(place_markCoset E j v).symm.trans (by rw [hv]; exact r.prop)⟩,Subtype.ext hv⟩
    have hc : Nat.card T = w.asIdeal.inertiaDeg ℤ := by
      have H := tateFrobenius_fibre E j hF q (hu _ (tatePlace_mem E j q))
      rw [hq] at H
      let _ := Fintype.ofFinite (orbit (zpowers g) q)
      rw [← H.1, MulAction.minimalPeriod_eq_card, ← Nat.card_eq_fintype_card, H.2]
      rfl
    rw [CMTypeNorm.typeCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)).trans hc
  · have hn : ∀ v : InfinitePlace E, FinPlace.comap (normalMark E v) (tateSplittingPrime E j) ≠ w :=
      fun v h ↦ hw (mem_image.mpr ⟨v,mem_univ _,h⟩)
    rw [ite_eq_right hw, CMTypeNorm.typeCount, card_eq_zero, filter_eq_empty_iff]
    exact fun v _ ↦ hn v

/-- At a degree-one reflex prime the exact reflex ideal has exponent one on marked
primes and zero at the other primes of E. -/
theorem count_reflex_prime_one {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    (b : E →ₐ[ℚ] L)
    (hdeg : ((tateSplittingPrime E j).below R).asIdeal.inertiaDeg ℤ = 1) (w : FinPlace E) :
    FractionalIdeal.count E w (reflexIdealNorm E b (CMTypeNorm.primeDivisor ((tateSplittingPrime E j).below R))).val =
      if w ∈ tateMarkedPlaces E j then 1 else 0 := by
  have h := CMTypeNorm.reflex_prime_count E b (tateSplittingPrime E j) w
  change (w.asIdeal.inertiaDeg ℤ : ℤ) * _ = (((tateSplittingPrime E j).below R).asIdeal.inertiaDeg ℤ : ℤ) * _ at h
  rw [hdeg,Nat.cast_one,one_mul,tateMark_count E j hF hu hg w] at h
  apply mul_left_cancel₀ (a := (w.asIdeal.inertiaDeg ℤ : ℤ))
    (Int.natCast_ne_zero.mpr (w.asIdeal.inertiaDeg_pos ℤ).ne')
  split <;> simp_all

end New.CMType
