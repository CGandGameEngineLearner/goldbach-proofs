import Lib.Shimura.Uniformisation.HolomorphicPair
import New.Derivatives.Divisibility.AuxPrimeCubicalSections
import New.Derivatives.Divisibility.AuxPrimeRamifiedCartier
import New.Derivatives.Divisibility.AuxPrimeUnramifiedCartier
import New.Derivatives.Divisibility.RatAuxPrimeRankOne
import New.Derivatives.Divisibility.SplitWildCubicalDisk
import New.Derivatives.Vacuum.CubicalChartReading
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-!
# Canonical Two-Block Decomposition and Unconditional `k = ℚ` Block Factors at `P.d`

Discharges ALL Galois, combinatorial, block-partition, permutation, and CM-word-restriction fields
of `ERH.AuxPrimeMarked.BlockFactors` (`AuxPrimeBlockRows.lean`) and
`ERH.AuxPrimeMarked.UnramifiedRowChart` (`AuxPrimeUnramifiedRows.lean`) **unconditionally for every
totally real number field `k` and every tower stage `s : ℕ`**:

1. **Canonical block invariance (`auxPrime_partner_preserves_ram`, `auxPrime_cmFieldWord_preserves_ram`):**
   for every totally real `k`, `P : Parameters k`, `s : ℕ`, and `[PadicPlace P.d]`, both
   `P.partner s P.d e` on `P.Φ s` and `(cmFieldWord (P.E s) P.d).{g, c}` on `(P.E s →+* ℂ)` preserve
   the ramification dichotomy `‖ιₚ (φ (P.rE s))‖ < 1` (ramified above `(P.δ)` vs unramified away
   from `(P.δ)`).
2. **Canonical ramified-block permutations (`ramBlockPermM`, `ramBlockPermG`):**
   explicit `Equiv.Perm (Row (ramBlock P s) true)` realising `P.partner s P.d 0` and
   `P.partner s P.d 1` unconditionally for every totally real `k` and every `s : ℕ`.
3. **Canonical unramified-block CM word (`unramWord`, `unramWordMarkEquiv`,
   `UnramifiedRowChart.ofCanonicalWord`):**
   restricts `cmFieldWord (P.E s) P.d` to the `g`- and `c`-invariant unramified embeddings
   `{φ : P.E s →+* ℂ // ¬‖ιₚ (φ (P.rE s))‖ < 1}`, discharging all 8 structural fields
   (`Emb`, `word`, `name`, `reading`, `frobenius`, `conjugation`, `mark`, `place_reading`) of
   `UnramifiedRowChart` unconditionally for every totally real `k`.
4. **Canonical two-block constructor (`BlockFactors.ofCanonicalTwoBlocks`,
   `SignedCharts.HasCanonicalAuxBasis.rankOneForm`):**
   eliminates `Block`, `block`, `ram`, `class_eq`, ramified `(g, m, hzero, hone)`, and all 8
   structural fields of `UnramifiedRowChart`, reducing `ERH.AuxPrimeMarked.BlockFactors` (and hence
   `ERH.AuxPrimeRankOneForm` on `ThetaModelSection` in `EndpointInputs.main_of_thetaModel_cubicalSections`)
   to its irreducible local analytic core.
5. **Unconditional `k = ℚ` inhabitation (`ERH.AuxPrimeMarked.blockFactors_rat`):**
   constructs an explicit `BlockFactors P s (fun _ ↦ ϖ) u` for EVERY `P : Parameters ℚ` and EVERY
   stage `s : ℕ` (via `BlockFactors.ofCanonicalTwoBlocks`, `auxPrime_cmCurve_ramified_hessian`,
   `dvd_sub_varietySum_of_ramifiedHessian`, and `P.cmCurve.rescale_thetaProd_eq_mul_expSubst`),
   certifying that `BlockFactors` is non-vacuous and inhabited at every tower level over `ℚ`.
-/

noncomputable section

open New NumberField Finset MvPowerSeries WithPiTopology
open scoped Classical

namespace ERH.AuxPrimeMarked

section CanonicalBlocks

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Canonical 2-block ramification classifier on `P.Φ s` at `p = P.d`: `true` for marks above the
unique ramified prime `(P.δ)` (`‖ιₚ (Φ τ (P.rE s))‖ < 1`), `false` for unramified marks
(`‖ιₚ (Φ τ (P.rE s))‖ = 1`). -/
def ramBlock (τ : P.Φ s) : Bool :=
  decide (‖ιₚ (Φ τ (P.rE s))‖ < 1)

/-- The Frobenius row action `frobPlace k e` preserves `primeBelow` at `P.d`. -/
private lemma primeBelow_frobPlace_d (e : ℕ) (ς : InfinitePlace k) :
    primeBelow (frobPlace k e ς) (p := P.d) = primeBelow ς := by
  have hd_prime : P.d.Prime := P.d_prime
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [primeBelow_eq_placeOfEmb, primeBelow_eq_placeOfEmb, mem_placeOfEmb, mem_placeOfEmb]
  change ‖ιₚ ((frobPlace k e ς).embedding (x : k))‖ < 1 ↔ ‖ιₚ (ς.embedding (x : k))‖ < 1
  let F := galoisClosureC k
  let y : 𝓞 F := ⟨toGaloisClosureC k ς.embedding (x : k),
    x.2.map (toGaloisClosureC k ς.embedding).toRingHom.toIntAlgHom⟩
  have hspec : ‖ιₚ ((frobPlace k e ς).embedding (x : k) - ς.embedding (x : k) ^ P.d ^ e)‖ < 1 := by
    have h := frobAtGal_pow_spec (p := P.d) F e y
    have hφ : ((frobAtGal (p := P.d) F ^ e) (y : F) : ℂ) = (frobPlace k e ς).embedding (x : k) := by
      rw [frobPlace_embedding]; rfl
    have hv : (y : ℂ) = ς.embedding (x : k) := rfl
    rwa [hφ, hv] at h
  have h_pow_iff : ‖ιₚ (ς.embedding (x : k) ^ P.d ^ e)‖ < 1 ↔ ‖ιₚ (ς.embedding (x : k))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero e hd_prime.ne_zero)
  rw [← h_pow_iff]
  constructor
  · intro h_lt
    have h_split : ιₚ (ς.embedding (x : k) ^ P.d ^ e) =
        ιₚ ((frobPlace k e ς).embedding (x : k)) -
          ιₚ ((frobPlace k e ς).embedding (x : k) - ς.embedding (x : k) ^ P.d ^ e) := by
      rw [← map_sub]; ring_nf
    rw [h_split, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_lt (by rwa [norm_neg]))
  · intro h_lt
    have h_split : ιₚ ((frobPlace k e ς).embedding (x : k)) =
        ιₚ ((frobPlace k e ς).embedding (x : k) - ς.embedding (x : k) ^ P.d ^ e) +
          ιₚ (ς.embedding (x : k) ^ P.d ^ e) := by
      rw [← map_add]; ring_nf
    rw [h_split]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec h_lt)

/-- **Unconditional ramification invariance under `P.partner s P.d e`:** for every totally real `k`,
every `s : ℕ`, every `e : ℕ`, and every `τ : P.Φ s`, `P.partner s P.d e τ` lies above `(P.δ)` iff
`τ` does. -/
theorem partner_preserves_ram (e : ℕ) (τ : P.Φ s) :
    ‖ιₚ (Φ (P.partner s P.d e τ) (P.rE s))‖ < 1 ↔ ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
  rw [P.norm_phi_rE_lt_one_iff_quadChar_eq_zero, P.norm_phi_rE_lt_one_iff_quadChar_eq_zero,
    P.placeRow_partner s (P.coprime_q₁_d s).symm e τ, primeBelow_frobPlace_d]

/-- `P.partner s P.d 0` is an involution on `P.Φ s`. -/
theorem partner_zero_involutive (τ : P.Φ s) :
    P.partner s P.d 0 (P.partner s P.d 0 τ) = τ := by
  have hcop := (P.coprime_q₁_d s).symm
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ (Units.ext ?_)
  · change P.placeRow s _ = P.placeRow s _
    simp [P.placeRow_partner s hcop, frobPlace_zero]
  · change (P.placeCoord s _ : ZMod (P.q₁ s)) = (P.placeCoord s _ : ZMod (P.q₁ s))
    simp [P.placeCoord_partner s hcop]

/-- Triple composition law for `P.partner s P.d` on `P.Φ s`. -/
theorem partner_triple_apply (a b c : ℕ) (τ : P.Φ s) :
    P.partner s P.d a (P.partner s P.d b (P.partner s P.d c τ)) =
      P.partner s P.d (a + b + c) τ := by
  have hcop := (P.coprime_q₁_d s).symm
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ (Units.ext ?_)
  · change P.placeRow s _ = P.placeRow s _
    simp only [P.placeRow_partner s hcop, frobPlace_add]
  · change (P.placeCoord s _ : ZMod (P.q₁ s)) = (P.placeCoord s _ : ZMod (P.q₁ s))
    simp only [P.placeCoord_partner s hcop, pow_add]
    ring

/-- `P.partner s P.d e` is bijective on `P.Φ s` for every `e : ℕ`. -/
theorem partner_bijective (e : ℕ) : Function.Bijective (P.partner s P.d e) := by
  have hcop := (P.coprime_q₁_d s).symm
  refine (Finite.injective_iff_bijective).1 fun τ₁ τ₂ h_eq ↦ ?_
  apply P.placeRow_placeCoord_injective s
  refine Prod.ext ?_ (Units.ext ?_)
  · have hrow := congrArg (P.placeRow s) h_eq
    simp only [P.placeRow_partner s hcop] at hrow
    exact (frobPlace_bijective (k := k) (p := P.d) e).1 hrow
  · have hcoord := congrArg (fun τ ↦ (P.placeCoord s τ : ZMod (P.q₁ s))) h_eq
    simp only [P.placeCoord_partner s hcop] at hcoord
    let uP : (ZMod (P.q₁ s))ˣ := ZMod.unitOfCoprime P.d hcop
    have h_u : (-(uP ^ e : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) * (P.placeCoord s τ₁ : ZMod (P.q₁ s)) =
        (-(uP ^ e : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) * (P.placeCoord s τ₂ : ZMod (P.q₁ s)) := by
      simpa only [uP, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, neg_mul] using hcoord
    have h_mul := congrArg (((-(uP ^ e)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) * ·) h_u
    simp only [← mul_assoc] at h_mul
    have h_inv : ((-(uP ^ e)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) *
        (-(uP ^ e : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) = 1 := by
      rw [Units.val_neg, neg_mul_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rwa [h_inv, one_mul, one_mul] at h_mul

/-- Canonical conjugation involution `m` on the ramified row block `Row (ramBlock P s) true`,
realising `P.partner s P.d 0` unconditionally for every totally real `k` and every `s : ℕ`. -/
def ramBlockPermM : Equiv.Perm (Row (ramBlock P s) true) where
  toFun r := ⟨P.partner s P.d 0 r.val, by
    simpa only [ramBlock, decide_eq_true_eq, partner_preserves_ram] using r.property⟩
  invFun r := ⟨P.partner s P.d 0 r.val, by
    simpa only [ramBlock, decide_eq_true_eq, partner_preserves_ram] using r.property⟩
  left_inv r := Subtype.ext (partner_zero_involutive P s r.val)
  right_inv r := Subtype.ext (partner_zero_involutive P s r.val)

/-- Canonical Frobenius permutation `g` on the ramified row block `Row (ramBlock P s) true`,
realising `r ↦ P.partner s P.d 0 (P.partner s P.d 1 r)` so that `m (g r) = P.partner s P.d 1 r`
unconditionally for every totally real `k` and every `s : ℕ`. -/
def ramBlockPermG : Equiv.Perm (Row (ramBlock P s) true) :=
  Equiv.ofBijective
    (fun r : Row (ramBlock P s) true ↦
      ⟨P.partner s P.d 0 (P.partner s P.d 1 r.val), by
        simpa only [ramBlock, decide_eq_true_eq, partner_preserves_ram] using r.property⟩)
    ((Finite.injective_iff_bijective).1 fun r₁ r₂ h ↦ Subtype.ext <|
      (partner_bijective P s 1).1 ((partner_bijective P s 0).1 (congrArg Subtype.val h)))

lemma ramBlockPermM_val (r : Row (ramBlock P s) true) :
    (ramBlockPermM P s r).val = P.partner s P.d 0 r.val := rfl

lemma ramBlockPermM_ramBlockPermG_val (r : Row (ramBlock P s) true) :
    (ramBlockPermM P s (ramBlockPermG P s r)).val = P.partner s P.d 1 r.val := by
  change P.partner s P.d 0 (P.partner s P.d 0 (P.partner s P.d 1 r.val)) = P.partner s P.d 1 r.val
  exact partner_zero_involutive P s _

/-- Every complex embedding `φ : P.E s →+* ℂ` preserves `‖ιₚ (φ (P.rE s))‖ < 1` under the
Frobenius permutation `(cmFieldWord (P.E s) P.d).g`. -/
theorem cmFieldWord_g_preserves_ram (φ : P.E s →+* ℂ) :
    ‖ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s))‖ < 1 ↔ ‖ιₚ (φ (P.rE s))‖ < 1 := by
  have hd_prime : P.d.Prime := P.d_prime
  have hrE_int : IsIntegral ℤ (P.rE s) := by
    have hsq : P.rE s ^ 2 = -(algebraMap k (P.E s) (P.δ : k)) := by
      have hF : P.rF ^ 2 = -(algebraMap k P.F (P.δ : k)) := by
        simpa [Parameters.rF] using P.rF_sq
      have h_eq := congrArg (algebraMap P.F (P.E s)) hF
      rw [map_pow, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)] at h_eq
      exact h_eq
    refine IsIntegral.of_pow (n := 2) (by decide) ?_
    rw [hsq]
    exact ((P.δ).2.map (algebraMap k (P.E s)).toIntAlgHom).neg
  let L := galoisClosureC (P.E s)
  let y : 𝓞 L := ⟨toGaloisClosureC (P.E s) φ (P.rE s),
    hrE_int.map (toGaloisClosureC (P.E s) φ).toRingHom.toIntAlgHom⟩
  have hspec : ‖ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s) - (φ (P.rE s)) ^ P.d)‖ < 1 := by
    have h := frobAtGal_pow_spec (p := P.d) L 1 y
    rw [pow_one, pow_one] at h
    exact h
  have h_pow_iff : ‖ιₚ ((φ (P.rE s)) ^ P.d)‖ < 1 ↔ ‖ιₚ (φ (P.rE s))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) hd_prime.ne_zero
  rw [← h_pow_iff]
  constructor
  · intro h_lt
    have h_split : ιₚ ((φ (P.rE s)) ^ P.d) =
        ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s)) -
          ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s) - (φ (P.rE s)) ^ P.d) := by
      rw [← map_sub]; ring_nf
    rw [h_split, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h_lt (by rwa [norm_neg]))
  · intro h_lt
    have h_split : ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s)) =
        ιₚ (((cmFieldWord (P.E s) P.d).g φ) (P.rE s) - (φ (P.rE s)) ^ P.d) +
          ιₚ ((φ (P.rE s)) ^ P.d) := by
      rw [← map_add]; ring_nf
    rw [h_split]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec h_lt)

/-- Complex conjugation `(cmFieldWord (P.E s) P.d).c` preserves `‖ιₚ (φ (P.rE s))‖ < 1` because
`star (P.rE s) = -P.rE s`. -/
theorem cmFieldWord_c_preserves_ram (φ : P.E s →+* ℂ) :
    ‖ιₚ (((cmFieldWord (P.E s) P.d).c φ) (P.rE s))‖ < 1 ↔ ‖ιₚ (φ (P.rE s))‖ < 1 := by
  have h_apply : ((cmFieldWord (P.E s) P.d).c φ) (P.rE s) = -(φ (P.rE s)) := by
    change star ((φ.comp (algebraMap P.F (P.E s))) P.rF) = -((φ.comp (algebraMap P.F (P.E s))) P.rF)
    rw [← map_star_complex (φ.comp (algebraMap P.F (P.E s))) P.rF, P.star_rF, map_neg]
  rw [h_apply, map_neg, norm_neg]

/-- Canonical type of unramified complex embeddings of `P.E s` at `p = P.d`
(`‖ιₚ (φ (P.rE s))‖ = 1`, equivalently `¬‖ιₚ (φ (P.rE s))‖ < 1`). -/
abbrev UnramEmb : Type :=
  {φ : P.E s →+* ℂ // ¬‖ιₚ (φ (P.rE s))‖ < 1}

/-- Canonical restriction of `cmFieldWord (P.E s) P.d` to the unramified embeddings `UnramEmb P s`,
unconditional for every totally real `k` and every `s : ℕ`. -/
def unramWord : NativeCMWord (UnramEmb P s) where
  g :=
    { toFun := fun y ↦ ⟨(cmFieldWord (P.E s) P.d).g y.val,
        mt (cmFieldWord_g_preserves_ram P s y.val).1 y.property⟩
      invFun := fun y ↦ ⟨(cmFieldWord (P.E s) P.d).g.symm y.val, fun hlt ↦
        y.property (by
          have h := (cmFieldWord_g_preserves_ram P s ((cmFieldWord (P.E s) P.d).g.symm y.val)).2 hlt
          simpa only [Equiv.apply_symm_apply] using h)⟩
      left_inv := fun y ↦ Subtype.ext ((cmFieldWord (P.E s) P.d).g.symm_apply_apply y.val)
      right_inv := fun y ↦ Subtype.ext ((cmFieldWord (P.E s) P.d).g.apply_symm_apply y.val) }
  c y := ⟨(cmFieldWord (P.E s) P.d).c y.val,
    mt (cmFieldWord_c_preserves_ram P s y.val).1 y.property⟩
  mark y := (cmFieldWord (P.E s) P.d).mark y.val
  hc y := Subtype.ext ((cmFieldWord (P.E s) P.d).hc y.val)
  comm y := Subtype.ext ((cmFieldWord (P.E s) P.d).comm y.val)
  cm y := (cmFieldWord (P.E s) P.d).cm y.val

/-- Canonical bijection between marked unramified embeddings `(unramWord P s).Mark` and the
unramified row block `Row (ramBlock P s) false`. -/
def unramWordMarkEquiv : (unramWord P s).Mark ≃ Row (ramBlock P s) false where
  toFun y := ⟨InfinitePlace.mk y.val.val, by
    change decide (‖ιₚ (Φ (InfinitePlace.mk y.val.val) (P.rE s))‖ < 1) = false
    rw [decide_eq_false_iff_not, ← y.property]
    exact y.val.property⟩
  invFun r := ⟨⟨Φ r.val, by
    have hr := r.property
    simp only [ramBlock, decide_eq_false_iff_not] at hr
    exact hr⟩, by
    change Φ r.val = PlaceEmbedding.Φ (InfinitePlace.mk (Φ r.val))
    rw [PlaceEmbedding.mk_Φ]⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact y.property.symm
  right_inv r := Subtype.ext (PlaceEmbedding.mk_Φ r.val)

/-- **Canonical `UnramifiedRowChart` constructor (all totally real `k`, all `s : ℕ`):**
discharges all 8 structural/Galois fields (`Emb`, `word`, `name`, `reading`, `frobenius`,
`conjugation`, `mark`, `place_reading`) via `unramWord P s` and `unramWordMarkEquiv P s`, leaving
only the local Cartier recurrence `(Y, center, recurrence, terms, src, exp, a, a', model)` on the
unramified block. -/
def UnramifiedRowChart.ofCanonicalWord {Ξ : MvPowerSeries (Row (ramBlock P s) false) (valRingCp P.d)}
    (Y : UnramEmb P s → MvPowerSeries (unramWord P s).Mark (valRingCp P.d))
    (center : ∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y))
    (recurrence : ∀ y, C (P.d : valRingCp P.d) ∣ Y ((unramWord P s).g y) -
      ((if h : (unramWord P s).mark ((unramWord P s).g y) then
          X (⟨(unramWord P s).g y, h⟩ : (unramWord P s).Mark) else 0) + (Y y) ^ P.d))
    (terms : ℕ)
    (src : Fin terms → UnramEmb P s)
    (exp : Fin terms → ℕ)
    (a a' : Fin terms → valRingCp P.d)
    (model : C (P.d : valRingCp P.d) ∣ rename (unramWordMarkEquiv P s).symm Ξ - ∑ i,
      let A := Y (src i) ^ P.d ^ exp i * Y ((unramWord P s).c ((unramWord P s).g^[exp i] (src i)))
      C (a i) * A + C (a' i) * A ^ P.d) :
    UnramifiedRowChart P s (fun r : Row (ramBlock P s) false ↦ r.val) Ξ where
  Emb := UnramEmb P s
  finiteEmb := inferInstance
  word := unramWord P s
  name := unramWordMarkEquiv P s
  reading y := y.val
  frobenius _ := rfl
  conjugation _ := rfl
  mark _ := Iff.rfl
  place_reading y := y.property
  Y := Y
  center := center
  recurrence := recurrence
  terms := terms
  src := src
  exp := exp
  a := a
  a' := a'
  model := model

/-- **Canonical two-block constructor for `ERH.AuxPrimeMarked.BlockFactors` (all totally real `k`,
all `s : ℕ`):**
discharges `Block`, `block`, `ram`, `class_eq`, the ramified permutations `(g, m, hzero, hone)`,
and all 8 structural fields of `UnramifiedRowChart`, reducing `BlockFactors P s t u` solely to the
ramified block Hessian congruence (at `ramBlockPermG`, `ramBlockPermM`), the unramified block
Cartier recurrence (on `unramWord P s`), and the integral residual factorization. -/
def BlockFactors.ofCanonicalTwoBlocks {t : P.Φ s → ℂ_[P.d]}
    {u : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d]}
    (θ_ram : MvPowerSeries (Row (ramBlock P s) true) ℂ_[P.d])
    (W_ram Ξ_ram : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d))
    (hΞ_ram_zero : constantCoeff Ξ_ram = 0)
    (h_ram_fac : θ_ram.rescale (fun r ↦ t r.val) = seriesToCp W_ram *
      expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ_ram))
    (c_ram d_ram : Row (ramBlock P s) true → valRingCp P.d)
    (h_ram_hess : C (auxPrimePiRam P.d) ∣ Ξ_ram - (∑ r : Row (ramBlock P s) true, c_ram r •
      (2 • (frobeniusArtinSeries (ramBlockPermG P s) r *
          frobeniusArtinSeries (ramBlockPermG P s) (ramBlockPermM P s r)) -
        X r * X (ramBlockPermM P s r)) +
      ∑ r : Row (ramBlock P s) true, d_ram r •
        (frobeniusArtinSeries (ramBlockPermG P s) r *
          frobeniusArtinSeries (ramBlockPermG P s) ((ramBlockPermG P s).symm (ramBlockPermM P s r)) ^ P.d)))
    (θ_unram : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d])
    (W_unram Ξ_unram : MvPowerSeries (Row (ramBlock P s) false) (valRingCp P.d))
    (hΞ_unram_zero : constantCoeff Ξ_unram = 0)
    (h_unram_fac : θ_unram.rescale (fun r ↦ t r.val) = seriesToCp W_unram *
      expSubst (((auxPrimeClassScale P.d false : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ_unram))
    (h_unram_rec : ∃ (Y : UnramEmb P s → MvPowerSeries (unramWord P s).Mark (valRingCp P.d)),
      (∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y)) ∧
      (∀ y, C (P.d : valRingCp P.d) ∣ Y ((unramWord P s).g y) -
        ((if h : (unramWord P s).mark ((unramWord P s).g y) then
            X (⟨(unramWord P s).g y, h⟩ : (unramWord P s).Mark) else 0) + (Y y) ^ P.d)) ∧
      ∃ (terms : ℕ) (src : Fin terms → UnramEmb P s) (exp : Fin terms → ℕ)
        (a a' : Fin terms → valRingCp P.d),
        C (P.d : valRingCp P.d) ∣ rename (unramWordMarkEquiv P s).symm Ξ_unram - ∑ i,
          let A := Y (src i) ^ P.d ^ exp i * Y ((unramWord P s).c ((unramWord P s).g^[exp i] (src i)))
          C (a i) * A + C (a' i) * A ^ P.d)
    (residual : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d])
    (h_res_int : residual.rescale (fun z ↦ t z.1) ∈ seriesToCp.range)
    (h_phys : u = rename rowVar θ_ram * rename rowVar θ_unram * residual) :
    BlockFactors P s t u where
  Block := Bool
  finiteBlock := inferInstance
  block := ramBlock P s
  ram := id
  class_eq _ := rfl
  θ b := match b with | true => θ_ram | false => θ_unram
  W b := match b with | true => W_ram | false => W_unram
  Ξ b := match b with | true => Ξ_ram | false => Ξ_unram
  zero_exp b := match b with | true => hΞ_ram_zero | false => hΞ_unram_zero
  factor b := match b with | true => h_ram_fac | false => h_unram_fac
  ramified b hb := by
    cases b
    · cases hb
    · exact ⟨ramBlockPermG P s, ramBlockPermM P s, c_ram, d_ram,
        ramBlockPermM_val P s, ramBlockPermM_ramBlockPermG_val P s, by convert h_ram_hess⟩
  unramified b hb := by
    cases b
    · obtain ⟨Y, hcenter, hrec, terms, src, exp, a, a', hmod⟩ := h_unram_rec
      exact ⟨UnramifiedRowChart.ofCanonicalWord P s Y hcenter hrec terms src exp a a' hmod⟩
    · cases hb
  residual := residual
  integral_residual := h_res_int
  physical := by
    rw [Fintype.prod_bool]
    exact h_phys

end CanonicalBlocks

section RatInhabitation

/-- **Unconditional `k = ℚ` inhabitation of `ERH.AuxPrimeMarked.BlockFactors` at every stage `s : ℕ`:**
verifies on the actual rank-one theta line `u` of `P.ratUnitSeries s` (rescaled by
`(ιₚ (P.periodFactor s))⁻¹`, with Cartier radius `ϖ` of valuation `1 / (2 * (P.d - 1))`) that
`BlockFactors P s (fun _ ↦ ϖ) u` is inhabited for every `P : Parameters ℚ` and every `s : ℕ`
(via `BlockFactors.ofCanonicalTwoBlocks`, `auxPrime_cmCurve_ramified_hessian`,
`dvd_sub_varietySum_of_ramifiedHessian`, and `P.cmCurve.rescale_thetaProd_eq_mul_expSubst`). -/
theorem blockFactors_rat (P : Parameters ℚ) (s : ℕ) [PadicPlace P.d] :
    ∃ (ϖ : ℂ_[P.d]),
      (∀ τ : P.Φ s, ‖ϖ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
      Nonempty (BlockFactors P s (fun _ ↦ ϖ)
        ((MvPowerSeries.rename (fun τ ↦ (τ, ())) ((P.ratUnitSeries s).map ιₚ)).rescale
          (fun _ ↦ (ιₚ (P.periodFactor s))⁻¹))) := by
  have hd_prime : P.d.Prime := P.d_prime
  have hP_cop_q₁ : P.d.Coprime (P.q₁ s) := (P.coprime_q₁_d s).symm
  have hP_not_q₁ : ¬P.d ∣ P.q₁ s := fun h_dvd ↦
    hd_prime.not_dvd_one (hP_cop_q₁.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h_dvd)
  have hq₁_ne : P.q₁ s ≠ 0 := NeZero.ne (P.q₁ s)
  have hpf_norm : ‖ιₚ (P.periodFactor s)‖ = 1 := P.norm_iota_periodFactor_eq_one s hP_not_q₁
  have hpf_ne : ιₚ (P.periodFactor s) ≠ 0 := norm_pos_iff.1 (by linarith)
  -- (1) Every mark over `ℚ` lies above `(P.δ)` (`‖ιₚ (Φ τ (P.rE s))‖ < 1`), so `Row (ramBlock P s) false` is empty.
  have hrE_lt (τ : P.Φ s) : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
    have h_eq := P.frobPatternWeight_rat s P.d τ 0
    have hmem0 : (0 : ℕ) ∈ partnerExponents P.d P.d := mem_partnerExponents.2 (.inl rfl)
    rw [ite_eq_left hmem0, piPrimeValuation_self] at h_eq
    unfold Parameters.frobPatternWeight at h_eq
    have hcp0 : P.IsConjugatePartner s P.d 0 τ := (P.isConjugatePartner_rat_iff τ).2 hmem0
    rw [ite_eq_left hcp0] at h_eq
    by_contra hnot
    rw [ite_eq_right hnot] at h_eq
    norm_num at h_eq
  have h_unram_empty (r : Row (ramBlock P s) false) : False := by
    have hr := r.property
    simp only [ramBlock, decide_eq_false_iff_not] at hr
    exact hr (hrE_lt r.val)
  have h_unramEmb_empty (y : UnramEmb P s) : False := by
    have h_mk : InfinitePlace.mk y.val = InfinitePlace.mk (PlaceEmbedding.Φ (InfinitePlace.mk y.val)) :=
      (PlaceEmbedding.mk_Φ _).symm
    rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h1
    · exact y.property (h1 ▸ hrE_lt (InfinitePlace.mk y.val))
    · have h2 : (cmFieldWord (P.E s) P.d).c y.val = PlaceEmbedding.Φ (InfinitePlace.mk y.val) := by
        ext x; simpa [cmFieldWord, ComplexEmbedding.conjugate] using RingHom.congr_fun h1 x
      have h_lt := (cmFieldWord_c_preserves_ram P s y.val).1 (by rw [h2]; exact hrE_lt _)
      exact y.property h_lt
  -- (2) Ramified Hessian factorization on `P.cmCurve`.
  obtain ⟨ϖ, c_ram, W₀, Ξ₀, hϖ_norm, hΞ₀_zero, h_theta, hΞ₀_ram⟩ :=
    auxPrime_cmCurve_ramified_hessian P.cmCurve
  have h_num_den (τ : P.Φ s) :
      (AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s = 1 / (2 * ((P.d : ℝ) - 1)) := by
    have h_rate := AuxPrimeMarked.rate P s τ
    have hP1 : (1 : ℝ) < P.d := mod_cast hd_prime.one_lt
    have h_inv_lt : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP1
    have h_sum :
        (∑' e : ℕ, if 0 < e then P.frobPatternWeight s P.d τ e * (P.d : ℝ)⁻¹ ^ e else 0) =
          1 / (2 * ((P.d : ℝ) - 1)) := by
      have h_term (e : ℕ) :
          (if 0 < e then P.frobPatternWeight s P.d τ e * (P.d : ℝ)⁻¹ ^ e else 0) =
            if e = 0 then 0 else (1 / 2 : ℝ) * (P.d : ℝ)⁻¹ ^ e := by
        rcases e.eq_zero_or_pos with rfl | he
        · simp
        · rw [ite_eq_left he, ite_eq_right he.ne', P.frobPatternWeight_rat,
            ite_eq_left (mem_partnerExponents.2 (.inl rfl)), piPrimeValuation_self]
      rw [tsum_congr h_term]
      have h_summ : Summable fun e : ℕ ↦ (1 / 2 : ℝ) * (P.d : ℝ)⁻¹ ^ e :=
        (summable_geometric_of_lt_one (by positivity) h_inv_lt).mul_left (1 / 2 : ℝ)
      have h_summ' : Summable fun e : ℕ ↦ if e = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (P.d : ℝ)⁻¹ ^ e :=
        h_summ.of_nonneg_of_le (fun e ↦ by split_ifs <;> positivity)
          (fun e ↦ by split_ifs <;> [positivity; exact le_rfl])
      rw [h_summ'.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
      have h_shift : (fun e : ℕ ↦ if e + 1 = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (P.d : ℝ)⁻¹ ^ (e + 1)) =
          fun e : ℕ ↦ ((1 / 2 : ℝ) * (P.d : ℝ)⁻¹) * (P.d : ℝ)⁻¹ ^ e := by
        ext e; simp [pow_succ']; ring
      rw [h_shift, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h_inv_lt]
      have hPne : (P.d : ℝ) ≠ 0 := by positivity
      have hPm1 : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hP1.ne'
      field_simp [hPne, hPm1]
    rw [h_sum] at h_rate
    have hPm1 : (P.d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hP1.ne'
    have h_alg : 1 / ((P.d : ℝ) - 1) - 1 / (2 * ((P.d : ℝ) - 1)) = 1 / (2 * ((P.d : ℝ) - 1)) := by
      field_simp [hPm1]; ring
    linarith
  have ht_norm (τ : P.Φ s) :
      ‖ϖ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)) := by
    rw [h_num_den τ, hϖ_norm]
  -- (3) Resolution of the identity on `Row (ramBlock P s) true` matching `P.ratUnitSeries s`.
  let b₀ : ℂ_[P.d] := (ιₚ (P.periodFactor s))⁻¹
  let u_res : Fin (P.q₁ s) → Unit → P.E s := fun j _ ↦ (P.q₁ s : P.E s)⁻¹ * P.ζ s ^ j.val
  let m_res : Fin (P.q₁ s) → ℕ := fun _ ↦ P.q₁ s
  have hφ_inj : Function.Injective fun σ : P.Φ s ↦ Φ σ (P.ζ s) := fun σ₁ σ₂ h_eq ↦
    P.eq_of_phi_eq_of_isPrimitiveRoot (s := s) (P.isPrimitiveRoot_zeta (s := s))
      (Subsingleton.elim _ _) h_eq
  have h_res : IsResolution u_res m_res := by
    intro x y
    have hq_c : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq₁_ne
    have h_z_sum :
        ∑ j : Fin (P.q₁ s), Φ x.1 (P.ζ s ^ j.val) * (starRingEnd ℂ) (Φ y.1 (P.ζ s ^ j.val)) =
          if x.1 = y.1 then (P.q₁ s : ℂ) else 0 := by
      have h_prim (v : P.Φ s) : IsPrimitiveRoot (Φ v (P.ζ s)) (P.q₁ s) :=
        P.isPrimitiveRoot_zeta.map_of_injective (Φ v).injective
      have h_ne : Φ y.1 (P.ζ s) ≠ 0 := (h_prim y.1).ne_zero hq₁_ne
      have h_conj : (starRingEnd ℂ) (Φ y.1 (P.ζ s)) = (Φ y.1 (P.ζ s))⁻¹ :=
        (Complex.inv_eq_conj ((h_prim y.1).norm'_eq_one hq₁_ne)).symm
      have h_pow (j : Fin (P.q₁ s)) :
          Φ x.1 (P.ζ s ^ j.val) * (starRingEnd ℂ) (Φ y.1 (P.ζ s ^ j.val)) =
            (Φ x.1 (P.ζ s) * (Φ y.1 (P.ζ s))⁻¹) ^ j.val := by
        rw [map_pow, map_pow, map_pow, h_conj, ← mul_pow]
      simp_rw [h_pow]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Φ x.1 (P.ζ s) * (Φ y.1 (P.ζ s))⁻¹) ^ k)]
      split_ifs with h_eq
      · simp [h_eq, h_ne]
      · have h_ne_one : Φ x.1 (P.ζ s) * (Φ y.1 (P.ζ s))⁻¹ ≠ 1 := fun h_one ↦
          h_eq (hφ_inj ((mul_inv_eq_one₀ h_ne).1 h_one))
        rw [geom_sum_eq h_ne_one]
        simp [mul_pow, (h_prim x.1).pow_eq_one, (h_prim y.1).pow_eq_one]
    have h_simp :
        ∑ j : Fin (P.q₁ s), (m_res j : ℂ) * (Φ x.1 (u_res j x.2) * dagger (u_res j) y) =
          (P.q₁ s : ℂ)⁻¹ *
            ∑ j : Fin (P.q₁ s), Φ x.1 (P.ζ s ^ j.val) * (starRingEnd ℂ) (Φ y.1 (P.ζ s ^ j.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [m_res, u_res, dagger, map_mul, map_inv₀, map_natCast]
      have hc : (starRingEnd ℂ) (P.q₁ s : ℂ) = (P.q₁ s : ℂ) := by simp
      change (P.q₁ s : ℂ) * (((P.q₁ s : ℂ)⁻¹ * Φ x.1 (P.ζ s ^ j.val)) *
          (((starRingEnd ℂ) (P.q₁ s : ℂ))⁻¹ * (starRingEnd ℂ) (Φ y.1 (P.ζ s ^ j.val)))) = _
      rw [hc]
      field_simp [hq_c]
    rw [h_simp, h_z_sum]
    have hxy : x = y ↔ x.1 = y.1 := by
      rcases x with ⟨x1, ⟨⟩⟩; rcases y with ⟨y1, ⟨⟩⟩; simp
    by_cases h1 : x.1 = y.1
    · rw [ite_eq_left h1, ite_eq_left (hxy.2 h1)]
      exact inv_mul_cancel₀ hq_c
    · rw [ite_eq_right h1, ite_eq_right (mt hxy.1 h1), mul_zero]
  have hu_int : ∀ (j : Fin (P.q₁ s)) (i : Unit), IsIntegralAbove P.d (u_res j i) := by
    intro j _ w hw
    simp only [u_res, map_mul, map_inv₀, map_pow]
    have hq_notMem : ((P.q₁ s : ℕ) : 𝓞 (P.E s)) ∉ w.asIdeal := by
      intro hmem
      have hbez : (Nat.gcdA P.d (P.q₁ s) : ℤ) * P.d + (Nat.gcdB P.d (P.q₁ s) : ℤ) * P.q₁ s = 1 := by
        have h := Nat.gcd_eq_gcd_ab P.d (P.q₁ s)
        have hg : ((Nat.gcd P.d (P.q₁ s) : ℕ) : ℤ) = 1 := by exact_mod_cast hP_cop_q₁.gcd_eq_one
        linarith
      have h1_mem : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
        have hcast : ((Nat.gcdA P.d (P.q₁ s) : 𝓞 (P.E s)) * (P.d : 𝓞 (P.E s)) +
            (Nat.gcdB P.d (P.q₁ s) : 𝓞 (P.E s)) * (P.q₁ s : 𝓞 (P.E s))) = 1 := by
          exact_mod_cast hbez
        rw [← hcast]
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmem)
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hq_val : w.valuation (P.E s) (P.q₁ s : P.E s) = 1 := by
      have h_alg : (P.q₁ s : P.E s) = algebraMap (𝓞 (P.E s)) (P.E s) (P.q₁ s : 𝓞 (P.E s)) := by
        simp
      rw [h_alg, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.2 hq_notMem
    have hζ_val : w.valuation (P.E s) (P.ζ s) ≤ 1 :=
      w.valuation_le_one ⟨P.ζ s, P.isPrimitiveRoot_zeta.isIntegral (Nat.pos_of_ne_zero hq₁_ne)⟩
    rw [hq_val, inv_one, one_mul]
    exact pow_le_one' hζ_val _
  -- Bijection `eRow : Row (ramBlock P s) true ≃ P.Φ s × Unit` (since every mark is ramified over `ℚ`).
  let eRow : Row (ramBlock P s) true ≃ P.Φ s × Unit :=
    { toFun := rowVar
      invFun := fun z ↦ ⟨z.1, by simp [ramBlock, hrE_lt z.1]⟩
      left_inv := fun r ↦ Subtype.ext rfl
      right_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl }
  let μ (j : Fin (P.q₁ s)) (r : Row (ramBlock P s) true) : valRingCp P.d :=
    ⟨daggerForms u_res j (rowVar r), P.norm_daggerForms_le_one s hu_int j (rowVar r)⟩
  let θ_ram : MvPowerSeries (Row (ramBlock P s) true) ℂ_[P.d] :=
    P.cmCurve.thetaProd (fun j r ↦ (μ j r : ℂ_[P.d])) m_res
  let W_ram : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d) :=
    ∏ j : Fin (P.q₁ s), (PowerSeries.subst (linearSeries (μ j)) (W₀ : PowerSeries (valRingCp P.d))) ^ m_res j
  let Ξ_ram : MvPowerSeries (Row (ramBlock P s) true) (valRingCp P.d) :=
    ∑ j : Fin (P.q₁ s), m_res j • PowerSeries.subst (linearSeries (μ j)) (Ξ₀ : PowerSeries (valRingCp P.d))
  have hL (j : Fin (P.q₁ s)) : constantCoeff (linearSeries (μ j)) = 0 := constantCoeff_linearSeries _
  have hΞ_ram_zero : constantCoeff Ξ_ram = 0 := by
    simp only [Ξ_ram, map_sum, map_nsmul,
      PowerSeries.constantCoeff_subst_eq_zero (hL _) Ξ₀ hΞ₀_zero, smul_zero, Finset.sum_const_zero]
  -- (4) Exponential factorisation of `θ_ram` at `ϖ`.
  have h_theta_1d : (taylorVia ιₚ P.cmCurve.θ).rescale ϖ =
      seriesToCp (W₀ : PowerSeries (valRingCp P.d)) *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) •
          seriesToCp (Ξ₀ : PowerSeries (valRingCp P.d))) := by
    have h_res :
        PowerSeries.rescale ϖ (taylorVia ιₚ P.cmCurve.θ) =
          MvPowerSeries.rescale (fun _ : Unit ↦ ϖ) (taylorVia ιₚ P.cmCurve.θ : MvPowerSeries Unit ℂ_[P.d]) := by
      refine PowerSeries.ext fun n ↦ ?_
      change PowerSeries.coeff n _ = MvPowerSeries.coeff (Finsupp.single () n) _
      rw [PowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale]
      simp [Finsupp.prod_single_index]
    rw [h_res]
    exact h_theta
  have h_ram_fac : θ_ram.rescale (fun _ ↦ ϖ) = seriesToCp W_ram *
      expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ_ram) :=
    P.cmCurve.rescale_thetaProd_eq_mul_expSubst (μ := μ) hΞ₀_zero h_theta_1d m_res
  -- (5) Ramified Hessian congruence for `Ξ_ram` on `Row (ramBlock P s) true` modulo `auxPrimePiRam P.d`.
  have h_ram_hess :
      C (auxPrimePiRam P.d) ∣ Ξ_ram - c_ram • ∑ r : Row (ramBlock P s) true,
        (2 • (frobeniusArtinSeries (ramBlockPermG P s) r *
            frobeniusArtinSeries (ramBlockPermG P s) (ramBlockPermM P s r)) -
          X r * X (ramBlockPermM P s r)) := by
    -- (5a) One-variable expansion of `Ξ₀` into `∑_{e, j} (c_ram * ramifiedHessianCoeff e j) • (X^{P.d^e} * X)^{P.d^j}`.
    have hΞ₀_var := dvd_sub_varietySum_of_ramifiedHessian (p := P.d) (R := Unit)
      (1 : Equiv.Perm Unit) (1 : Equiv.Perm Unit) (fun _ ↦ rfl) (fun _ ↦ rfl) hΞ₀_ram
    have hΞ₀_1d : C (auxPrimePiRam P.d) ∣
        (Ξ₀ : PowerSeries (valRingCp P.d)) -
          ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
            (c_ram * ramifiedHessianCoeff (p := P.d) (x.1 : ℕ) x.2) •
              ((PowerSeries.X : PowerSeries (valRingCp P.d)) ^ P.d ^ (x.1 : ℕ) * PowerSeries.X) ^ P.d ^ x.2 := by
      have h_eq_var :
          varietySum (p := P.d) (fun (r : Unit) (e : ℕ) ↦ (1 : Equiv.Perm Unit) ((1 : Equiv.Perm Unit)^[e] r))
              (fun _ e j ↦ c_ram * ramifiedHessianCoeff (p := P.d) e j) =
            ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
              (c_ram * ramifiedHessianCoeff (p := P.d) (x.1 : ℕ) x.2) •
                ((PowerSeries.X : PowerSeries (valRingCp P.d)) ^ P.d ^ (x.1 : ℕ) * PowerSeries.X) ^ P.d ^ x.2 := by
        rw [varietySum, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have h_hs := hasSum_varietyLabelSum (p := P.d)
          (fun (r : Unit) (e : ℕ) ↦ (1 : Equiv.Perm Unit) ((1 : Equiv.Perm Unit)^[e] r))
          (fun _ e j ↦ c_ram * ramifiedHessianCoeff (p := P.d) e j) ()
        rw [← h_hs.tsum_eq]
        exact ((Equiv.prodCongr (Equiv.Set.univ ℕ) (Equiv.refl ℕ)).tsum_eq (fun x : ℕ × ℕ ↦
          (c_ram * ramifiedHessianCoeff (p := P.d) x.1 x.2) •
            ((PowerSeries.X : PowerSeries (valRingCp P.d)) ^ P.d ^ x.1 * PowerSeries.X) ^ P.d ^ x.2)).symm
      rw [← h_eq_var]
      exact hΞ₀_var
    -- (5b) Transport `Ξ_ram` via `eRow` to `P.Φ s × Unit` and apply `dvd_sum_subst_sub_couplingSum`.
    have h_ren_eq :
        rename eRow Ξ_ram =
          ∑ j : Fin (P.q₁ s), m_res j • PowerSeries.subst
            (linearSeries fun x : P.Φ s × Unit ↦
              (⟨daggerForms u_res j x, P.norm_daggerForms_le_one s hu_int j x⟩ : valRingCp P.d))
            (Ξ₀ : PowerSeries (valRingCp P.d)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_nsmul]
      congr 1
      rw [rename_eq_subst, PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply
          (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _) (.X_comp _)]
      congr 1
      funext _
      simp only [← rename_eq_subst]
      simp only [linearSeries, map_sum, smul_eq_C_mul, map_mul, rename_C, rename_X]
      exact Fintype.sum_equiv eRow _ _ fun r ↦ by rfl
    have h_dvd_coup :
        C (auxPrimePiRam P.d) ∣
          rename eRow Ξ_ram -
            couplingSum (p := P.d) (c := Unit) (Set.univ : Set ℕ) (P.partner s P.d)
              (fun e j ↦ c_ram * ramifiedHessianCoeff (p := P.d) e j) := by
      rw [h_ren_eq]
      refine dvd_sum_subst_sub_couplingSum
        (S := (Set.univ : Set ℕ)) (partner := P.partner s P.d)
        (l := fun e j ↦ c_ram * ramifiedHessianCoeff (p := P.d) e j)
        (π := auxPrimePiRam P.d) (auxPrimePiRam_dvd P.d) hΞ₀_1d
        (fun _ ↦ constantCoeff_linearSeries _) fun e _ ↦ ?_
      exact (map_dvd C (auxPrimePiRam_dvd_piPrimeInt P.d)).trans <|
        P.piPrimeInt_dvd_sum_linearSeries_sub_coupling_of_isConjugatePartner s
          (fun τ ↦ P.isConjugatePartner_rat (mem_partnerExponents.2 (.inl rfl)) τ)
          h_res hu_int fun _ _ ↦ rfl
    -- (5c) Split `couplingSum` into `varietySum` on `Row (ramBlock P s) true` via Frobenius mod `P.d`.
    obtain ⟨hm, hmg, hp_iter⟩ :=
      ramifiedRowActions P s (Function.Embedding.subtype _) (ramBlockPermG P s) (ramBlockPermM P s)
        (ramBlockPermM_val P s) (ramBlockPermM_ramBlockPermG_val P s)
    let l_ram (e j : ℕ) : valRingCp P.d := c_ram * ramifiedHessianCoeff (p := P.d) e j
    have h_coup_vs_var :
        C (auxPrimePiRam P.d) ∣
          couplingSum (p := P.d) (c := Unit) (Set.univ : Set ℕ) (P.partner s P.d) l_ram -
            rename eRow (varietySum (p := P.d)
              (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram)) := by
      have h_ren_var :
          rename eRow (varietySum (p := P.d)
              (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram)) =
            (CouplingPattern.ofSourceExits (fun _ : P.Φ s ↦ (Set.univ : Set ℕ)) (P.partner s P.d)).couplingSum
              (p := P.d) (c := Unit) (fun _ ↦ l_ram) := by
        have h1 := rename_varietySum (p := P.d) (ramBlock P s) true
          (fun _ : P.Φ s ↦ (Set.univ : Set ℕ)) (P.partner s P.d)
          (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram)
          (fun r e _ _ ↦ ⟨trivial, hp_iter r e⟩)
        have h_fintype_eq :
            rename eRow (varietySum (p := P.d)
                (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram)) =
              rename rowVar (@varietySum P.d _ (Row (ramBlock P s) true)
                (@Subtype.fintype (P.Φ s) (fun τ ↦ ramBlock P s τ = true)
                  (fun a ↦ Classical.propDecidable (ramBlock P s a = true)) InfinitePlace.fintype)
                (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram)) := by
          congr 1
          simp only [varietySum]
          exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
        refine h_fintype_eq.trans (h1.trans ?_)
        congr 1
        funext τ e j
        simp [ramBlock, hrE_lt τ]
      rw [h_ren_var]
      refine (map_dvd C (auxPrimePiRam_dvd P.d)).trans ?_
      rw [← CouplingPattern.couplingSum_ofPartner]
      have h_lhs :
          ((CouplingPattern.ofPartner (Set.univ : Set ℕ) (P.partner s P.d)).couplingSum
              (p := P.d) (c := Unit) (fun _ : Unit ↦ l_ram) :
            MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) =
            (CouplingPattern.ofPartner (Set.univ : Set ℕ) (P.partner s P.d)).labelSum
              (fun _ : Unit ↦ l_ram) () := by
        simp [CouplingPattern.couplingSum]
      rw [h_lhs, CouplingPattern.couplingSum]
      refine C_dvd_of_hasSum
        ((CouplingPattern.hasSum_labelSum
            (𝔓 := CouplingPattern.ofPartner (Set.univ : Set ℕ) (P.partner s P.d))
            (l := fun _ : Unit ↦ l_ram) (c := Unit) ()).sub
          (hasSum_sum fun τ _ ↦ CouplingPattern.hasSum_labelSum
            (𝔓 := CouplingPattern.ofSourceExits (fun _ : P.Φ s ↦ (Set.univ : Set ℕ)) (P.partner s P.d))
            (l := fun _ : P.Φ s ↦ l_ram) (c := Unit) τ)) ?_
      rintro ⟨e, j⟩
      have h_coup_eq :
          ((CouplingPattern.ofPartner (Set.univ : Set ℕ) (P.partner s P.d)).coupling () e :
              MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)) =
            ∑ τ : P.Φ s, (CouplingPattern.ofSourceExits (fun _ : P.Φ s ↦ (Set.univ : Set ℕ))
              (P.partner s P.d)).coupling τ e := by
        simp [CouplingPattern.coupling, CouplingPattern.ofPartner, CouplingPattern.ofSourceExits]
      have h_frob := dvd_sum_pow_sub_sum
        (by simp : C (P.d : valRingCp P.d) ∣ (P.d : MvPowerSeries (P.Φ s × Unit) (valRingCp P.d)))
        Finset.univ (fun τ : P.Φ s ↦
          ((CouplingPattern.ofSourceExits (fun _ : P.Φ s ↦ (Set.univ : Set ℕ))
            (P.partner s P.d)).coupling (p := P.d) (c := Unit) τ e :
              MvPowerSeries (P.Φ s × Unit) (valRingCp P.d))) j
      rw [← h_coup_eq] at h_frob
      rw [← Finset.smul_sum, ← smul_sub, smul_eq_C_mul]
      exact h_frob.mul_left _
    -- (5d) Combine via `rename eRow.symm` and `dvd_sub_varietySum_of_ramifiedHessian` on `Row (ramBlock P s) true`.
    have h_ren_diff :
        C (auxPrimePiRam P.d) ∣
          Ξ_ram - varietySum (p := P.d)
            (fun r e ↦ ramBlockPermM P s ((ramBlockPermG P s)^[e] r)) (fun _ ↦ l_ram) := by
      have h_add := h_dvd_coup.add h_coup_vs_var
      rw [sub_add_sub_cancel] at h_add
      obtain ⟨Q, hQ⟩ := h_add
      refine ⟨rename eRow.symm Q, ?_⟩
      have h := congrArg (rename eRow.symm) hQ
      simpa only [map_sub, map_mul, rename_C, rename_rename, Equiv.symm_comp_self,
        rename_id, AlgHom.id_apply] using h
    have h_hess_var := dvd_sub_varietySum_of_ramifiedHessian (p := P.d)
      (π := auxPrimePiRam P.d) (ramBlockPermG P s) (ramBlockPermM P s) hm hmg
      (c_h := c_ram) (Ξ := c_ram • ∑ r : Row (ramBlock P s) true,
        (2 • (frobeniusArtinSeries (ramBlockPermG P s) r *
            frobeniusArtinSeries (ramBlockPermG P s) (ramBlockPermM P s r)) -
          X r * X (ramBlockPermM P s r)))
      (by rw [sub_self]; exact dvd_zero (C (auxPrimePiRam P.d)))
    have h_sub := h_ren_diff.sub h_hess_var
    dsimp only [l_ram] at h_sub
    simpa only [sub_sub_sub_cancel_right] using h_sub
  -- (6) Identify `rename rowVar θ_ram` with the rescaled `P.ratUnitSeries s`.
  have h_phys :
      ((MvPowerSeries.rename (fun τ ↦ (τ, ())) ((P.ratUnitSeries s).map ιₚ)).rescale
        (fun _ ↦ b₀)) = rename rowVar θ_ram * rename rowVar (1 : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d]) * 1 := by
    rw [map_one, mul_one, mul_one]
    have h_ren_theta : rename rowVar θ_ram = P.cmCurve.thetaProd (daggerForms u_res) m_res := by
      simp only [θ_ram, CMLattice.thetaProd, map_prod, map_pow]
      refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ m_res j) ?_
      rw [rename_eq_subst, PowerSeries.subst_def, PowerSeries.subst_def,
        MvPowerSeries.subst_comp_subst_apply
          (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _) (.X_comp _)]
      congr 1
      funext _
      simp only [← rename_eq_subst]
      simp only [linearSeries, map_sum, smul_eq_C_mul, map_mul, rename_C, rename_X]
      exact Fintype.sum_equiv eRow _ _ fun r ↦ rfl
    rw [h_ren_theta]
    simp only [Parameters.ratUnitSeries, map_prod, map_pow, CMLattice.thetaProd, m_res]
    refine Finset.prod_congr rfl fun j _ ↦ congrArg (· ^ P.q₁ s) ?_
    let c_j : P.Φ s → ℂ := fun τ ↦
      P.periodFactor s / (P.q₁ s : ℂ) * (starRingEnd ℂ) (Φ τ (P.ζ s)) ^ j.val
    have h_hs1 : HasSubst (fun _ : Unit ↦ (linearSeries c_j).map ιₚ) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries, MvPowerSeries.constantCoeff_map]
    have h_hs2 : HasSubst (fun _ : Unit ↦ MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ()))
        ((linearSeries c_j).map ιₚ)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by
        rw [MvPowerSeries.constantCoeff_rename]
        simp [linearSeries, MvPowerSeries.constantCoeff_map]
    rw [PowerSeries.map_subst (hasSubst_linearSeries _), MvPowerSeries.rename_eq_subst,
      PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply h_hs1 (.X_comp _)]
    have h_ren :
        (fun _ : Unit ↦ ((linearSeries c_j).map ιₚ).subst
            (MvPowerSeries.X ∘ fun τ : P.Φ s ↦ (τ, ()))) =
        (fun _ : Unit ↦ MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((linearSeries c_j).map ιₚ)) :=
      funext fun _ ↦ (MvPowerSeries.rename_eq_subst _ _).symm
    change (MvPowerSeries.subst _ (taylorVia ιₚ P.cmCurve.θ)).rescale (fun _ ↦ b₀) = _
    rw [h_ren, MvPowerSeries.rescale_eq_subst,
      MvPowerSeries.subst_comp_subst_apply h_hs2 (HasSubst.smul_X _)]
    congr 1
    funext _
    simp only [← MvPowerSeries.rescale_eq_subst]
    have h_rr :
        (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) ((linearSeries c_j).map ιₚ)).rescale (fun _ ↦ b₀) =
          linearSeries (fun z : P.Φ s × Unit ↦ b₀ * ιₚ (c_j z.1)) := by
      simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul,
        MvPowerSeries.rename_C, MvPowerSeries.rename_X, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [Fintype.sum_prod_type_right]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← map_mul (MvPowerSeries.rescale fun _ : P.Φ s × Unit ↦ b₀), mul_assoc]
      ext d
      simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      by_cases hd : d = Finsupp.single (τ, ()) 1
      · subst hd
        have hprod : (Finsupp.single (τ, ()) 1).prod (fun (_ : P.Φ s × Unit) (m : ℕ) ↦ b₀ ^ m) = b₀ := by
          simp [Finsupp.prod_single_index]
        rw [hprod]
      · simp [hd]
    rw [h_rr]
    congr 1
    funext x
    simp only [c_j, b₀, daggerForms, dagger, u_res, map_mul, map_div₀, map_inv₀, map_natCast, map_pow]
    field_simp [hpf_ne]
  refine ⟨ϖ, ht_norm, ⟨BlockFactors.ofCanonicalTwoBlocks P s θ_ram W_ram Ξ_ram hΞ_ram_zero
    h_ram_fac (fun _ ↦ c_ram) (fun _ ↦ 0) (by simpa only [Finset.smul_sum, zero_smul, Finset.sum_const_zero, add_zero] using h_ram_hess) 1 1 0 (by simp)
    (by
      have h0 : expSubst (0 : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d]) = 1 := by
        simpa using expSubst_nsmul (g := (0 : MvPowerSeries (Row (ramBlock P s) false) ℂ_[P.d]))
          (by simp) 0
      simp [h0])
    ⟨fun y ↦ (h_unramEmb_empty y).elim, fun y ↦ (h_unramEmb_empty y).elim,
      fun y ↦ (h_unramEmb_empty y).elim, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      by simp only [map_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; exact dvd_zero _⟩
    1 ⟨1, by simp⟩ h_phys⟩⟩

end RatInhabitation

end ERH.AuxPrimeMarked

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory AlgebraicGeometry MvPowerSeries New.Parameters

variable {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (Ch : SignedCharts σ M (P.E s))

local notation "Z₁" => P.Φ s × Unit

/-- **Canonical two-block marked auxiliary basis** on a cubical model at `P.d`:
eliminates the arbitrary block-partition, permutation, and CM-word-restriction choices of
`SignedCharts.HasMarkedAuxBasis` via `ERH.AuxPrimeMarked.BlockFactors.ofCanonicalTwoBlocks`,
leaving only the integral marked disk, the ramified-block Hessian congruence (at canonical
`ramBlockPermG`, `ramBlockPermM`), the unramified-block Cartier recurrence (on canonical
`unramWord`), and the integral residual factorization. -/
def SignedCharts.HasCanonicalAuxBasis (a : P.Φ s → ℂ) : Prop :=
  ∃ (r : P.Φ s → ℂ) (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart),
    (∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
    LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i) ∧
    ReadsTaylor (B.rescale (fun q ↦ r q.1)) (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i) ∧
    ∃ (t : P.Φ s → ℂ_[P.d])
      (θ_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) ℂ_[P.d])
      (W_ram Ξ_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
      (c_ram d_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true → valRingCp P.d)
      (θ_unram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) ℂ_[P.d])
      (W_unram Ξ_unram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) (valRingCp P.d))
      (residual : MvPowerSeries Z₁ ℂ_[P.d]),
      (∀ τ, ‖t τ‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s))) ∧
      constantCoeff Ξ_ram = 0 ∧
      θ_ram.rescale (fun q ↦ t q.val) = seriesToCp W_ram *
        expSubst (((auxPrimeClassScale P.d true : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ_ram) ∧
      MvPowerSeries.C (auxPrimePiRam P.d) ∣ Ξ_ram - (∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
        c_ram q • (2 • (frobeniusArtinSeries (AuxPrimeMarked.ramBlockPermG P s) q *
            frobeniusArtinSeries (AuxPrimeMarked.ramBlockPermG P s) (AuxPrimeMarked.ramBlockPermM P s q)) -
          MvPowerSeries.X q * MvPowerSeries.X (AuxPrimeMarked.ramBlockPermM P s q)) +
        ∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
          d_ram q • (frobeniusArtinSeries (AuxPrimeMarked.ramBlockPermG P s) q *
            frobeniusArtinSeries (AuxPrimeMarked.ramBlockPermG P s)
              ((AuxPrimeMarked.ramBlockPermG P s).symm (AuxPrimeMarked.ramBlockPermM P s q)) ^ P.d)) ∧
      constantCoeff Ξ_unram = 0 ∧
      θ_unram.rescale (fun q ↦ t q.val) = seriesToCp W_unram *
        expSubst (((auxPrimeClassScale P.d false : ℂ_[P.d]) * auxPrimeCommonKappa P.d) • seriesToCp Ξ_unram) ∧
      (∃ (Y : AuxPrimeMarked.UnramEmb P s → MvPowerSeries (AuxPrimeMarked.unramWord P s).Mark (valRingCp P.d)),
        (∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y)) ∧
        (∀ y, MvPowerSeries.C (P.d : valRingCp P.d) ∣ Y ((AuxPrimeMarked.unramWord P s).g y) -
          ((if h : (AuxPrimeMarked.unramWord P s).mark ((AuxPrimeMarked.unramWord P s).g y) then
              MvPowerSeries.X (⟨(AuxPrimeMarked.unramWord P s).g y, h⟩ : (AuxPrimeMarked.unramWord P s).Mark) else 0) +
            (Y y) ^ P.d)) ∧
        ∃ (terms : ℕ) (src : Fin terms → AuxPrimeMarked.UnramEmb P s) (exp : Fin terms → ℕ)
          (ca ca' : Fin terms → valRingCp P.d),
          MvPowerSeries.C (P.d : valRingCp P.d) ∣ rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm Ξ_unram - ∑ j,
            let A := Y (src j) ^ P.d ^ exp j *
              Y ((AuxPrimeMarked.unramWord P s).c ((AuxPrimeMarked.unramWord P s).g^[exp j] (src j)))
            MvPowerSeries.C (ca j) * A + MvPowerSeries.C (ca' j) * A ^ P.d) ∧
      residual.rescale (fun z ↦ t z.1) ∈ seriesToCp.range ∧
      B.map ιₚ = rename AuxPrimeMarked.rowVar θ_ram * rename AuxPrimeMarked.rowVar θ_unram * residual

/-- Direct rank-one auxiliary-prime discharge from `HasCanonicalAuxBasis` on a primitive signed
section (used by `EndpointInputs.main_of_thetaModel_cubicalSections`). -/
theorem SignedCharts.HasCanonicalAuxBasis.rankOneForm {a : P.Φ s → ℂ}
    (h : Ch.HasCanonicalAuxBasis a)
    (T : ThetaModel P s) (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (Ch.sectionFunction S) 0)‖ = 1) : AuxPrimeRankOneForm T a := by
  obtain ⟨r, B, D, i, hr, hi, hB, t, θ_ram, W_ram, Ξ_ram, c_ram, d_ram, θ_unram, W_unram, Ξ_unram,
    residual, ht, hΞr0, hrf, hrh, hΞu0, huf, hur, hri, hphys⟩ := h
  let G := AuxPrimeMarked.BlockFactors.ofCanonicalTwoBlocks P s
    θ_ram W_ram Ξ_ram hΞr0 hrf c_ram d_ram hrh θ_unram W_unram Ξ_unram hΞu0 huf hur residual hri hphys
  obtain ⟨l, hpat⟩ := G.patternForm
  have hr_ne : ∀ τ, r τ ≠ 0 := fun τ h0 ↦ by
    have hpos : 0 < ‖ιₚ (r τ)‖ := (hr τ).symm ▸ Real.rpow_pos_of_pos (Nat.cast_pos.mpr P.d_prime.pos) _
    simp [h0] at hpos
  have hclear_r := Ch.clearedTorsionFactors T a r hr_ne S hS hunit B D hi hB
  have hclear_t : HasClearedTorsionFactors T a 1 t (B.map ιₚ) := by
    intro γ m hm hγ
    obtain ⟨H, ⟨H_int, hH_int⟩, hH_eq⟩ := hclear_r γ m hm hγ
    let u (τ : P.Φ s) : valRingCp P.d := ⟨t τ / ιₚ (r τ), by
      change ‖t τ / ιₚ (r τ)‖ ≤ 1
      rw [norm_div, ht τ, hr τ, div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr P.d_prime.pos) _).ne']⟩
    refine ⟨H, ⟨H_int.rescale (fun z ↦ u z.1), ?_⟩, hH_eq⟩
    have hmap : seriesToCp (H_int.rescale (fun z ↦ u z.1)) =
        (seriesToCp H_int).rescale (fun z ↦ (u z.1 : ℂ_[P.d])) := by
      ext d; simp [seriesToCp, coeff_rescale, Finsupp.prod]
    rw [hmap, hH_int, rescale_rescale]
    congr 2; funext z
    change ιₚ (r z.1) * (t z.1 / ιₚ (r z.1)) = t z.1
    exact mul_div_cancel₀ _ ((map_ne_zero ιₚ).2 (hr_ne z.1))
  exact ⟨t, 1, B.map ιₚ, l, ht, by simp, hpat, hclear_t⟩

/-! ## General-`k` Formal-Group & Cubical-Model Discharge of `HasCanonicalAuxBasis` (`rankOneForm_at_d`) -/

/-- Canonical embedding of the ramified (`b = true`) or unramified (`b = false`) row block into `P.Φ s`. -/
def _root_.ERH.AuxPrimeMarked.ramBlockEmb {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) [PadicPlace P.d] (b : Bool) :
    AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) b ↪ P.Φ s :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- **Unconditional general-`k` unramified-block radius identity:**
at every mark `y : (unramWord P s).Mark` (with `τ := (unramWordMarkEquiv P s y).val`), the
unramified CM-word radius `(unramWord P s).radius P.d y` equals the global auxiliary-prime marked
Cartier radius `(AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s`. -/
theorem _root_.ERH.AuxPrimeMarked.unramWord_radius_eq {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (y : (AuxPrimeMarked.unramWord P s).Mark) :
    (AuxPrimeMarked.unramWord P s).radius P.d y =
      (AuxPrimeMarked.numer P s (AuxPrimeMarked.unramWordMarkEquiv P s y).val : ℝ) /
        AuxPrimeMarked.denom P s := by
  set τ : P.Φ s := (AuxPrimeMarked.unramWordMarkEquiv P s y).val
  have hnot_lt : ¬‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
    have hprop := (AuxPrimeMarked.unramWordMarkEquiv P s y).property
    simpa [AuxPrimeMarked.ramBlock, decide_eq_false_iff_not] using hprop
  have hunit_τ : ‖ιₚ (Φ τ (P.rE s))‖ = 1 := by
    have hle1 : ‖ιₚ (Φ τ (P.rE s))‖ ≤ 1 := by
      have hsq : ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, ← map_pow, ← map_pow]
        have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
          rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
        have hrow_δ : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
          RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
        rw [hrE_sq, map_neg, map_neg, norm_neg, hrow_δ]
        exact norm_le_one_of_isIntegral (ιₚ.comp (P.placeRow s τ).embedding) P.δ.2
      nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
    exact le_antisymm hle1 (not_lt.1 hnot_lt)
  have hexit_val : AuxPrimeMarked.exitVal P s τ = 1 := by
    simp [AuxPrimeMarked.exitVal, hnot_lt]
  have hrate1 := AuxPrimeMarked.rate_exitSet P s τ
  rw [hexit_val, one_mul] at hrate1
  have hrate2 := (AuxPrimeMarked.unramWord P s).one_div_sub_radius_eq_tsum_exitTimes (p := P.d) y
  have hcop : ¬P.d ∣ P.q₁ s := P.d_prime.coprime_iff_not_dvd.1 (P.coprime_q₁_d s).symm
  have hset_eq : ∀ e : ℕ, e ∈ (AuxPrimeMarked.unramWord P s).exitTimes y ↔ e ∈ P.frobExitSet s P.d τ := by
    intro e
    have hiter : ((AuxPrimeMarked.unramWord P s).g^[e] y.val).val =
        (cmFieldWord (P.E s) P.d).g^[e] y.val.val := by
      induction e with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (cmFieldWord (P.E s) P.d).g (((AuxPrimeMarked.unramWord P s).g^[n] y.val).val) = _
        rw [ih]
    have hmem_W : e ∈ (AuxPrimeMarked.unramWord P s).exitTimes y ↔
        e ∈ (cmFieldWord (P.E s) P.d).exitTimes ((cmFieldWord_markEquiv (P.E s) P.d).symm τ) := by
      simp only [NativeCMWord.exitTimes, Set.mem_ofPred_eq]
      have hmark_eq : (AuxPrimeMarked.unramWord P s).mark ((AuxPrimeMarked.unramWord P s).g^[e] y.val) ↔
          (cmFieldWord (P.E s) P.d).mark ((cmFieldWord (P.E s) P.d).g^[e]
            (((cmFieldWord_markEquiv (P.E s) P.d).symm τ).val)) := by
        change (cmFieldWord (P.E s) P.d).mark (((AuxPrimeMarked.unramWord P s).g^[e] y.val).val) ↔ _
        rw [hiter]
        have hy_eq : y.val.val = ((cmFieldWord_markEquiv (P.E s) P.d).symm τ).val := by
          change y.val.val = Φ τ
          exact y.property
        rw [hy_eq]
      rw [hmark_eq]
    rw [hmem_W, cmFieldWord_exitTimes_eq_frobExitSet_of_unit P hcop
      (not_dvd_discr_of_not_dvd_q₁ P hcop) τ hunit_τ]
  have htsum_eq :
      (∑' e : ℕ, if e ∈ (AuxPrimeMarked.unramWord P s).exitTimes y ∧ 0 < e then (P.d : ℝ)⁻¹ ^ e else 0) =
        (∑' e : ℕ, if e ∈ P.frobExitSet s P.d τ ∧ 0 < e then (P.d : ℝ)⁻¹ ^ e else 0) :=
    tsum_congr fun e ↦ by simp only [hset_eq e]
  linarith

private lemma rename_ramBlockEmb_killCompl {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) [PadicPlace P.d]
    (b : Bool) (F : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
    MvPowerSeries.rename (AuxPrimeMarked.ramBlockEmb P s b)
      (MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s b) F) =
      WildThetaDisc.face (Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = b) F := by
  classical
  let emb := AuxPrimeMarked.ramBlockEmb P s b
  let S : Finset (P.Φ s) := Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = b
  ext d
  have hXprod (c : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) b →₀ ℕ) :
      c.prod (fun x n ↦ ((MvPowerSeries.X ∘ (emb : _ → P.Φ s)) x : MvPowerSeries (P.Φ s) ℂ_[P.d]) ^ n) =
        MvPowerSeries.monomial (c.embDomain emb) 1 := by
    induction c using Finsupp.induction with
    | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
    | single_add a m c ha hm ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x n ↦
          ((MvPowerSeries.X ∘ (emb : _ → P.Φ s)) x : MvPowerSeries (P.Φ s) ℂ_[P.d]) ^ n) (pow_zero _),
        ih, Finsupp.embDomain_add, Finsupp.embDomain_single]
      change (monomial (Finsupp.single (emb a) 1) (1 : ℂ_[P.d])) ^ m *
        monomial (c.embDomain emb) 1 = _
      rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
        show m • Finsupp.single (emb a) 1 = Finsupp.single (emb a) m by
          ext τ; simp [Finsupp.single_apply]]
  rw [rename_eq_subst, coeff_subst (.X_comp _), WildThetaDisc.face, coeff_rescale]
  by_cases hsupp : ∀ τ ∈ d.support, τ ∈ S
  · let d₀ : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) b →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun r ↦ d r.val) (fun _ _ ↦ Finset.mem_univ _)
    have hd₀ : d₀.embDomain emb = d := by
      ext τ
      by_cases hτ : τ ∈ Set.range emb
      · obtain ⟨r, rfl⟩ := hτ
        rw [Finsupp.embDomain_apply_self]
        simp [d₀, emb, AuxPrimeMarked.ramBlockEmb]
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ hτ]
        by_contra hne
        have hr : AuxPrimeMarked.ramBlock P s τ = b :=
          (Finset.mem_filter.1 (hsupp τ (Finsupp.mem_support_iff.2 (Ne.symm hne)))).2
        exact hτ ⟨⟨τ, hr⟩, rfl⟩
    rw [finsum_eq_single _ d₀]
    · rw [hXprod d₀, hd₀, coeff_monomial, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), smul_eq_mul,
        mul_one, MvPowerSeries.coeff_killCompl, hd₀]
      have hprod1 : d.prod (fun τ n ↦ (if τ ∈ S then (1 : ℂ_[P.d]) else 0) ^ n) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun τ hτ ↦ ?_
        simp [hsupp τ hτ]
      rw [hprod1, one_mul]
    · intro c hc
      have hne : d ≠ c.embDomain emb := fun h ↦ hc (Finsupp.embDomain_injective emb (hd₀.trans h)).symm
      rw [hXprod c, coeff_monomial, ite_eq_right (fun h ↦ (hne h).elim), smul_zero]
  · push Not at hsupp
    obtain ⟨τ, hτ_supp, hτ_not⟩ := hsupp
    have hprod0 : d.prod (fun x n ↦ (if x ∈ S then (1 : ℂ_[P.d]) else 0) ^ n) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hτ_supp (by simp [hτ_not, Finsupp.mem_support_iff.1 hτ_supp])
    rw [hprod0, zero_mul]
    refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
    have hne : d ≠ c.embDomain emb := by
      intro h
      have hnot_range : τ ∉ Set.range emb := by
        rintro ⟨r, rfl⟩
        exact hτ_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, r.property⟩)
      have h0 : d τ = 0 := by
        rw [h, Finsupp.embDomain_of_notMem_range _ _ _ hnot_range]
      exact (Finsupp.mem_support_iff.1 hτ_supp) h0
    rw [hXprod c, coeff_monomial, ite_eq_right (fun h ↦ (hne h).elim), smul_zero]

/-- **Automatic discharge of ramified-block integer-multiplication cubical quotients for EVERY
`n : ℕ` and ANY nonzero `r : P.Φ s → ℂ`** on ONE origin `IntegralMarkedDisk P.d`:
combines `SignedCharts.power_basis_unit_on_disk` with `SignedCharts.norm_constantCoeff_of_originDisk`
and restricts along `MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true)`. -/
theorem SignedCharts.ramBlock_nat_mul_quotient_mem_of_originDisk_all
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ) (hr_ne : ∀ τ, r τ ≠ 0)
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    (n : ℕ) :
    let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
      (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
    let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
    rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) *
      ((θ_ram.rescale (fun q ↦ ιₚ (r q.val))).invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := P.d)).range := by
  intro B_norm θ_ram
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hB0_norm : ‖ιₚ (constantCoeff B)‖ = 1 :=
      Ch.norm_constantCoeff_of_originDisk a r B D hi hB
    have hB0_ne : constantCoeff B ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at hB0_norm; norm_num at hB0_norm
    have hθ_ram1 : constantCoeff (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) = 1 := by
      change coeff 0 (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) = 1
      rw [coeff_rescale, Finsupp.prod_zero_index, one_mul]
      change coeff 0 (MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm) = 1
      rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
      dsimp only [B_norm]
      rw [coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename,
        ← coeff_zero_eq_constantCoeff_apply, coeff_smul, coeff_zero_eq_constantCoeff_apply,
        inv_mul_cancel₀ hB0_ne, map_one]
    refine ⟨1, ?_⟩
    rw [map_one]
    ext d
    simp only [Nat.cast_zero, zero_pow two_ne_zero, pow_zero, mul_one, coeff_one, coeff_rescale]
    by_cases hd : d = 0
    · subst hd
      simp only [ite_true, Finsupp.prod_zero_index, one_mul, coeff_zero_eq_constantCoeff_apply]
      rw [← New.Raynaud.constantCoeff_rescale_mv (fun q ↦ ιₚ (r q.val))]
      exact hθ_ram1.symm
    · rw [ite_eq_right hd]
      obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hd
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hq) (zero_pow hq), zero_mul]
  have hn_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn0
  have hB0_norm : ‖ιₚ (constantCoeff B)‖ = 1 :=
    Ch.norm_constantCoeff_of_originDisk a r B D hi hB
  have hB0_ne : constantCoeff B ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hB0_norm; norm_num at hB0_norm
  have hB0p_ne : ιₚ (constantCoeff B) ≠ 0 := (map_ne_zero ιₚ).2 hB0_ne
  obtain ⟨V, hV_int, hB_eq⟩ := Ch.power_basis_unit_on_disk S hS a r hr_ne B D hi hB n
  -- Push `hB_eq` along `rename Prod.fst : Z₁ → P.Φ s`.
  let B_Φ : MvPowerSeries (P.Φ s) ℂ_[P.d] := MvPowerSeries.rename Prod.fst (B.map ιₚ)
  let V_Φ : MvPowerSeries (P.Φ s) ℂ_[P.d] := MvPowerSeries.rename Prod.fst V
  have hB_norm_eq : B_norm = (ιₚ (constantCoeff B))⁻¹ • B_Φ := by
    dsimp only [B_norm, B_Φ]
    rw [← MvPowerSeries.rename_map Prod.fst ιₚ,
      show ((constantCoeff B)⁻¹ • B).map ιₚ = (ιₚ (constantCoeff B))⁻¹ • B.map ιₚ by
        ext e; simp [coeff_map, map_inv₀], map_smul]
  have hB_Φ_eq : B_Φ ^ (n ^ 2) = B_Φ.rescale (fun _ ↦ (n : ℂ_[P.d])) * V_Φ := by
    have h1 := congrArg (MvPowerSeries.rename Prod.fst) hB_eq
    rw [map_pow, map_mul] at h1
    have hren_res : MvPowerSeries.rename Prod.fst ((B.map ιₚ).rescale (fun _ ↦ (n : ℂ_[P.d]))) =
        B_Φ.rescale (fun _ ↦ (n : ℂ_[P.d])) := by
      dsimp only [B_Φ]
      simp only [rescale_eq_subst, rename_eq_subst]
      rw [subst_comp_subst_apply (.smul_X _) (.X_comp _),
        subst_comp_subst_apply (.X_comp _) (.smul_X _)]
      congr 1; funext z
      simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
        MvPowerSeries.subst_X (.X_comp _)]
    rwa [hren_res] at h1
  let W_Φ : MvPowerSeries (P.Φ s) ℂ_[P.d] := ((ιₚ (constantCoeff B))⁻¹ ^ (n ^ 2 - 1)) • V_Φ
  have hB_norm_rel : B_norm ^ (n ^ 2) = B_norm.rescale (fun _ ↦ (n : ℂ_[P.d])) * W_Φ := by
    have hresc_smul : ((ιₚ (constantCoeff B))⁻¹ • B_Φ).rescale (fun _ ↦ (n : ℂ_[P.d])) =
        (ιₚ (constantCoeff B))⁻¹ • B_Φ.rescale (fun _ ↦ (n : ℂ_[P.d])) := by
      ext d; simp [coeff_rescale, mul_left_comm]
    rw [hB_norm_eq, smul_pow, hB_Φ_eq, hresc_smul]
    dsimp only [W_Φ]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', Nat.sub_add_cancel hn_pos]
  have hB_norm1 : constantCoeff B_norm = 1 := by
    dsimp only [B_norm]
    rw [constantCoeff_map, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hB0_ne, map_one]
  -- Restrict to `θ_ram` and rescale by `r`.
  let emb := AuxPrimeMarked.ramBlockEmb P s true
  let r_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true → ℂ_[P.d] := fun q ↦ ιₚ (r q.val)
  let W_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) ℂ_[P.d] :=
    (MvPowerSeries.killCompl emb W_Φ).rescale r_ram
  have hθ_ram_rel :
      (θ_ram.rescale r_ram) ^ (n ^ 2) =
        rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale r_ram) * W_ram := by
    have h1 := congrArg (fun F ↦ (MvPowerSeries.killCompl emb F).rescale r_ram) hB_norm_rel
    rw [map_pow, map_mul, map_pow, map_mul] at h1
    have hkill_res :
        (MvPowerSeries.killCompl emb (B_norm.rescale (fun _ ↦ (n : ℂ_[P.d])))).rescale r_ram =
          rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale r_ram) := by
      ext d
      simp only [θ_ram, coeff_rescale, MvPowerSeries.coeff_killCompl, Finsupp.prod_embDomain]
      ring
    rwa [hkill_res] at h1
  have hθ_ram1 : constantCoeff (θ_ram.rescale r_ram) = 1 := by
    rw [New.Raynaud.constantCoeff_rescale_mv]
    change coeff 0 (MvPowerSeries.killCompl emb B_norm) = 1
    rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
    exact hB_norm1
  have hW_ram1 : constantCoeff W_ram = 1 := by
    have h0 := congrArg constantCoeff hθ_ram_rel
    rw [map_pow, hθ_ram1, one_pow, map_mul, New.Raynaud.constantCoeff_rescale_mv, hθ_ram1,
      one_mul] at h0
    exact h0.symm
  -- `W_ram` is integral (since `V.rescale r` is integral and `‖(ιₚ (constantCoeff B))⁻¹‖ = 1`),
  -- hence `W_ram.invOfUnit 1 ∈ seriesToCp.range`!
  have hW_ram_int : WildThetaDisc.IntegralCoeffs W_ram := by
    intro d
    dsimp only [W_ram, W_Φ, V_Φ]
    rw [coeff_rescale, MvPowerSeries.coeff_killCompl, coeff_smul, norm_mul, norm_mul, norm_pow,
      norm_inv, hB0_norm, inv_one, one_pow, one_mul]
    set d_Φ : P.Φ s →₀ ℕ := d.embDomain emb
    set d_Z : Z₁ →₀ ℕ := d_Φ.mapDomain (fun τ : P.Φ s ↦ (τ, ()))
    have hV_coeff : coeff d_Φ (MvPowerSeries.rename Prod.fst V) = coeff d_Z V := by
      have hinj : Function.Injective (Prod.fst : Z₁ → P.Φ s) :=
        fun a b hab ↦ Prod.ext hab (Subsingleton.elim _ _)
      have hXprod (c : Z₁ →₀ ℕ) :
          c.prod (fun s_1 e ↦ ((MvPowerSeries.X (R := ℂ_[P.d]) ∘ Prod.fst) s_1) ^ e) =
            MvPowerSeries.monomial (c.mapDomain Prod.fst) 1 := by
        induction c using Finsupp.induction with
        | zero => simp [Finsupp.prod_zero_index, monomial_zero_eq_C]
        | single_add x k c hx hk ih =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
            Finsupp.prod_single_index (h := fun s_1 e ↦
              ((MvPowerSeries.X (R := ℂ_[P.d]) ∘ Prod.fst) s_1) ^ e) (pow_zero _),
            ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          change (monomial (Finsupp.single x.1 1) (1 : ℂ_[P.d])) ^ k *
            monomial (c.mapDomain Prod.fst) 1 = _
          rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one,
            show k • Finsupp.single x.1 1 = Finsupp.single x.1 k by
              ext τ; simp [Finsupp.single_apply]]
      have hd_map : d_Z.mapDomain Prod.fst = d_Φ := by
        dsimp only [d_Z]
        rw [← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
      rw [rename_eq_subst, coeff_subst (.X_comp _), finsum_eq_single _ d_Z]
      · rw [hXprod d_Z, hd_map, coeff_monomial, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
          smul_eq_mul, mul_one]
      · intro c hc
        have hne : d_Φ ≠ c.mapDomain Prod.fst := fun h ↦
          hc (Finsupp.mapDomain_injective hinj (hd_map.trans h)).symm
        rw [hXprod c, coeff_monomial, ite_eq_right (fun h ↦ (hne h).elim), smul_zero]
    have hprod_eq : d.prod (fun q k ↦ r_ram q ^ k) = d_Z.prod (fun z k ↦ (ιₚ (r z.1)) ^ k) := by
      dsimp only [d_Z, d_Φ, r_ram]
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_embDomain]
      rfl
    rw [hV_coeff, hprod_eq, ← norm_mul]
    simpa only [coeff_rescale] using hV_int d_Z
  obtain ⟨UW, hUW⟩ := New.Raynaud.mem_range_seriesToCp_iff.2 hW_ram_int
  have hUW1 : constantCoeff UW = 1 := by
    apply Subtype.ext
    change constantCoeff (seriesToCp UW) = 1
    rwa [hUW]
  refine ⟨UW.invOfUnit 1, ?_⟩
  have hW_inv : seriesToCp (UW.invOfUnit 1) = W_ram.invOfUnit 1 := by
    have h1 := congrArg seriesToCp (mul_invOfUnit UW 1 hUW1)
    rw [map_mul, map_one, hUW] at h1
    have hu : IsUnit W_ram := isUnit_iff_constantCoeff.2 (hW_ram1 ▸ isUnit_one)
    exact hu.mul_left_cancel (h1.trans (mul_invOfUnit W_ram 1 hW_ram1).symm)
  rw [hW_inv]
  have hθ_unit : IsUnit ((θ_ram.rescale r_ram) ^ (n ^ 2)) :=
    (isUnit_iff_constantCoeff.2 (hθ_ram1 ▸ isUnit_one)).pow (n ^ 2)
  have hW_unit : IsUnit W_ram := isUnit_iff_constantCoeff.2 (hW_ram1 ▸ isUnit_one)
  apply hW_unit.mul_right_cancel
  apply hθ_unit.mul_right_cancel
  calc W_ram.invOfUnit 1 * W_ram * (θ_ram.rescale r_ram) ^ (n ^ 2)
      = (θ_ram.rescale r_ram) ^ (n ^ 2) := by rw [invOfUnit_mul W_ram 1 hW_ram1, one_mul]
    _ = rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale r_ram) * W_ram := hθ_ram_rel
    _ = rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale r_ram) *
          (((θ_ram.rescale r_ram).invOfUnit 1) ^ (n ^ 2) * (θ_ram.rescale r_ram) ^ (n ^ 2)) * W_ram := by
        rw [← mul_pow, invOfUnit_mul _ 1 hθ_ram1, one_pow, mul_one]
    _ = rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale r_ram) *
          ((θ_ram.rescale r_ram).invOfUnit 1) ^ (n ^ 2) * W_ram * (θ_ram.rescale r_ram) ^ (n ^ 2) := by
        ring

/-- **Automatic discharge of ramified prime-to-`P.d` cubical quotients (`hnat`) from ONE origin
`IntegralMarkedDisk P.d`:** corollary of `ramBlock_nat_mul_quotient_mem_of_originDisk_all`. -/
theorem SignedCharts.ramBlock_nat_mul_quotient_mem_of_originDisk
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    (n : ℕ) (_hn : P.d.Coprime n) :
    let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
      (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
    let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
    rescale (fun _ ↦ (n : ℂ_[P.d])) (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) *
      ((θ_ram.rescale (fun q ↦ ιₚ (r q.val))).invOfUnit 1) ^ (n ^ 2) ∈
        (seriesToCp (p := P.d)).range :=
  Ch.ramBlock_nat_mul_quotient_mem_of_originDisk_all S hS r (fun τ h0 ↦ by
    have h1 := hr τ
    rw [h0, map_zero, norm_zero] at h1
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 P.d_prime.pos) _).ne' h1.symm) B D i hi hB n

/-- **MASTER GENERAL-`k` FORMAL-GROUP & CUBICAL-MODEL DISCHARGE OF `SignedCharts.HasCanonicalAuxBasis`
(`rankOneForm_at_d` on `ERH.main_of_thetaModel_cubicalSections`):**
reduces ALL THREE blocks of `Ch.HasCanonicalAuxBasis a` simultaneously for every totally real field
`k` and every stage `s : ℕ` (consuming `AuxPrimeRamified`, `AuxPrimeUnramified`,
`SplitWildCubicalDisk.norm_constantCoeff_of_originDisk`, AND
`SignedCharts.ramBlock_nat_mul_quotient_mem_of_originDisk`, which discharges the ramified cubical
off-character quotients automatically from `M.cubical`!) to:
1. ONE origin `IntegralMarkedDisk P.d` `D` at radii `r` (`‖ιₚ (r τ)‖ = P.d ^ (-numer / denom)`),
   chart `i` (`hi`), Taylor reading `B` (`hB`), and section `(S, hS)`;
2. **Cross-block separation (ZERO shrinking!):** `WildThetaDisc.HasIntegralCube B_init` + `[P.δ]`-adjunction
   between the unique ramified `k`-block `B_ram` (`‖ramQ‖ = P.d⁻¹`) and each unramified `k`-block `B_ς`
   (`ς ≠ ς₀`, `‖ιₚ (ς P.δ)‖ = 1`);
3. **Ramified block:** `[ramPi]` formal-group nonlinear part `N_ram` + `[ramPi]` unit quotient
   `1 + ramPi • H_ram` with degree-2 leading form (off-character cubical quotients discharged
   automatically by `ramBlock_nat_mul_quotient_mem_of_originDisk`!);
4. **Unramified block:** either `IsEmpty (AuxPrimeMarked.UnramEmb P s)` (unconditional at `k = ℚ`!)
   or `NativeFormalParamInputs P.d (AuxPrimeMarked.unramWord P s)` on `θ_unram` matching `ιₚ (r τ)`. -/
theorem SignedCharts.hasCanonicalAuxBasis_of_formalGroup_and_cube {a : P.Φ s → ℂ}
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    -- Cross-block separation (`HasIntegralCube` + `[P.δ]`-adjunction on `B_init`):
    (hCube : let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      WildThetaDisc.HasIntegralCube (B_norm.rescale (fun τ ↦ ιₚ (r τ))))
    (hDeltaAdj :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let B_init := B_norm.rescale (fun τ ↦ ιₚ (r τ))
      let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
      ∀ (ς : InfinitePlace k) (hne : ς ≠ P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val),
        let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
        let e : ↥B_ram ⊕ ↥B_ς ↪ P.Φ s :=
          ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
            cases u with
            | inl x => cases v with
              | inl y => exact congrArg Sum.inl (Subtype.ext huv)
              | inr y =>
                have hx := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 x.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hy := (Finset.mem_filter.1 y.2).2
                exact absurd (hy.symm.trans ((congrArg (P.placeRow s) huv.symm).trans hx)) hne
            | inr x => cases v with
              | inl y =>
                have hy := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 y.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hx := (Finset.mem_filter.1 x.2).2
                exact absurd (hx.symm.trans ((congrArg (P.placeRow s) huv).trans hy)) hne
              | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
        WildThetaDisc.IntegralCoeffs
          (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
            (AuxPrimeRamified.ramQ P s) (ιₚ (ς.embedding (P.δ : k)))))
    -- Ramified block formal-group & `[ramPi]`-multiplication inputs (cubical quotients automatic!):
    (N_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hN_low : ∀ q d, d.degree < 2 → coeff d (N_ram q) = 0)
    (hN_mod : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      N_ram q + MvPowerSeries.X ((AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d)
    (hN_eq : ∀ (u : (ZMod P.d)ˣ) q,
      rescale (fun _ ↦ (teichmullerZMod P.d u : ℂ_[P.d])) (seriesToCp (N_ram q)) =
        (teichmullerZMod P.d u : ℂ_[P.d]) • seriesToCp (N_ram q))
    (H_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hH_ram0 : constantCoeff H_ram = 0) (l₀ : valRingCp P.d)
    (hmul_ram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
      ∀ Y : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
        MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d),
        (∀ q, constantCoeff (Y q) = 0) →
        (∀ q d, d.degree ≤ 1 → coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries _ (valRingCp P.d))) →
        (∀ q, rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) (seriesToCp (Y q)) =
          AuxPrimeRamified.ramPi P s • (seriesToCp (Y q) + (seriesToCp (N_ram q)).subst (fun j ↦ seriesToCp (Y j)))) →
        AuxPrimeRamified.ramQ P s • New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) -
          rescale (fun _ ↦ AuxPrimeRamified.ramPi P s)
            (New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val)))) =
          New.mvLogOf (1 + AuxPrimeRamified.ramPi P s •
            (seriesToCp H_ram).subst (fun q ↦ ιₚ (r q.val) • seriesToCp (Y q))))
    (hquad_ram : ∀ d : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →₀ ℕ, d.degree = 2 →
      ‖((coeff d H_ram : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun q e ↦ (ιₚ (r q.val)) ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
            (MvPowerSeries.X q * MvPowerSeries.X (AuxPrimeMarked.ramBlockPermM P s q) :
              MvPowerSeries _ ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖)
    -- Unramified block formal-parameter inputs (or empty unramified block, e.g. `k = ℚ`):
    (h_unram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
      IsEmpty (AuxPrimeMarked.UnramEmb P s) ∨
        ∃ F : NativeFormalParamInputs P.d (AuxPrimeMarked.unramWord P s)
            (rename (Equiv.prodPUnit (AuxPrimeMarked.unramWord P s).Mark).symm
              (rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm θ_unram)),
          ∀ y, (F.t y : ℂ_[P.d]) = ιₚ (r (AuxPrimeMarked.unramWordMarkEquiv P s y).val)) :
    Ch.HasCanonicalAuxBasis a := by
  classical
  have hB0_norm : ‖ιₚ (constantCoeff B)‖ = 1 :=
    Ch.norm_constantCoeff_of_originDisk a r B D hi hB
  have hB0_ne : constantCoeff B ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hB0_norm; norm_num at hB0_norm
  let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
  have hB_norm1 : constantCoeff B_norm = 1 := by
    dsimp only [B_norm]
    rw [constantCoeff_map, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hB0_ne, map_one]
  let B_init : MvPowerSeries (P.Φ s) ℂ_[P.d] := B_norm.rescale (fun τ ↦ ιₚ (r τ))
  have hB_init1 : constantCoeff B_init = 1 := by
    dsimp only [B_init]
    rw [New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
  let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
  let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
  have hθ_ram1 : constantCoeff θ_ram = 1 := by
    change coeff 0 (MvPowerSeries.killCompl _ B_norm) = 1
    rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
    exact hB_norm1
  -- (1) Ramified block via `AuxPrimeRamified.exists_ramified_block_of_formalGroup_and_unit_quotient`.
  have hr_ram : ∀ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
      ‖ιₚ (r q.val)‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))) := fun q ↦ by
    have hq_ram : ‖ιₚ (Φ q.val (P.rE s))‖ < 1 := by
      have hprop := q.property
      simpa [AuxPrimeMarked.ramBlock] using hprop
    rw [hr q.val, AuxPrimeRamified.radius_eq_of_ram P s hq_ram]
  obtain ⟨W_ram, Ξ_ram, c_ram, -, hΞ_ram0, hrf, hrh⟩ :=
    AuxPrimeRamified.exists_ramified_block_of_formalGroup_and_unit_quotient P s
      (AuxPrimeMarked.ramBlockPermG P s) (AuxPrimeMarked.ramBlockPermM P s)
      hr_ram hθ_ram1 (fun n hn ↦ Ch.ramBlock_nat_mul_quotient_mem_of_originDisk S hS r hr B D i hi hB n hn)
      N_ram hN_low hN_mod hN_eq H_ram hH_ram0 l₀ hmul_ram hquad_ram
  -- (2) Unramified block via `AuxPrimeUnramified.exists_unramified_block_of_formalParamInputs` (or empty).
  have h_unram_out :
      ∃ (W_unram Ξ_unram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) (valRingCp P.d)),
        constantCoeff Ξ_unram = 0 ∧
        θ_unram.rescale (fun q ↦ ιₚ (r q.val)) = seriesToCp W_unram *
          New.expSubst (((auxPrimeClassScale P.d false : ℂ_[P.d]) * auxPrimeCommonKappa P.d) •
            seriesToCp Ξ_unram) ∧
        (∃ (Y : AuxPrimeMarked.UnramEmb P s → MvPowerSeries (AuxPrimeMarked.unramWord P s).Mark (valRingCp P.d)),
          (∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y)) ∧
          (∀ y, MvPowerSeries.C (P.d : valRingCp P.d) ∣ Y ((AuxPrimeMarked.unramWord P s).g y) -
            ((if h : (AuxPrimeMarked.unramWord P s).mark ((AuxPrimeMarked.unramWord P s).g y) then
                MvPowerSeries.X (⟨(AuxPrimeMarked.unramWord P s).g y, h⟩ : (AuxPrimeMarked.unramWord P s).Mark) else 0) +
              (Y y) ^ P.d)) ∧
          ∃ (terms : ℕ) (src : Fin terms → AuxPrimeMarked.UnramEmb P s) (exp : Fin terms → ℕ)
            (ca ca' : Fin terms → valRingCp P.d),
            MvPowerSeries.C (P.d : valRingCp P.d) ∣ rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm Ξ_unram - ∑ j,
              let A := Y (src j) ^ P.d ^ exp j *
                Y ((AuxPrimeMarked.unramWord P s).c ((AuxPrimeMarked.unramWord P s).g^[exp j] (src j)))
              MvPowerSeries.C (ca j) * A + MvPowerSeries.C (ca' j) * A ^ P.d) := by
    rcases h_unram with hempty | ⟨F, hFt⟩
    · have : IsEmpty (AuxPrimeMarked.UnramEmb P s) := hempty
      have : IsEmpty (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) :=
        (AuxPrimeMarked.unramWordMarkEquiv P s).symm.isEmpty
      refine ⟨1, 0, by simp, ?_, fun y ↦ (hempty.false y).elim, fun y ↦ (hempty.false y).elim,
        fun y ↦ (hempty.false y).elim, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      · have hθ_u1 : constantCoeff θ_unram = 1 := by
          change coeff 0 (MvPowerSeries.killCompl _ B_norm) = 1
          rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
          exact hB_norm1
        have h0_exp : New.expSubst (0 : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) ℂ_[P.d]) = 1 := by
          simpa using New.expSubst_nsmul
            (g := (0 : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) ℂ_[P.d]))
            (by simp) 0
        rw [map_zero, smul_zero, h0_exp, map_one, mul_one]
        ext d
        have hd0 : d = 0 := Subsingleton.elim d 0
        subst hd0
        rw [coeff_zero_eq_constantCoeff_apply, New.Raynaud.constantCoeff_rescale_mv, hθ_u1]
        simp
      · simp only [map_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        exact dvd_zero _
    · obtain ⟨W_u, Ξ_u, hΞ_u0, huf, hrec⟩ :=
        AuxPrimeUnramified.exists_unramified_block_of_formalParamInputs
          (AuxPrimeMarked.unramWord P s) (AuxPrimeMarked.unramWordMarkEquiv P s) F
      have hscale : (fun q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false ↦
          (F.t ((AuxPrimeMarked.unramWordMarkEquiv P s).symm q) : ℂ_[P.d])) =
          fun q ↦ ιₚ (r q.val) := by
        funext q; rw [hFt, Equiv.apply_symm_apply]
      rw [hscale] at huf
      exact ⟨W_u, Ξ_u, hΞ_u0, huf, hrec⟩
  obtain ⟨W_unram, Ξ_unram, hΞ_unram0, huf, hur⟩ := h_unram_out
  -- (3) Cross-block residual via `AuxPrimeRamified.integral_twoBlock_residual_of_cube_and_delta_adj`!
  let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
  let B_unram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ¬‖ιₚ (Φ τ (P.rE s))‖ < 1
  obtain ⟨hres_init_int, hfac_init⟩ :=
    AuxPrimeRamified.integral_twoBlock_residual_of_cube_and_delta_adj P s hB_init1 hCube hDeltaAdj
  -- Rescale the residual back from `B_init = B_norm.rescale r` to `B_norm` (and multiply by `ιₚ (constantCoeff B)`).
  have hB_ram_eq : B_ram = Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = true := by
    ext τ; simp [B_ram, AuxPrimeMarked.ramBlock]
  have hB_unram_eq : B_unram = Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = false := by
    ext τ; simp [B_unram, AuxPrimeMarked.ramBlock]
  have hface_res (S : Finset (P.Φ s)) :
      WildThetaDisc.face S B_init = (WildThetaDisc.face S B_norm).rescale (fun τ ↦ ιₚ (r τ)) := by
    dsimp only [B_init, WildThetaDisc.face]
    rw [rescale_rescale, rescale_rescale, mul_comm]
  have hr_ne (τ : P.Φ s) : ιₚ (r τ) ≠ 0 := by
    have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
    exact norm_pos_iff.1 (by rw [hr τ]; exact Real.rpow_pos_of_pos hP_pos _)
  let res_Φ : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    C (ιₚ (constantCoeff B)) * WildThetaDisc.subsetPairQuotient B_norm B_ram B_unram
  let residual : MvPowerSeries Z₁ ℂ_[P.d] := rename (fun τ : P.Φ s ↦ (τ, ())) res_Φ
  have hres_rescale_Φ : res_Φ.rescale (fun τ ↦ ιₚ (r τ)) =
      C (ιₚ (constantCoeff B)) * WildThetaDisc.subsetPairQuotient B_init B_ram B_unram := by
    have h1_norm : constantCoeff (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm) = 1 := by
      simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
    have h1_init : constantCoeff (WildThetaDisc.face B_ram B_init * WildThetaDisc.face B_unram B_init) = 1 := by
      simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_init1]
    have hinv_res :
        ((WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm).invOfUnit 1).rescale
            (fun τ ↦ ιₚ (r τ)) =
          (WildThetaDisc.face B_ram B_init * WildThetaDisc.face B_unram B_init).invOfUnit 1 := by
      have hmul := congrArg (rescale (fun τ ↦ ιₚ (r τ))) (mul_invOfUnit _ 1 h1_norm)
      rw [map_mul, map_mul, ← hface_res B_ram, ← hface_res B_unram, map_one] at hmul
      have hu : IsUnit (WildThetaDisc.face B_ram B_init * WildThetaDisc.face B_unram B_init) :=
        isUnit_iff_constantCoeff.2 (h1_init ▸ isUnit_one)
      exact hu.mul_left_cancel (hmul.trans (mul_invOfUnit _ 1 h1_init).symm)
    dsimp only [res_Φ, WildThetaDisc.subsetPairQuotient]
    rw [map_mul, map_mul, show (C (ιₚ (constantCoeff B))).rescale (fun τ ↦ ιₚ (r τ)) =
      C (ιₚ (constantCoeff B)) by rw [rescale_eq_subst, subst_C], ← hface_res (B_ram ∪ B_unram), hinv_res]
  have hres_int : residual.rescale (fun z ↦ ιₚ (r z.1)) ∈ seriesToCp.range := by
    have hres_Φ_int : WildThetaDisc.IntegralCoeffs (res_Φ.rescale (fun τ ↦ ιₚ (r τ))) := by
      rw [hres_rescale_Φ]
      intro d
      rw [coeff_C_mul, norm_mul, hB0_norm, one_mul]
      exact hres_init_int d
    obtain ⟨L, hL⟩ := New.Raynaud.mem_range_seriesToCp_iff.2 hres_Φ_int
    refine ⟨rename (fun τ : P.Φ s ↦ (τ, ())) L, ?_⟩
    have hcomm : residual.rescale (fun z ↦ ιₚ (r z.1)) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (res_Φ.rescale (fun τ ↦ ιₚ (r τ))) := by
      dsimp only [residual]
      simp only [rescale_eq_subst, rename_eq_subst]
      rw [subst_comp_subst_apply (.X_comp _) (.smul_X _),
        subst_comp_subst_apply (.smul_X _) (.X_comp _)]
      congr 1; funext τ
      simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _),
        MvPowerSeries.subst_X (.X_comp _)]
    rw [hcomm, ← hL]
    exact (MvPowerSeries.rename_map _ _ _).symm
  have hphys : B.map ιₚ = rename AuxPrimeMarked.rowVar θ_ram *
      rename AuxPrimeMarked.rowVar θ_unram * residual := by
    have hB_Φ : B.map ιₚ = rename (fun τ : P.Φ s ↦ (τ, ())) (C (ιₚ (constantCoeff B)) * B_norm) := by
      have hren_id : rename (fun τ : P.Φ s ↦ (τ, ())) (rename Prod.fst ((constantCoeff B)⁻¹ • B)) =
          (constantCoeff B)⁻¹ • B := by
        rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.X_comp _)]
        have hcomp : (fun s_1 : P.Φ s × Unit ↦
            subst (MvPowerSeries.X (R := ℂ) ∘ fun τ : P.Φ s ↦ (τ, ()))
              ((MvPowerSeries.X (R := ℂ) ∘ Prod.fst) s_1)) =
            MvPowerSeries.X (R := ℂ) := by
          funext ⟨τ, ⟨⟩⟩; simp [subst_X (.X_comp _)]
        rw [hcomp, subst_self]; rfl
      rw [map_mul, rename_C, show rename (fun τ : P.Φ s ↦ (τ, ())) B_norm =
        (rename (fun τ : P.Φ s ↦ (τ, ())) (rename Prod.fst ((constantCoeff B)⁻¹ • B))).map ιₚ from
          (MvPowerSeries.rename_map (fun τ : P.Φ s ↦ (τ, ())) ιₚ _), hren_id, ← smul_eq_C_mul,
        show ((constantCoeff B)⁻¹ • B).map ιₚ = (ιₚ (constantCoeff B))⁻¹ • B.map ιₚ by
          ext d; simp [coeff_map, map_inv₀],
        smul_smul, mul_inv_cancel₀ ((map_ne_zero ιₚ).2 hB0_ne), one_smul]
    have hfac_norm : B_norm = WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm *
        WildThetaDisc.subsetPairQuotient B_norm B_ram B_unram := by
      have hunion : B_ram ∪ B_unram = Finset.univ := by
        ext τ; simp only [B_ram, B_unram, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hface_univ : WildThetaDisc.face (Finset.univ : Finset (P.Φ s)) B_norm = B_norm := by
        simp only [WildThetaDisc.face, Finset.mem_univ, ↓reduceIte]
        change rescale 1 B_norm = B_norm
        rw [rescale_one, RingHom.id_apply]
      have h1_prod : constantCoeff (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm) = 1 := by
        simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
      unfold WildThetaDisc.subsetPairQuotient
      rw [hunion, hface_univ, mul_comm (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm),
        mul_assoc, invOfUnit_mul _ 1 h1_prod, mul_one]
    have hrow_ram : rename AuxPrimeMarked.rowVar θ_ram =
        rename (fun τ : P.Φ s ↦ (τ, ())) (WildThetaDisc.face B_ram B_norm) := by
      rw [hB_ram_eq, ← rename_ramBlockEmb_killCompl P s true B_norm, rename_rename]
      rfl
    have hrow_unram : rename AuxPrimeMarked.rowVar θ_unram =
        rename (fun τ : P.Φ s ↦ (τ, ())) (WildThetaDisc.face B_unram B_norm) := by
      rw [hB_unram_eq, ← rename_ramBlockEmb_killCompl P s false B_norm, rename_rename]
      rfl
    rw [hB_Φ, hrow_ram, hrow_unram]
    dsimp only [residual, res_Φ]
    rw [← map_mul, ← map_mul]
    congr 1
    conv_lhs => rw [hfac_norm]
    ring
  exact ⟨r, B, D, i, hr, hi, hB, (fun τ ↦ ιₚ (r τ)), θ_ram, W_ram, Ξ_ram, (fun _ ↦ c_ram), (fun _ ↦ 0), θ_unram, W_unram, Ξ_unram, residual,
    hr, hΞ_ram0, hrf, by simpa only [Finset.smul_sum, zero_smul, Finset.sum_const_zero, add_zero] using hrh, hΞ_unram0, huf, hur, hres_int, hphys⟩

/-- Direct general-`k` `AuxPrimeRankOneForm` (`rankOneForm_at_d`) corollary of
`SignedCharts.hasCanonicalAuxBasis_of_formalGroup_and_cube`. -/
theorem SignedCharts.auxPrimeRankOneForm_of_formalGroup_and_cube {a : P.Φ s → ℂ}
    (T : ThetaModel P s) (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (hunit : ∃ γ, ‖ιₚ (ratShift γ (Ch.sectionFunction S) 0)‖ = 1)
    (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    (hCube : let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      WildThetaDisc.HasIntegralCube (B_norm.rescale (fun τ ↦ ιₚ (r τ))))
    (hDeltaAdj :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let B_init := B_norm.rescale (fun τ ↦ ιₚ (r τ))
      let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
      ∀ (ς : InfinitePlace k) (hne : ς ≠ P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val),
        let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
        let e : ↥B_ram ⊕ ↥B_ς ↪ P.Φ s :=
          ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
            cases u with
            | inl x => cases v with
              | inl y => exact congrArg Sum.inl (Subtype.ext huv)
              | inr y =>
                have hx := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 x.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hy := (Finset.mem_filter.1 y.2).2
                exact absurd (hy.symm.trans ((congrArg (P.placeRow s) huv.symm).trans hx)) hne
            | inr x => cases v with
              | inl y =>
                have hy := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 y.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hx := (Finset.mem_filter.1 x.2).2
                exact absurd (hx.symm.trans ((congrArg (P.placeRow s) huv).trans hy)) hne
              | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
        WildThetaDisc.IntegralCoeffs
          (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
            (AuxPrimeRamified.ramQ P s) (ιₚ (ς.embedding (P.δ : k)))))
    (N_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hN_low : ∀ q d, d.degree < 2 → coeff d (N_ram q) = 0)
    (hN_mod : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      N_ram q + MvPowerSeries.X ((AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d)
    (hN_eq : ∀ (u : (ZMod P.d)ˣ) q,
      rescale (fun _ ↦ (teichmullerZMod P.d u : ℂ_[P.d])) (seriesToCp (N_ram q)) =
        (teichmullerZMod P.d u : ℂ_[P.d]) • seriesToCp (N_ram q))
    (H_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hH_ram0 : constantCoeff H_ram = 0) (l₀ : valRingCp P.d)
    (hmul_ram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
      ∀ Y : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
        MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d),
        (∀ q, constantCoeff (Y q) = 0) →
        (∀ q d, d.degree ≤ 1 → coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries _ (valRingCp P.d))) →
        (∀ q, rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) (seriesToCp (Y q)) =
          AuxPrimeRamified.ramPi P s • (seriesToCp (Y q) + (seriesToCp (N_ram q)).subst (fun j ↦ seriesToCp (Y j)))) →
        AuxPrimeRamified.ramQ P s • New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) -
          rescale (fun _ ↦ AuxPrimeRamified.ramPi P s)
            (New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val)))) =
          New.mvLogOf (1 + AuxPrimeRamified.ramPi P s •
            (seriesToCp H_ram).subst (fun q ↦ ιₚ (r q.val) • seriesToCp (Y q))))
    (hquad_ram : ∀ d : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →₀ ℕ, d.degree = 2 →
      ‖((coeff d H_ram : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun q e ↦ (ιₚ (r q.val)) ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
            (MvPowerSeries.X q * MvPowerSeries.X (AuxPrimeMarked.ramBlockPermM P s q) :
              MvPowerSeries _ ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖)
    (h_unram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
      IsEmpty (AuxPrimeMarked.UnramEmb P s) ∨
        ∃ F : NativeFormalParamInputs P.d (AuxPrimeMarked.unramWord P s)
            (rename (Equiv.prodPUnit (AuxPrimeMarked.unramWord P s).Mark).symm
              (rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm θ_unram)),
          ∀ y, (F.t y : ℂ_[P.d]) = ιₚ (r (AuxPrimeMarked.unramWordMarkEquiv P s y).val)) :
    AuxPrimeRankOneForm T a :=
  (Ch.hasCanonicalAuxBasis_of_formalGroup_and_cube S hS r hr B D i hi hB hCube hDeltaAdj
    N_ram hN_low hN_mod hN_eq H_ram hH_ram0 l₀ hmul_ram hquad_ram h_unram).rankOneForm Ch T S hS hunit

/-! ## Automatic Cross-Block Cube & CM Rosati Adjunction on ONE Origin `IntegralMarkedDisk` -/

section OriginDiskCubeAndRosati

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open New.MarkedFrame New.Variety New.Space Filter Topology

private lemma constantCoeff_rescale_any {σ A : Type*} [CommRing A]
    (a : σ → A) (F : MvPowerSeries σ A) :
    constantCoeff (rescale a F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
    coeff_zero_eq_constantCoeff_apply]

private lemma alongLine_C {X : Type} [Fintype X] (v : X → ℂ) (c : ℂ) :
    alongLine v (MvPowerSeries.C c) = PowerSeries.C c := by
  change (rename fun _ : X ↦ ()) (rescale v (MvPowerSeries.C c)) = PowerSeries.C c
  rw [rescale_eq_subst, subst_C, rename_C]; rfl

private lemma alongLine_rescale_rename_prod_fst {X : Type} [Fintype X]
    (c : ℂ) (r v : X → ℂ) (B : MvPowerSeries (X × Unit) ℂ) :
    alongLine v ((MvPowerSeries.rename Prod.fst (c • B)).rescale r) =
      PowerSeries.C c * alongLine (fun q : X × Unit ↦ v q.1) (B.rescale (fun q ↦ r q.1)) := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_C_mul]
  change coeff (Finsupp.single () n) (rename (fun _ : X ↦ ()) (rescale v ((rename Prod.fst (c • B)).rescale r))) =
    c * coeff (Finsupp.single () n) (rename (fun _ : X × Unit ↦ ()) (rescale (fun q ↦ v q.1) (B.rescale (fun q ↦ r q.1))))
  rw [rescale_rescale, rescale_rescale, coeff_rename, coeff_rename, Finset.mul_sum]
  refine Finset.sum_nbij (fun d : X →₀ ℕ ↦ d.mapDomain (fun τ : X ↦ (τ, ()))) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd ⊢
    rw [← hd, ← Finsupp.mapDomain_comp]
  · intro d₁ _ d₂ _ h
    exact Finsupp.mapDomain_injective (fun _ _ hab ↦ (Prod.mk.inj hab).1) h
  · intro d hd
    refine ⟨d.mapDomain Prod.fst, ?_, ?_⟩
    · simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd ⊢
      rw [← hd, ← Finsupp.mapDomain_comp]
    · change (d.mapDomain Prod.fst).mapDomain (fun τ : X ↦ (τ, ())) = d
      rw [← Finsupp.mapDomain_comp]
      have hid : (fun τ : X ↦ (τ, ())) ∘ Prod.fst = id := by funext ⟨τ, ⟨⟩⟩; rfl
      rw [hid, Finsupp.mapDomain_id]
  · intro d _
    have hren : coeff d (rename Prod.fst (c • B)) = c * coeff (d.mapDomain (fun τ : X ↦ (τ, ()))) B := by
      rw [coeff_rename, Finset.sum_eq_single (d.mapDomain (fun τ : X ↦ (τ, ())))]
      · rw [coeff_smul]
      · intro b hb hne
        exfalso; apply hne
        have h1 : b.mapDomain Prod.fst = d := (Set.Finite.mem_toFinset _).1 hb
        rw [← h1, ← Finsupp.mapDomain_comp]
        have hid : (fun τ : X ↦ (τ, ())) ∘ Prod.fst = id := by funext ⟨τ, ⟨⟩⟩; rfl
        rw [hid, Finsupp.mapDomain_id]
      · intro hnot
        exfalso; apply hnot
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, ← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
    rw [coeff_rescale, coeff_rescale, hren, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
      (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Pi.mul_apply]
    ring

private lemma integralMarkedDisk_comp_map_subtype_eq_taylorPoint
    {Y : Scheme.{0}} {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ Y)}
    (D : IntegralMarkedDisk p e)
    {q : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ Y}
    (hq : IsTaylorPoint e q) :
    specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ D.point = q := by
  obtain ⟨U, hU, hDU⟩ := exists_isAffineOpen_landsIn D.point
  have h0U : LandsIn (e 0) U := D.lands_center hDU
  have hxU : LandsIn (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ D.point) U :=
    hDU.comp _
  refine PointFn.point_eq_of_ofSection_eq hU hxU (hq h0U).1 fun a ↦ eq_of_forall_alongLine fun v ↦ ?_
  rw [PointFn.isRegularOn_ofSection a (CommRingCat.ofHom (MvPowerSeries.map (embValRing (p := p)).subtype))
      D.point hDU]
  change rename (fun _ : X ↦ ()) (rescale v ((PointFn.ofSection a _ D.point).map (embValRing (p := p)).subtype)) = _
  rw [(D.reads (PointFn.ofSection a) (PointFn.isRegularOn_ofSection a) hDU v).2,
    (hq h0U).2 _ (PointFn.isRegularOn_ofSection a) v]

private lemma originDisk_comp_hom
    {K E X : Type} [Field K] [Field E] [CMType E] [WeilData E] [Fintype X]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (x : (X → ℂ) → (InfinitePlace E × Unit → ℂ)) (hx : AnalyticAt ℂ x 0)
    (D : IntegralMarkedDisk p (fun z ↦ (C.integralChartPoint (p := p) (x z)).left)) :
    (C.originDisk x D).point ≫ M.group.hom =
      specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) ≫
        integralBase σ p := by
  let D₀ := C.originDisk x D
  have hhol : HolomorphicAt (fun z ↦ C.point (x z)) 0 := (C.holomorphic (x 0)).comp hx
  obtain ⟨q, hq⟩ := exists_isTaylorPoint (fun z ↦ C.point (x z)) hhol
  have hq_eq : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ D₀.point = q :=
    integralMarkedDisk_comp_map_subtype_eq_taylorPoint D₀ hq
  have hq_base : IsTaylorPoint (fun _ : X → ℂ ↦ complexBase σ) (q ≫ M.group.hom) := by
    have hcomp := hq.comp_hom M.group.hom
    have hfun : (fun z : X → ℂ ↦ C.point (x z) ≫ M.group.hom) = fun _ ↦ complexBase σ := by
      funext z; exact (C.expMap (x z)).w
    rwa [hfun] at hcomp
  have hC_base : IsTaylorPoint (fun _ : X → ℂ ↦ complexBase σ)
      (specMap (MvPowerSeries.C : ℂ →+* MvPowerSeries X ℂ) ≫ complexBase σ) := by
    intro U hU
    refine ⟨hU.comp _, fun g hg v ↦ ?_⟩
    rw [hg (CommRingCat.ofHom MvPowerSeries.C) (complexBase σ) hU]
    change alongLine v (MvPowerSeries.C (g _ (complexBase σ))) = taylorAtZero (fun _ ↦ g _ (complexBase σ))
    rw [alongLine_C, taylorAtZero_const]
  have hgen : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ (D₀.point ≫ M.group.hom) =
      specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫
        (specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) ≫
          integralBase σ p) := by
    rw [← Category.assoc, hq_eq, hq_base.unique hC_base, ← Category.assoc]
    have h1 : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫
        specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) =
        specMap (MvPowerSeries.C : ℂ →+* MvPowerSeries X ℂ) ≫ specMap (embValRing (p := p)).subtype := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r; simp
    rw [h1, Category.assoc]
    congr 1
    change complexBase σ = specMap (embValRing (p := p)).subtype ≫ integralBase σ p
    dsimp only [complexBase, integralBase, specMap]
    rw [← Spec.map_comp]
    rfl
  have hring : Spec.preimage (D₀.point ≫ M.group.hom) ≫
      CommRingCat.ofHom (MvPowerSeries.map (embValRing (p := p)).subtype) =
      Spec.preimage (specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) ≫
        integralBase σ p) ≫ CommRingCat.ofHom (MvPowerSeries.map (embValRing (p := p)).subtype) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hgen
  have hpre : Spec.preimage (D₀.point ≫ M.group.hom) =
      Spec.preimage (specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) ≫
        integralBase σ p) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro r
    have h1 : ((Spec.preimage (D₀.point ≫ M.group.hom)).hom r).map (embValRing (p := p)).subtype =
        ((Spec.preimage (specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries X (embValRing (p := p))) ≫
          integralBase σ p)).hom r).map (embValRing (p := p)).subtype :=
      congrArg (fun g ↦ g.hom r) hring
    exact MvPowerSeries.ext fun d ↦ Subtype.ext (by
      have hd := congrArg (coeff d) h1
      rw [coeff_map, coeff_map] at hd
      exact hd)
  simpa [Spec.map_preimage] using congrArg Spec.map hpre

/-- **Automatic `WildThetaDisc.HasIntegralCube` on ONE origin `IntegralMarkedDisk p` (any odd prime `p ≥ 3`,
ZERO `[HasProjEmbedding]`!):**
discharges `hCube` directly from `par : M.line.picClass.ParallelogramLaw`
and ONE origin `IntegralMarkedDisk p` `D` with `hi` and `hB` (ZERO extra cube hypotheses!). -/
theorem SignedCharts.hasIntegralCube_on_auxOriginDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M (P.E s))
    (hp3 : 3 ≤ p) (par : M.line.picClass.ParallelogramLaw)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := p)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * a q.1) * z q) i)) :
    let B_norm : MvPowerSeries (P.Φ s) ℂ_[p] :=
      (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
    WildThetaDisc.HasIntegralCube (B_norm.rescale (fun τ ↦ ιₚ (r τ))) := by
  intro B_norm
  let x : (P.Φ s × Unit → ℂ) → (P.Φ s × Unit → ℂ) := fun z q ↦ (r q.1 * a q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]
  have hx_ana : AnalyticAt ℂ x 0 := by
    dsimp only [x]
    exact AnalyticAt.pi fun q ↦ analyticAt_const.mul
      ((ContinuousLinearMap.proj q : (P.Φ s × Unit → ℂ) →L[ℂ] ℂ).analyticAt (0 : P.Φ s × Unit → ℂ))
  let D₀ := C.originDisk x D
  have hi₀ : LandsIn (C.point 0) (M.line.opens i) := by
    simpa [hx0] using D₀.lands_center hi
  have hB0_eq : constantCoeff B = C.basis 0 i := by
    have h0 := congrArg PowerSeries.constantCoeff (hB 0).2
    have hlhs : PowerSeries.constantCoeff (rename (fun _ : P.Φ s × Unit ↦ ())
        (rescale (0 : P.Φ s × Unit → ℂ) (B.rescale (fun q ↦ r q.1)))) = constantCoeff B := by
      change PowerSeries.constantCoeff (alongLine (0 : P.Φ s × Unit → ℂ) (B.rescale (fun q ↦ r q.1))) = _
      rw [constantCoeff_alongLine, constantCoeff_rescale_any]
    have hrhs : PowerSeries.constantCoeff (taylorAtZero fun c : ℂ ↦ C.basis (x (c • 0)) i) = C.basis 0 i := by
      simp [hx0, taylorAtZero_const]
    exact hlhs.symm.trans (h0.trans hrhs)
  have hB0_ne : constantCoeff B ≠ 0 := hB0_eq ▸ C.nonzero 0 i hi₀
  -- Define the normalized unit `u ∈ (MvPowerSeries (P.Φ s) ℂ)ˣ` matching `B_norm.rescale r`.
  let u_val : MvPowerSeries (P.Φ s) ℂ :=
    (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).rescale r
  have hu1 : constantCoeff u_val = 1 := by
    dsimp only [u_val]
    rw [constantCoeff_rescale_any, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hB0_ne]
  let u : (MvPowerSeries (P.Φ s) ℂ)ˣ := (isUnit_iff_constantCoeff.2 (hu1 ▸ isUnit_one)).unit
  have hu_val : u.val = u_val := IsUnit.unit_spec _
  let A : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
    { toFun := fun v q ↦ (r q.1 * a q.1) * v q.1
      map_add' := fun v w ↦ by ext q; simp [mul_add]
      map_smul' := fun c v ↦ by ext q; simp; ring }
  have hu_line : ∀ v : P.Φ s → ℂ, alongLine v u.val =
      taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i) := by
    intro v
    rw [hu_val]
    have hsmul : (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i) =
        fun c : ℂ ↦ (constantCoeff B)⁻¹ * C.basis (x (c • (fun q : P.Φ s × Unit ↦ v q.1))) i := by
      funext c
      rw [hB0_eq, div_eq_inv_mul]
      congr 2; ext q; simp [A, x]; ring
    rw [hsmul, taylorAtZero_mul analyticAt_const (hB (fun q ↦ v q.1)).1, taylorAtZero_const,
      ← (hB (fun q ↦ v q.1)).2]
    exact alongLine_rescale_rename_prod_fst (constantCoeff B)⁻¹ r v B
  -- Construct the 3-fold integral formal disk `t₃_emb` on `T₃ = M.group ⊗ (M.group ⊗ M.group)`.
  let R₃ := MvPowerSeries (Fin 3 × P.Φ s) (embValRing (p := p))
  let base₃ : Spec (CommRingCat.of R₃) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (MvPowerSeries.C : embValRing (p := p) →+* R₃) ≫ integralBase σ p
  have hD₀_hom : D₀.point ≫ M.group.hom =
      specMap (MvPowerSeries.C : embValRing (p := p) →+* MvPowerSeries (P.Φ s × Unit) (embValRing (p := p))) ≫
        integralBase σ p := originDisk_comp_hom C x hx_ana D
  let incl (j : Fin 3) : MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)) →+* R₃ :=
    (MvPowerSeries.rename (fun q : P.Φ s × Unit ↦ (j, q.1))).toRingHom
  have hincl_C (j : Fin 3) : (incl j).comp MvPowerSeries.C = MvPowerSeries.C := by
    ext c; simp [incl]
  let f₃ (j : Fin 3) : Over.mk base₃ ⟶ M.group :=
    Over.homMk (specMap (incl j) ≫ D₀.point) (by
      rw [Category.assoc, hD₀_hom, ← Category.assoc, ← Spec.map_comp]
      change specMap ((incl j).comp MvPowerSeries.C) ≫ integralBase σ p = base₃
      rw [hincl_C])
  let t₃_over : Over.mk base₃ ⟶ M.group ⊗ (M.group ⊗ M.group) :=
    lift (f₃ 0) (lift (f₃ 1) (f₃ 2))
  let t₃_emb : Spec (CommRingCat.of R₃) ⟶ (M.group ⊗ (M.group ⊗ M.group)).left := t₃_over.left
  -- `constantCoeff` specialization of `t₃_emb` is the zero section `integralBase σ p ≫ (0, 0, 0)`.
  have ht₃_const : specMap (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := embValRing (p := p))) ≫ t₃_emb =
      integralBase σ p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group ⊗ (M.group ⊗ M.group)).left := by
    let base₀ : Spec (CommRingCat.of (embValRing (p := p))) ⟶ Spec (CommRingCat.of (𝓞 K)) := integralBase σ p
    have hcc_base : specMap (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := embValRing (p := p))) ≫
        base₃ = base₀ := by
      dsimp only [base₃, base₀]
      rw [← Category.assoc, ← Spec.map_comp]
      have h1 : (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := embValRing (p := p))).comp MvPowerSeries.C =
          RingHom.id _ := by ext c; simp
      change specMap ((MvPowerSeries.constantCoeff.comp MvPowerSeries.C)) ≫ integralBase σ p = integralBase σ p
      rw [h1]
      change Spec.map (𝟙 _) ≫ integralBase σ p = integralBase σ p
      rw [Spec.map_id, Category.id_comp]
    let lhs_ov : Over.mk base₀ ⟶ M.group ⊗ (M.group ⊗ M.group) :=
      Over.homMk (specMap MvPowerSeries.constantCoeff ≫ t₃_emb)
        (by rw [Category.assoc, t₃_over.w]; exact hcc_base)
    let rhs_ov : Over.mk base₀ ⟶ M.group ⊗ (M.group ⊗ M.group) :=
      (Over.homMk base₀ (Category.comp_id _) : Over.mk base₀ ⟶ 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K))))) ≫
        (0 : 𝟙_ _ ⟶ M.group ⊗ (M.group ⊗ M.group))
    suffices h : lhs_ov = rhs_ov from congrArg Over.Hom.left h
    have hproj (j : Fin 3) : lhs_ov ≫ proj₃ M j = rhs_ov ≫ proj₃ M j := by
      apply Over.OverMorphism.ext
      change (specMap MvPowerSeries.constantCoeff ≫ t₃_over.left) ≫ (proj₃ M j).left =
        (base₀ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group ⊗ (M.group ⊗ M.group)).left) ≫
          (proj₃ M j).left
      rw [Category.assoc, ← Over.comp_left, Category.assoc, ← Over.comp_left]
      have htj : t₃_over ≫ proj₃ M j = f₃ j := by fin_cases j <;> simp [t₃_over, proj₃]
      have h0j : (0 : 𝟙_ _ ⟶ M.group ⊗ (M.group ⊗ M.group)) ≫ proj₃ M j = 0 := by fin_cases j <;> simp [proj₃]
      rw [htj, h0j]
      change specMap MvPowerSeries.constantCoeff ≫ specMap (incl j) ≫ D₀.point =
        integralBase σ p ≫ M.origin
      rw [← Category.assoc, ← Spec.map_comp]
      have hcc_incl : (MvPowerSeries.constantCoeff (σ := Fin 3 × P.Φ s) (R := embValRing (p := p))).comp (incl j) =
          MvPowerSeries.constantCoeff := by
        ext f; simp [incl]
      change specMap ((MvPowerSeries.constantCoeff).comp (incl j)) ≫ D₀.point = integralBase σ p ≫ M.origin
      rw [hcc_incl]
      exact C.originDisk_constantCoeff_eq_origin x hx0 D
    exact CartesianMonoidalCategory.hom_ext _ _ (hproj 0)
      (CartesianMonoidalCategory.hom_ext _ _
        ((Category.assoc ..).trans ((hproj 1).trans (Category.assoc ..).symm))
        ((Category.assoc ..).trans ((hproj 2).trans (Category.assoc ..).symm)))
  have ht₃_emb_lands : LandsIn t₃_emb ((tripleLine M).opens (diagonalCubeIndex i)) := by
    apply landsIn_of_constantCoeff
    rw [ht₃_const]
    have h0_in : LandsIn (integralBase σ p ≫ M.origin) (M.line.opens i) := by
      rw [← C.originDisk_constantCoeff_eq_origin x hx0 D]
      exact hi.comp _
    have hproj0 : ∀ j : Fin 3, (0 : 𝟙_ _ ⟶ M.group ⊗ (M.group ⊗ M.group)) ≫ proj₃ M j = 0 := fun j ↦ by
      fin_cases j <;> simp [proj₃]
    have hadd0 (g : M.group ⊗ (M.group ⊗ M.group) ⟶ M.group)
        (hg : (0 : 𝟙_ _ ⟶ M.group ⊗ (M.group ⊗ M.group)) ≫ g = 0) :
        LandsIn (integralBase σ p ≫ (0 : 𝟙_ _ ⟶ M.group ⊗ (M.group ⊗ M.group)).left)
          ((M.line.pull g.left).opens i) := by
      rw [New.LineBundle.pull_opens, landsIn_preimage, Category.assoc, ← Over.comp_left, hg]
      exact h0_in
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ ?_, (landsIn_iInf _).2 fun _ ↦ ?_⟩
    · refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact hadd0 _ (by rw [comp_add, hproj0, hproj0, add_zero])
      · exact hadd0 _ (by rw [comp_add, hproj0, hproj0, add_zero])
      · exact hadd0 _ (by rw [comp_add, hproj0, hproj0, add_zero])
      · exact hadd0 _ (AddMonObj.comp_zero _)
    · refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact hadd0 _ (by rw [comp_add, comp_add, hproj0, hproj0, hproj0, add_zero, add_zero])
      · exact hadd0 _ (hproj0 0)
      · exact hadd0 _ (hproj0 1)
      · exact hadd0 _ (hproj0 2)
  -- Build `q₃` (Taylor point of `C.cubePoint A`) and prove `specMap (map embValRing.subtype) ≫ t₃_emb = q₃`.
  have hhol₃ : HolomorphicAt (C.cubePoint A) 0 := by
    have hlin : AnalyticAt ℂ (fun (v : Fin 3 × P.Φ s → ℂ) (j : Fin 3) ↦ A (fun τ ↦ v (j, τ))) 0 :=
      AnalyticAt.pi fun j ↦ AnalyticAt.pi fun q ↦
        analyticAt_const.mul
          ((ContinuousLinearMap.proj (j, q.1) : (Fin 3 × P.Φ s → ℂ) →L[ℂ] ℂ).analyticAt (0 : Fin 3 × P.Φ s → ℂ))
    have h0_eq : (fun j : Fin 3 ↦ A (fun τ ↦ (0 : Fin 3 × P.Φ s → ℂ) (j, τ))) = 0 := by
      ext j q; simp [A]
    have h30 : HolomorphicAt (fun w ↦ (C.lift₃ w).left)
        (fun j : Fin 3 ↦ A (fun τ ↦ (0 : Fin 3 × P.Φ s → ℂ) (j, τ))) := by
      rw [h0_eq]; exact C.holomorphic_lift₃ 0
    exact HolomorphicAt.comp (φ := fun w ↦ (C.lift₃ w).left)
      (g := fun (v : Fin 3 × P.Φ s → ℂ) (j : Fin 3) ↦ A (fun τ ↦ v (j, τ))) h30 hlin
  obtain ⟨q₃, hq₃⟩ := exists_isTaylorPoint (C.cubePoint A) hhol₃
  have hq₃_eq : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₃_emb = q₃ := by
    let baseC : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
      specMap (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 3 × P.Φ s) ℂ) ≫ complexBase σ
    have hbase_lhs : (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₃_emb) ≫
        (M.group ⊗ (M.group ⊗ M.group)).hom = baseC := by
      rw [Category.assoc, t₃_over.w]
      change specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫
        (specMap (MvPowerSeries.C : embValRing (p := p) →+* R₃) ≫ integralBase σ p) = baseC
      rw [← Category.assoc, ← Spec.map_comp]
      have h1 : (MvPowerSeries.map (σ := Fin 3 × P.Φ s) (embValRing (p := p)).subtype).comp
          (MvPowerSeries.C : embValRing (p := p) →+* R₃) =
          (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 3 × P.Φ s) ℂ).comp (embValRing (p := p)).subtype := by
        apply RingHom.ext; intro c; simp
      change specMap ((MvPowerSeries.map (σ := Fin 3 × P.Φ s) (embValRing (p := p)).subtype).comp
          (MvPowerSeries.C : embValRing (p := p) →+* R₃)) ≫ integralBase σ p = _
      rw [h1]
      change Spec.map (CommRingCat.ofHom (embValRing (p := p)).subtype ≫
          CommRingCat.ofHom (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 3 × P.Φ s) ℂ)) ≫ integralBase σ p = baseC
      rw [Spec.map_comp, Category.assoc]
      congr 1
      change specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ
      dsimp only [complexBase, integralBase, specMap]
      rw [← Spec.map_comp]
      rfl
    have hbase_rhs : q₃ ≫ (M.group ⊗ (M.group ⊗ M.group)).hom = baseC := by
      have hq_b := hq₃.comp_hom (M.group ⊗ (M.group ⊗ M.group)).hom
      have hfun : (fun v : Fin 3 × P.Φ s → ℂ ↦ C.cubePoint A v ≫ (M.group ⊗ (M.group ⊗ M.group)).hom) =
          fun _ ↦ complexBase σ := by
        funext v; exact (C.lift₃ _).w
      rw [hfun] at hq_b
      refine hq_b.unique ?_
      intro U hU
      refine ⟨hU.comp _, fun g hg v ↦ ?_⟩
      rw [hg (CommRingCat.ofHom MvPowerSeries.C) (complexBase σ) hU]
      change alongLine v (MvPowerSeries.C (g _ (complexBase σ))) = taylorAtZero (fun _ ↦ g _ (complexBase σ))
      rw [alongLine_C, taylorAtZero_const]
    let lhs_ov : Over.mk baseC ⟶ M.group ⊗ (M.group ⊗ M.group) :=
      Over.homMk (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₃_emb) hbase_lhs
    let rhs_ov : Over.mk baseC ⟶ M.group ⊗ (M.group ⊗ M.group) := Over.homMk q₃ hbase_rhs
    suffices h : lhs_ov = rhs_ov from congrArg Over.Hom.left h
    have hproj (j : Fin 3) : lhs_ov ≫ proj₃ M j = rhs_ov ≫ proj₃ M j := by
      apply Over.OverMorphism.ext
      change (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₃_over.left) ≫ (proj₃ M j).left =
        q₃ ≫ (proj₃ M j).left
      rw [Category.assoc, ← Over.comp_left]
      have htj : t₃_over ≫ proj₃ M j = f₃ j := by fin_cases j <;> simp [t₃_over, proj₃]
      rw [htj]
      change specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ specMap (incl j) ≫ D₀.point =
        q₃ ≫ (proj₃ M j).left
      have hq_j : IsTaylorPoint (fun v : Fin 3 × P.Φ s → ℂ ↦ C.point (A (fun τ ↦ v (j, τ))))
          (q₃ ≫ (proj₃ M j).left) := by
        have hcomp := hq₃.comp_hom (proj₃ M j).left
        have hfun : (fun v : Fin 3 × P.Φ s → ℂ ↦ C.cubePoint A v ≫ (proj₃ M j).left) =
            fun v ↦ C.point (A (fun τ ↦ v (j, τ))) := by
          funext v
          change (C.lift₃ _ ≫ proj₃ M j).left = _
          rw [show C.lift₃ (fun k ↦ A fun τ ↦ v (k, τ)) ≫ proj₃ M j = C.expMap (A fun τ ↦ v (j, τ)) by
            fin_cases j <;> simp [SignedCharts.lift₃, proj₃]]
        rwa [hfun] at hcomp
      obtain ⟨q₁, hq₁⟩ := exists_isTaylorPoint (fun z ↦ C.point (x z)) ((C.holomorphic (x 0)).comp hx_ana)
      have hq₁_eq := integralMarkedDisk_comp_map_subtype_eq_taylorPoint D₀ hq₁
      have hcomm : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ specMap (incl j) =
          specMap ((MvPowerSeries.rename (fun q : P.Φ s × Unit ↦ (j, q.1))).toRingHom :
            MvPowerSeries (P.Φ s × Unit) ℂ →+* MvPowerSeries (Fin 3 × P.Φ s) ℂ) ≫
            specMap (MvPowerSeries.map (embValRing (p := p)).subtype) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
        exact (MvPowerSeries.rename_map (fun q : P.Φ s × Unit ↦ (j, q.1))
          (embValRing (p := p)).subtype f).symm
      rw [← Category.assoc, hcomm, Category.assoc, hq₁_eq]
      refine IsTaylorPoint.unique ?_ hq_j
      intro U hU
      have hU' : LandsIn (C.point (x 0)) U := by simpa [A, x] using hU
      refine ⟨(hq₁ hU').1.comp _, fun g hg v ↦ ?_⟩
      rw [hg (CommRingCat.ofHom _) q₁ (hq₁ hU').1]
      change alongLine v (MvPowerSeries.rename (fun q : P.Φ s × Unit ↦ (j, q.1)) (g _ q₁)) = _
      have hal : alongLine v (MvPowerSeries.rename (fun q : P.Φ s × Unit ↦ (j, q.1)) (g _ q₁)) =
          alongLine (fun q : P.Φ s × Unit ↦ v (j, q.1)) (g _ q₁) := by
        change rename (fun _ : Fin 3 × P.Φ s ↦ ()) (rescale v (rename (fun q : P.Φ s × Unit ↦ (j, q.1)) (g _ q₁))) =
          rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (fun q : P.Φ s × Unit ↦ v (j, q.1)) (g _ q₁))
        rw [rename_eq_subst, rescale_eq_subst, rename_eq_subst, rescale_eq_subst, rename_eq_subst,
          subst_comp_subst_apply (.X_comp _) (.smul_X _)]
        have hhs : HasSubst (fun s_1 : P.Φ s × Unit ↦
            subst (v • MvPowerSeries.X (R := ℂ)) ((MvPowerSeries.X (R := ℂ) ∘ fun q : P.Φ s × Unit ↦ (j, q.1)) s_1)) :=
          hasSubst_of_constantCoeff_zero fun q ↦ by simp [subst_X (.smul_X _)]
        rw [subst_comp_subst_apply hhs (.X_comp _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext q
        simp [subst_X (.smul_X _), subst_smul (.X_comp _), subst_X (.X_comp _)]
      rw [hal, (hq₁ hU').2 g hg (fun q ↦ v (j, q.1))]
      rfl
    exact CartesianMonoidalCategory.hom_ext _ _ (hproj 0)
      (CartesianMonoidalCategory.hom_ext _ _
        ((Category.assoc ..).trans ((hproj 1).trans (Category.assoc ..).symm))
        ((Category.assoc ..).trans ((hproj 2).trans (Category.assoc ..).symm)))
  -- Apply `C.hasIntegralCube_of_markedPoints` with `Z = MvPowerSeries.X`.
  let β : embValRing (p := p) →+* valRingCp p :=
    { toFun := fun z ↦ ⟨ιₚ z.1, z.2⟩
      map_one' := Subtype.ext (map_one ιₚ)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (map_mul ιₚ z₁.1 z₂.1)
      map_zero' := Subtype.ext (map_zero ιₚ)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add ιₚ z₁.1 z₂.1) }
  let t₃ : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × P.Φ s) (valRingCp p))) ⟶
      (M.group ⊗ (M.group ⊗ M.group)).left :=
    specMap (MvPowerSeries.map β) ≫ t₃_emb
  have ht₃ : LandsIn t₃ ((tripleLine M).opens (diagonalCubeIndex i)) := ht₃_emb_lands.comp _
  have hq₃_lands : LandsIn q₃ ((tripleLine M).opens (diagonalCubeIndex i)) := by
    rw [← hq₃_eq]; exact ht₃_emb_lands.comp _
  have hmatch : specMap (cubeLogPullback (p := p) (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (fun τ ↦ constantCoeff_X τ)) ≫ q₃ = specMap seriesToCp ≫ t₃ := by
    have hclp : cubeLogPullback (p := p) (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
        (fun τ ↦ constantCoeff_X τ) = MvPowerSeries.map ιₚ := by
      apply RingHom.ext; intro f
      simp only [cubeLogPullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply]
      have hXeq : (fun a : Fin 3 × P.Φ s ↦ rename (Prod.mk a.1) (MvPowerSeries.X a.2 : MvPowerSeries (P.Φ s) ℂ_[p])) =
          MvPowerSeries.X := by funext ⟨j, τ⟩; simp
      change (f.map ιₚ).subst (fun a : Fin 3 × P.Φ s ↦ rename (Prod.mk a.1) (MvPowerSeries.X a.2)) = f.map ιₚ
      rw [hXeq, subst_self]
      rfl
    rw [hclp, ← hq₃_eq, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  have hq₃_rmg : ReadsMarkedGerms (C.cubePoint A) 1 q₃ := by
    have hq₃' : IsTaylorPoint (fun w ↦ C.cubePoint A (1 * w)) q₃ := by
      simpa only [one_mul] using hq₃
    intro U g hg h0 hqU v
    exact hq₃'.readsMarkedGerms 1 g hg h0 hqU v
  have hcube_cm : CubicalMultiplication.HasIntegralCube
      (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (fun τ ↦ constantCoeff_X τ)
      (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) :=
    C.hasIntegralCube_of_markedPoints MvPowerSeries.X (fun τ ↦ constantCoeff_X τ) hp3 par i hi₀ A u
      hu_line q₃ hq₃_rmg hq₃_lands t₃ ht₃ hmatch
  -- Translate `CubicalMultiplication.HasIntegralCube` to `WildThetaDisc.HasIntegralCube`.
  obtain ⟨U_int, hU_int⟩ := hcube_cm
  have hu_map : (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u).val =
      B_norm.rescale (fun τ ↦ ιₚ (r τ)) := by
    change (u.val).map ιₚ = _
    rw [hu_val]
    dsimp only [u_val, B_norm]
    rw [map_rescale]
    rfl
  have hbf_eq (S : Finset (Fin 3)) :
      (CubicalMultiplication.blockFrame (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
        (fun τ ↦ constantCoeff_X τ) (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) S).val =
      WildThetaDisc.cubeValue (B_norm.rescale (fun τ ↦ ιₚ (r τ))) S := by
    rw [CubicalMultiplication.blockFrame_val, hu_map, WildThetaDisc.cubeValue]
    congr 1; funext τ
    simp [CubicalMultiplication.blockLog]
  refine ⟨seriesToCp U_int.val, fun d ↦ (coeff d U_int.val).property, ?_⟩
  have hdiv :
      (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame
        (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
        (fun τ ↦ constantCoeff_X τ) (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u))).val =
      seriesToCp U_int.val :=
    congrArg Units.val hU_int.symm
  let bf : Finset (Fin 3) → (MvPowerSeries (Fin 3 × P.Φ s) ℂ_[p])ˣ :=
    CubicalMultiplication.blockFrame (MvPowerSeries.X : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p])
      (fun τ ↦ constantCoeff_X τ) (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u)
  have heq_u : bf Finset.univ * bf {0} * bf {1} * bf {2} =
      bf {0, 1} * bf {0, 2} * bf {1, 2} * CubicalMultiplication.ternaryQuotient bf := by
    rw [CubicalMultiplication.ternaryQuotient, mul_comm (bf {0, 1} * bf {0, 2} * bf {1, 2}), div_mul_cancel]
  have heq_val := congrArg Units.val heq_u
  dsimp only [bf] at heq_val
  simp only [Units.val_mul, hbf_eq, hdiv] at heq_val
  show WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) Finset.univ *
      (WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {0} *
        WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {1} *
        WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {2}) =
      (WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {0, 2} *
        WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {0, 1} *
        WildThetaDisc.cubeValue (B_norm.rescale fun τ ↦ ιₚ (r τ)) {1, 2}) *
      seriesToCp U_int.val
  linear_combination heq_val

/-- The rigidified pairing line attached to two maps into the group. -/
def pairingLine {B : Scheme.{0}} (M : CubicalFibreModel B) {T : Over B}
    (x y : T ⟶ M.group) :=
  ((M.line.pull (x + y).left).mul (M.line.pull (0 : T ⟶ M.group).left)).mul
    (((M.line.pull x.left).mul (M.line.pull y.left)).inv)

/-- The quotient of the two pairing lines in the Rosati comparison. -/
def adjointLine {B : Scheme.{0}} (M : CubicalFibreModel B) {O : Type} [Ring O] [Star O]
    [ModuleObj O M.group] (b : O) :=
  let p₀ : M.group ⊗ M.group ⟶ M.group := fst M.group M.group
  let p₁ : M.group ⊗ M.group ⟶ M.group := snd M.group M.group
  (pairingLine M p₀ (star b • p₁)).mul (pairingLine M (b • p₀) p₁).inv

private theorem exists_adjointLine_frame {B : Scheme.{0}} (M : CubicalFibreModel B)
    {O : Type} [Ring O] [Star O] [ModuleObj O M.group] (b : O)
    (hros : M.line.picClass.pairing (b • fst M.group M.group) (snd M.group M.group) =
      M.line.picClass.pairing (fst M.group M.group) (star b • snd M.group M.group)) :
    ∃ f, (adjointLine M b).IsFrame f := by
  change (pairingLine M (fst M.group M.group) (star b • snd M.group M.group)).IsIsomorphic
    (pairingLine M (b • fst M.group M.group) (snd M.group M.group))
  have hinv_pic : ∀ {X : Scheme.{0}} {I : Type} (L : New.LineBundle X I), L.inv.picClass = -L.picClass := by
    intro X I L
    exact eq_neg_of_add_eq_zero_right (by
      rw [← New.LineBundle.picClass_mul]
      exact New.LineBundle.picClass_mul_inv (L := L))
  apply New.LineBundle.picClass_eq_iff.mp
  simp only [pairingLine, New.LineBundle.picClass_mul, hinv_pic,
    Pic.pull_picClass, Pic.pairing, Pic.atPoint] at hros ⊢
  linear_combination (norm := abel) -hros

/-- Index of the pairing-line quotient when all its factors use the same chart. -/
def diagonalAdjIndex {I : Type} (i : I) :=
  (((i, i), (i, i)), ((i, i), (i, i)))

/-- A global integral Rosati comparison frame. Its signed value is constant on the complex cover. -/
theorem SignedCharts.exists_adjointLine_const_frame
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (C : SignedCharts σ M (P.E s))
    (cm : ∀ (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      C.expMap (cmActionFock (P.E s) Unit a z) = a • C.expMap z)
    (b : 𝓞 (P.E s))
    (hros : M.line.picClass.pairing (b • fst M.group M.group) (snd M.group M.group) =
      M.line.picClass.pairing (fst M.group M.group) (star b • snd M.group M.group)) :
    ∃ f, (adjointLine M b).IsFrame f ∧
      (∀ z : Fin 2 → (P.Φ s × Unit → ℂ),
        HolomorphicAt (fun w : Fin 2 → (P.Φ s × Unit → ℂ) ↦
          (lift (C.expMap (w 0)) (C.expMap (w 1))).left) z) ∧
      ∀ (i : M.chart) (u v : P.Φ s × Unit → ℂ),
        LandsIn (lift (C.expMap u) (C.expMap v)).left ((adjointLine M b).opens (diagonalAdjIndex i)) →
        LandsIn (C.point 0) (M.line.opens i) →
        (((C.basis (u + cmActionFock (P.E s) Unit (star b) v) i * C.basis 0 i) *
            (C.basis u i * C.basis (cmActionFock (P.E s) Unit (star b) v) i)⁻¹) *
          ((C.basis (cmActionFock (P.E s) Unit b u + v) i * C.basis 0 i) *
            (C.basis (cmActionFock (P.E s) Unit b u) i * C.basis v i)⁻¹)⁻¹) *
          f (diagonalAdjIndex i) _ (lift (C.expMap u) (C.expMap v)).left =
          f (diagonalAdjIndex i) _ (lift (C.expMap 0) (C.expMap 0)).left := by
  classical
  let V₁ := P.Φ s × Unit → ℂ
  let T₂ := M.group ⊗ M.group
  let p₀ : T₂ ⟶ M.group := fst M.group M.group
  let p₁ : T₂ ⟶ M.group := snd M.group M.group
  let lift₂ (w : Fin 2 → V₁) : Over.mk (complexBase σ) ⟶ T₂ :=
    lift (C.expMap (w 0)) (C.expMap (w 1))
  have hhol₂ (z : Fin 2 → V₁) : HolomorphicAt (fun w ↦ (lift₂ w).left) z := by
    have hol (j : Fin 2) : HolomorphicAt (fun w : Fin 2 → V₁ ↦ (C.expMap (w j)).left) z :=
      (C.holomorphic (z j)).comp (g := fun w : Fin 2 → V₁ ↦ w j)
        ((ContinuousLinearMap.proj j : (Fin 2 → V₁) →L[ℂ] V₁).analyticAt z)
    exact (hol 0).pair_over_spec (hol 1)
  -- Step 1: Global integral frame `f` of `adjointLine M b` and Liouville constancy on `Fin 2 → V₁`.
  obtain ⟨f, hf⟩ := exists_adjointLine_frame M b hros
  let chartAt (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : M.chart := (M.line.exists_landsIn q).choose
  have lands_chartAt (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : LandsIn q (M.line.opens (chartAt q)) :=
    (M.line.exists_landsIn q).choose_spec
  let β_fn (v : V₁) : ℂ := C.basis v (chartAt (C.point v))
  have hβ_ne (v : V₁) : β_fn v ≠ 0 := C.nonzero _ _ (lands_chartAt _)
  have hβ_per (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (v : V₁) :
      β_fn (v + realImage l) = ahMultiplier l v * β_fn v := by
    have he : C.point (v + realImage l) = C.point v := by simp [SignedCharts.point, C.period l hl]
    dsimp only [β_fn]
    rw [he, C.automorphy l hl _ _ (lands_chartAt _)]
  have hlat_cm (a₀ : 𝓞 (P.E s)) (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) :
      (a₀ : P.E s) • l ∈ idealLattice (P.E s) Unit :=
    smul_mem_idealLattice (coe_mem_Ô a₀) hl
  have hcm_real (a₀ : 𝓞 (P.E s)) (l : Unit → P.E s) :
      cmActionFock (P.E s) Unit a₀ (realImage l) = realImage ((a₀ : P.E s) • l) :=
    cmActionFock_realImage (P.E s) Unit a₀ l
  let pairVal (g : V₁ → ℂ) (u v : V₁) : ℂ := g (u + v) * g 0 / (g u * g v)
  let adjRatio (g : V₁ → ℂ) (x y : V₁) : ℂ :=
    pairVal g x (cmActionFock (P.E s) Unit (star b) y) / pairVal g (cmActionFock (P.E s) Unit b x) y
  have hah_ratio (l : Unit → P.E s) (u v : V₁) :
      ahMultiplier l (u + v) / ahMultiplier l u = Complex.exp (fockForm (P.Φ s × Unit) (realImage l) v) := by
    simp only [ahMultiplier, map_add]
    have hsc : (stdLattice.semichar (finiteImage l))⁻¹ ≠ 0 := inv_ne_zero (New.Space.semichar_ne_zero _)
    rw [mul_div_mul_left _ _ hsc, ← Complex.exp_sub]
    congr 1; ring
  have hpair_per_left (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (u v : V₁) :
      pairVal β_fn (u + realImage l) v = Complex.exp (fockForm (P.Φ s × Unit) (realImage l) v) * pairVal β_fn u v := by
    dsimp only [pairVal]
    rw [add_right_comm u (realImage l) v, hβ_per l hl (u + v), hβ_per l hl u]
    have h1 := hah_ratio l u v
    have hne : ahMultiplier l u ≠ 0 := mul_ne_zero (inv_ne_zero (New.Space.semichar_ne_zero _)) (Complex.exp_ne_zero _)
    field_simp [hβ_ne (u + v), hβ_ne u, hβ_ne v, hβ_ne 0, hne]
    rw [← h1]; field_simp [hne]
  have hpair_per_right (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (u v : V₁) :
      pairVal β_fn u (v + realImage l) = Complex.exp (fockForm (P.Φ s × Unit) (realImage l) u) * pairVal β_fn u v := by
    have hsymm : ∀ a₁ a₂, pairVal β_fn a₁ a₂ = pairVal β_fn a₂ a₁ := fun a₁ a₂ ↦ by
      simp only [pairVal, add_comm, mul_comm]
    rw [hsymm u (v + realImage l), hpair_per_left l hl v u, hsymm v u]
  have hadj_per_left (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (u v : V₁) :
      adjRatio β_fn (u + realImage l) v = adjRatio β_fn u v := by
    dsimp only [adjRatio]
    rw [map_add, hcm_real b l, hpair_per_left l hl u _,
      hpair_per_left _ (hlat_cm b l hl) (cmActionFock (P.E s) Unit b u) v,
      ← hcm_real b l, (isHermitianAction_realLattice (P.E s) Unit).adjoint b (realImage l) v,
      mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hadj_per_right (l : Unit → P.E s) (hl : l ∈ idealLattice (P.E s) Unit) (u v : V₁) :
      adjRatio β_fn u (v + realImage l) = adjRatio β_fn u v := by
    dsimp only [adjRatio]
    rw [map_add, hcm_real (star b) l, hpair_per_right _ (hlat_cm (star b) l hl) u _,
      hpair_per_right l hl _ v, ← hcm_real (star b) l]
    have hadj' : fockForm (P.Φ s × Unit) (cmActionFock (P.E s) Unit (star b) (realImage l)) u =
        fockForm (P.Φ s × Unit) (realImage l) (cmActionFock (P.E s) Unit b u) := by
      simpa only [star_star] using (isHermitianAction_realLattice (P.E s) Unit).adjoint (star b) (realImage l) u
    rw [hadj', mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  -- Define the holomorphic value `G : (Fin 2 → V₁) → ℂ` of the frame `f` of `adjointLine M b`.
  let adjBasisVal (w : Fin 2 → V₁)
      (idx : (((M.chart × M.chart) × (M.chart × M.chart)) × ((M.chart × M.chart) × (M.chart × M.chart)))) : ℂ :=
    let L1 := (C.basis (w 0 + cmActionFock (P.E s) Unit (star b) (w 1)) idx.1.1.1 * C.basis 0 idx.1.1.2) *
      (C.basis (w 0) idx.1.2.1 * C.basis (cmActionFock (P.E s) Unit (star b) (w 1)) idx.1.2.2)⁻¹
    let L2 := (C.basis (cmActionFock (P.E s) Unit b (w 0) + w 1) idx.2.1.1 * C.basis 0 idx.2.1.2) *
      (C.basis (cmActionFock (P.E s) Unit b (w 0)) idx.2.2.1 * C.basis (w 1) idx.2.2.2)⁻¹
    L1 * L2⁻¹
  have hadjBasis_eq (w : Fin 2 → V₁) (j₁ j₂)
      (hj₁ : LandsIn (lift₂ w).left ((adjointLine M b).opens j₁))
      (hj₂ : LandsIn (lift₂ w).left ((adjointLine M b).opens j₂)) :
      adjBasisVal w j₁ * f j₁ _ (lift₂ w).left = adjBasisVal w j₂ * f j₂ _ (lift₂ w).left := by
    have htr := hf.1.2 j₁ j₂ _ (lift₂ w).left hj₁ hj₂
    rw [htr, ← mul_assoc]
    congr 1
    -- Extract the 8 chart-landing hypotheses from `hj₁`, `hj₂`.
    have hextract : ∀ j, LandsIn (lift₂ w).left ((adjointLine M b).opens j) →
        LandsIn (C.point (w 0 + cmActionFock (P.E s) Unit (star b) (w 1))) (M.line.opens j.1.1.1) ∧
        LandsIn (C.point 0) (M.line.opens j.1.1.2) ∧
        LandsIn (C.point (w 0)) (M.line.opens j.1.2.1) ∧
        LandsIn (C.point (cmActionFock (P.E s) Unit (star b) (w 1))) (M.line.opens j.1.2.2) ∧
        LandsIn (C.point (cmActionFock (P.E s) Unit b (w 0) + w 1)) (M.line.opens j.2.1.1) ∧
        LandsIn (C.point 0) (M.line.opens j.2.1.2) ∧
        LandsIn (C.point (cmActionFock (P.E s) Unit b (w 0))) (M.line.opens j.2.2.1) ∧
        LandsIn (C.point (w 1)) (M.line.opens j.2.2.2) := by
      intro j hj
      simp only [adjointLine, pairingLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
        New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, ← Over.comp_left,
        comp_add, comp_zero, ModuleObj.comp_smul, lift₂, lift_fst, lift_snd,
        ← cm, ← map_add, ← map_zero C.expMap] at hj
      exact ⟨hj.1.1.1, hj.1.1.2, hj.1.2.1, hj.1.2.2, hj.2.1.1, hj.2.1.2, hj.2.2.1, hj.2.2.2⟩
    obtain ⟨h111, h112, h121, h122, h211, h212, h221, h222⟩ := hextract j₁ hj₁
    obtain ⟨k111, k112, k121, k122, k211, k212, k221, k222⟩ := hextract j₂ hj₂
    have hcomp_pt : ∀ (m : T₂ ⟶ M.group) (v : V₁), lift₂ w ≫ m = C.expMap v →
        ∀ a₁ a₂, LandsIn (C.point v) (M.line.opens a₁) → LandsIn (C.point v) (M.line.opens a₂) →
          C.basis v a₁ * (M.line.pull m.left).transition a₁ a₂ _ (lift₂ w).left = C.basis v a₂ := by
      intro m v hm a₁ a₂ ha₁ ha₂
      change C.basis v a₁ * M.line.transition a₁ a₂ _ ((lift₂ w ≫ m).left) = C.basis v a₂
      rw [hm]; exact C.transition v a₁ a₂ ha₁ ha₂
    have hcomp_pt_inv : ∀ (m : T₂ ⟶ M.group) (v : V₁), lift₂ w ≫ m = C.expMap v →
        ∀ a₁ a₂, LandsIn (C.point v) (M.line.opens a₁) → LandsIn (C.point v) (M.line.opens a₂) →
          (C.basis v a₁)⁻¹ * (M.line.pull m.left).transition a₂ a₁ _ (lift₂ w).left = (C.basis v a₂)⁻¹ := by
      intro m v hm a₁ a₂ ha₁ ha₂
      have ht := hcomp_pt m v hm a₂ a₁ ha₂ ha₁
      field_simp [C.nonzero v a₁ ha₁, C.nonzero v a₂ ha₂]
      exact (mul_comm _ _).trans ht
    have hm111 : lift₂ w ≫ (p₀ + star b • p₁) = C.expMap (w 0 + cmActionFock (P.E s) Unit (star b) (w 1)) := by
      simp [lift₂, p₀, p₁, comp_add, ModuleObj.comp_smul, cm, map_add]
    have hm112 : lift₂ w ≫ (0 : T₂ ⟶ M.group) = C.expMap 0 := by simp
    have hm121 : lift₂ w ≫ p₀ = C.expMap (w 0) := by simp [lift₂, p₀]
    have hm122 : lift₂ w ≫ (star b • p₁) = C.expMap (cmActionFock (P.E s) Unit (star b) (w 1)) := by
      simp [lift₂, p₁, ModuleObj.comp_smul, cm]
    have hm211 : lift₂ w ≫ (b • p₀ + p₁) = C.expMap (cmActionFock (P.E s) Unit b (w 0) + w 1) := by
      simp [lift₂, p₀, p₁, comp_add, ModuleObj.comp_smul, cm, map_add]
    have hm221 : lift₂ w ≫ (b • p₀) = C.expMap (cmActionFock (P.E s) Unit b (w 0)) := by
      simp [lift₂, p₀, ModuleObj.comp_smul, cm]
    have hm222 : lift₂ w ≫ p₁ = C.expMap (w 1) := by simp [lift₂, p₁]
    have t111 := hcomp_pt _ _ hm111 _ _ h111 k111
    have t112 := hcomp_pt _ _ hm112 _ _ h112 k112
    have t121 := hcomp_pt_inv _ _ hm121 _ _ h121 k121
    have t122 := hcomp_pt_inv _ _ hm122 _ _ h122 k122
    have t211 := hcomp_pt_inv _ _ hm211 _ _ h211 k211
    have t212 := hcomp_pt_inv _ _ hm112 _ _ h212 k212
    have t221 := hcomp_pt _ _ hm221 _ _ h221 k221
    have t222 := hcomp_pt _ _ hm222 _ _ h222 k222
    dsimp only [adjBasisVal, adjointLine, pairingLine, New.LineBundle.mul_transition,
      New.LineBundle.inv_transition, Pi.mul_apply]
    have hmul_eq :
        ((C.basis (w 0 + cmActionFock (P.E s) Unit (star b) (w 1)) j₁.1.1.1 * C.basis 0 j₁.1.1.2) *
          (C.basis (w 0) j₁.1.2.1 * C.basis (cmActionFock (P.E s) Unit (star b) (w 1)) j₁.1.2.2)⁻¹ *
          ((C.basis (cmActionFock (P.E s) Unit b (w 0) + w 1) j₁.2.1.1 * C.basis 0 j₁.2.1.2) *
            (C.basis (cmActionFock (P.E s) Unit b (w 0)) j₁.2.2.1 * C.basis (w 1) j₁.2.2.2)⁻¹)⁻¹) *
        ((((M.line.pull (p₀ + star b • p₁).left).transition j₁.1.1.1 j₂.1.1.1 _ (lift₂ w).left *
          (M.line.pull (0 : T₂ ⟶ M.group).left).transition j₁.1.1.2 j₂.1.1.2 _ (lift₂ w).left) *
          ((M.line.pull p₀.left).transition j₂.1.2.1 j₁.1.2.1 _ (lift₂ w).left *
          (M.line.pull (star b • p₁).left).transition j₂.1.2.2 j₁.1.2.2 _ (lift₂ w).left)) *
          (((M.line.pull (b • p₀ + p₁).left).transition j₂.2.1.1 j₁.2.1.1 _ (lift₂ w).left *
          (M.line.pull (0 : T₂ ⟶ M.group).left).transition j₂.2.1.2 j₁.2.1.2 _ (lift₂ w).left) *
          ((M.line.pull (b • p₀).left).transition j₁.2.2.1 j₂.2.2.1 _ (lift₂ w).left *
          (M.line.pull p₁.left).transition j₁.2.2.2 j₂.2.2.2 _ (lift₂ w).left))) =
        ((C.basis (w 0 + cmActionFock (P.E s) Unit (star b) (w 1)) j₂.1.1.1 * C.basis 0 j₂.1.1.2) *
          (C.basis (w 0) j₂.1.2.1 * C.basis (cmActionFock (P.E s) Unit (star b) (w 1)) j₂.1.2.2)⁻¹ *
          ((C.basis (cmActionFock (P.E s) Unit b (w 0) + w 1) j₂.2.1.1 * C.basis 0 j₂.2.1.2) *
            (C.basis (cmActionFock (P.E s) Unit b (w 0)) j₂.2.2.1 * C.basis (w 1) j₂.2.2.2)⁻¹)⁻¹) := by
      simp only [mul_inv, inv_inv]
      rw [← t111, ← t112, ← t121, ← t122, ← t211, ← t212, ← t221, ← t222]
      ring
    exact hmul_eq
  let adjIdx (w : Fin 2 → V₁) :=
    (((chartAt (C.point (w 0 + cmActionFock (P.E s) Unit (star b) (w 1))), chartAt (C.point 0)),
      (chartAt (C.point (w 0)), chartAt (C.point (cmActionFock (P.E s) Unit (star b) (w 1))))),
     ((chartAt (C.point (cmActionFock (P.E s) Unit b (w 0) + w 1)), chartAt (C.point 0)),
      (chartAt (C.point (cmActionFock (P.E s) Unit b (w 0))), chartAt (C.point (w 1)))))
  have hlands_adjIdx (w : Fin 2 → V₁) : LandsIn (lift₂ w).left ((adjointLine M b).opens (adjIdx w)) := by
    simp only [adjointLine, pairingLine, adjIdx, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
      New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, ← Over.comp_left,
      comp_add, comp_zero, ModuleObj.comp_smul, lift₂, lift_fst, lift_snd,
      ← cm, ← map_add, ← map_zero C.expMap, SignedCharts.point, lands_chartAt, and_self]
  let G (w : Fin 2 → V₁) : ℂ := adjBasisVal w (adjIdx w) * f (adjIdx w) _ (lift₂ w).left
  have hG_eq (w : Fin 2 → V₁) (j) (hj : LandsIn (lift₂ w).left ((adjointLine M b).opens j)) :
      G w = adjBasisVal w j * f j _ (lift₂ w).left :=
    hadjBasis_eq w (adjIdx w) j (hlands_adjIdx w) hj
  have hG_ana (w : Fin 2 → V₁) : AnalyticAt ℂ G w := by
    let j := adjIdx w
    have hj := hlands_adjIdx w
    obtain ⟨hnear, hf_ana⟩ := hhol₂ w (hf.1.1 j) hj
    have hcm_ana (a₀ : 𝓞 (P.E s)) (idx : Fin 2) :
        AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ cmActionFock (P.E s) Unit a₀ (v idx)) w :=
      (cmActionFock (P.E s) Unit a₀).analyticAt _ |>.comp
        ((ContinuousLinearMap.proj idx : (Fin 2 → V₁) →L[ℂ] V₁).analyticAt w)
    have hp0 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ v 0) w :=
      (ContinuousLinearMap.proj 0 : (Fin 2 → V₁) →L[ℂ] V₁).analyticAt w
    have hp1 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ v 1) w :=
      (ContinuousLinearMap.proj 1 : (Fin 2 → V₁) →L[ℂ] V₁).analyticAt w
    simp only [adjointLine, pairingLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
      New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, ← Over.comp_left,
      comp_add, comp_zero, ModuleObj.comp_smul, lift₂, lift_fst, lift_snd,
      ← cm, ← map_add, ← map_zero C.expMap] at hj
    have hbas_ana : AnalyticAt ℂ (fun v ↦ adjBasisVal v j) w := by
      dsimp only [adjBasisVal]
      have h1 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (v 0 + cmActionFock (P.E s) Unit (star b) (v 1)) j.1.1.1) w :=
        (C.analytic _ _ hj.1.1.1).comp_of_eq (hp0.add (hcm_ana (star b) 1)) rfl
      have h2 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (v 0) j.1.2.1) w :=
        (C.analytic _ _ hj.1.2.1).comp_of_eq hp0 rfl
      have h3 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (cmActionFock (P.E s) Unit (star b) (v 1)) j.1.2.2) w :=
        (C.analytic _ _ hj.1.2.2).comp_of_eq (hcm_ana (star b) 1) rfl
      have h4 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (cmActionFock (P.E s) Unit b (v 0) + v 1) j.2.1.1) w :=
        (C.analytic _ _ hj.2.1.1).comp_of_eq ((hcm_ana b 0).add hp1) rfl
      have h5 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (cmActionFock (P.E s) Unit b (v 0)) j.2.2.1) w :=
        (C.analytic _ _ hj.2.2.1).comp_of_eq (hcm_ana b 0) rfl
      have h6 : AnalyticAt ℂ (fun v : Fin 2 → V₁ ↦ C.basis (v 1) j.2.2.2) w :=
        (C.analytic _ _ hj.2.2.2).comp_of_eq hp1 rfl
      have hne1 : C.basis (w 0) j.1.2.1 * C.basis (cmActionFock (P.E s) Unit (star b) (w 1)) j.1.2.2 ≠ 0 :=
        mul_ne_zero (C.nonzero _ _ hj.1.2.1) (C.nonzero _ _ hj.1.2.2)
      have hne2 : C.basis (cmActionFock (P.E s) Unit b (w 0)) j.2.2.1 * C.basis (w 1) j.2.2.2 ≠ 0 :=
        mul_ne_zero (C.nonzero _ _ hj.2.2.1) (C.nonzero _ _ hj.2.2.2)
      have hne3 : (C.basis (cmActionFock (P.E s) Unit b (w 0) + w 1) j.2.1.1 * C.basis 0 j.2.1.2) *
          (C.basis (cmActionFock (P.E s) Unit b (w 0)) j.2.2.1 * C.basis (w 1) j.2.2.2)⁻¹ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C.nonzero _ _ hj.2.1.1) (C.nonzero _ _ hj.2.1.2)) (inv_ne_zero hne2)
      exact ((h1.mul analyticAt_const).mul ((h2.mul h3).inv hne1)).mul
        (((h4.mul analyticAt_const).mul ((h5.mul h6).inv hne2)).inv hne3)
    exact (hbas_ana.mul hf_ana).congr (hnear.mono fun v hv ↦ (hG_eq v j hv).symm)
  have hconst_cover {g : V₁ → ℂ} (hd : Differentiable ℂ g)
      (hper : ∀ l ∈ idealLattice (P.E s) Unit, ∀ v, g (v + realImage l) = g v) (v : V₁) : g v = g 0 := by
    have hmem : g ∈ RealComplexForm.thetaSpace (L := realLattice (P.E s) Unit) 1 0 := by
      refine ⟨hd, fun l hl z ↦ ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
      simpa using hper γ hγ z
    have hdata : IsAppellHumbert (L := realLattice (P.E s) Unit) 0 1 := by simp [isAppellHumbert_iff]
    simpa using hdata.apply_smul_of_nonpos hmem v (by simp) 1
  have hG_val (u v : V₁) : G ![u, v] = adjRatio β_fn u v * f (adjIdx ![u, v]) _ (lift₂ ![u, v]).left := by
    change adjBasisVal ![u, v] (adjIdx ![u, v]) * _ = _
    simp only [adjBasisVal, adjIdx, adjRatio, pairVal, β_fn, div_eq_mul_inv, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hG_const (w : Fin 2 → V₁) : G w = G 0 := by
    have hw : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
    rw [hw]
    have h1 : G ![w 0, w 1] = G ![0, w 1] := by
      apply hconst_cover (g := fun u ↦ G ![u, w 1])
        (fun u ↦ by
          have h_sl : AnalyticAt ℂ (fun u' : V₁ ↦ ![u', w 1]) u :=
            AnalyticAt.pi fun j ↦ by
              fin_cases j
              · exact analyticAt_id
              · exact analyticAt_const
          exact ((hG_ana ![u, w 1]).comp_of_eq h_sl rfl).differentiableAt)
        (fun l hl u ↦ ?_) (w 0)
      rw [hG_val, hG_val, hadj_per_left l hl u (w 1)]
      have hl2 : lift₂ ![u + realImage l, w 1] = lift₂ ![u, w 1] := by
        simp [lift₂, map_add, C.period l hl]
      have hidx : adjIdx ![u + realImage l, w 1] = adjIdx ![u, w 1] := by
        simp only [adjIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_right_comm u (realImage l), map_add, hcm_real b l]
        simp only [SignedCharts.point, map_add, C.period l hl, C.period _ (hlat_cm b l hl), add_zero]
      rw [hl2, hidx]
    have h2 : G ![0, w 1] = G ![0, 0] := by
      apply hconst_cover (g := fun v ↦ G ![0, v])
        (fun v ↦ by
          have h_sl : AnalyticAt ℂ (fun v' : V₁ ↦ ![0, v']) v :=
            AnalyticAt.pi fun j ↦ by
              fin_cases j
              · exact analyticAt_const
              · exact analyticAt_id
          exact ((hG_ana ![0, v]).comp_of_eq h_sl rfl).differentiableAt)
        (fun l hl v ↦ ?_) (w 1)
      rw [hG_val, hG_val, hadj_per_right l hl 0 v]
      have hl2 : lift₂ ![0, v + realImage l] = lift₂ ![0, v] := by
        simp [lift₂, map_add, C.period l hl]
      have hidx : adjIdx ![0, v + realImage l] = adjIdx ![0, v] := by
        simp only [adjIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, hcm_real (star b) l, zero_add]
        simp only [SignedCharts.point, map_add, C.period l hl, C.period _ (hlat_cm (star b) l hl), add_zero]
      rw [hl2, hidx]
    rw [h1, h2]
    congr 1; funext j; fin_cases j <;> rfl
  refine ⟨f, hf, hhol₂, fun i u v huv hi₀ ↦ ?_⟩
  have h0_lands : LandsIn (lift₂ 0).left ((adjointLine M b).opens (diagonalAdjIndex i)) := by
    simp only [adjointLine, pairingLine, diagonalAdjIndex, New.LineBundle.mul_opens,
      New.LineBundle.inv_opens, New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage,
      ← Over.comp_left, comp_add, comp_zero, ModuleObj.comp_smul, lift₂, lift_fst, lift_snd,
      Pi.zero_apply, map_zero, smul_zero, add_zero, and_self]
    simpa only [SignedCharts.point, map_zero] using hi₀
  have h1 := hG_const ![u, v]
  rw [hG_eq ![u, v] (diagonalAdjIndex i) huv, hG_eq 0 (diagonalAdjIndex i) h0_lands] at h1
  have hbas0 : adjBasisVal 0 (diagonalAdjIndex i) = 1 := by
    have hnz0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi₀
    simp only [adjBasisVal, diagonalAdjIndex, Pi.zero_apply, map_zero, add_zero]
    field_simp [hnz0]
  rw [hbas0, one_mul] at h1
  simpa only [adjBasisVal, diagonalAdjIndex, lift₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply] using h1

/-- **Automatic CM Rosati block-adjoint integrality on ONE origin `IntegralMarkedDisk p` (ALL primes `p`,
including `p = 2`, ZERO `[HasProjEmbedding]`!):**
given `[ModuleObj (𝓞 (P.E s)) M.group]`, complex CM equivariance
`cm`, and Rosati adjunction `hros` for `b : 𝓞 (P.E s)` acting by scalar `α` on `A_set` and
`star b` acting by scalar `β` on disjoint `B_set`, proves `WildThetaDisc.IntegralCoeffs` of
`WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e) (ιₚ α) (ιₚ β)` directly
from ONE origin `IntegralMarkedDisk p` `D` (discharging `hDeltaAdj` unconditionally!). -/
theorem SignedCharts.integral_blockAdjoint_on_auxOriginDisk
    {K k : Type} [Field K] [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (C : SignedCharts σ M (P.E s))
    (cm : ∀ (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      C.expMap (cmActionFock (P.E s) Unit a z) = a • C.expMap z)
    (b : 𝓞 (P.E s))
    (hros : M.line.picClass.pairing (b • fst M.group M.group) (snd M.group M.group) =
      M.line.picClass.pairing (fst M.group M.group) (star b • snd M.group M.group))
    {A_set B_set : Finset (P.Φ s)} (hdisj : Disjoint A_set B_set)
    (e : ↥A_set ⊕ ↥B_set ↪ P.Φ s)
    (heL : ∀ x : ↥A_set, e (.inl x) = x.1) (heR : ∀ y : ↥B_set, e (.inr y) = y.1)
    (α β : ℂ) (hα : ∀ τ ∈ A_set, Φ τ (b : P.E s) = α)
    (hβ : ∀ τ ∈ B_set, Φ τ (star b : P.E s) = β)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ)
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : IntegralMarkedDisk p (fun z : (P.Φ s × Unit) → ℂ ↦
      (C.integralChartPoint (p := p) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := p)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ C.basis (fun q ↦ (r q.1 * a q.1) * z q) i)) :
    let B_norm : MvPowerSeries (P.Φ s) ℂ_[p] :=
      (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
    let B_init := B_norm.rescale (fun τ ↦ ιₚ (r τ))
    WildThetaDisc.IntegralCoeffs
      (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e) (ιₚ α) (ιₚ β)) := by
  classical
  intro B_norm B_init
  let V₁ := P.Φ s × Unit → ℂ
  let T₂ := M.group ⊗ M.group
  let p₀ : T₂ ⟶ M.group := fst M.group M.group
  let p₁ : T₂ ⟶ M.group := snd M.group M.group
  let lift₂ (w : Fin 2 → V₁) : Over.mk (complexBase σ) ⟶ T₂ :=
    lift (C.expMap (w 0)) (C.expMap (w 1))
  let pairVal (φ : V₁ → ℂ) (u v : V₁) : ℂ := (φ (u + v) * φ 0) / (φ u * φ v)
  obtain ⟨f, hf, hhol₂, hframe_const⟩ := C.exists_adjointLine_const_frame cm b hros
  -- Step 2: Evaluate `f (diagonalAdjIndex i)` on the 2-factor integral formal disk `t₂_emb`!
  let x : (P.Φ s × Unit → ℂ) → V₁ := fun z q ↦ (r q.1 * a q.1) * z q
  have hx0 : x 0 = 0 := by ext q; simp [x]; rfl
  have hx_ana : AnalyticAt ℂ x 0 :=
    AnalyticAt.pi fun q ↦ analyticAt_const.mul
      ((ContinuousLinearMap.proj q : (P.Φ s × Unit → ℂ) →L[ℂ] ℂ).analyticAt (0 : P.Φ s × Unit → ℂ))
  let D₀ := C.originDisk x D
  have hi₀ : LandsIn (C.point 0) (M.line.opens i) := by simpa [hx0] using D₀.lands_center hi
  have hB0_eq : constantCoeff B = C.basis 0 i := by
    have h0 := congrArg PowerSeries.constantCoeff (hB 0).2
    have hlhs : PowerSeries.constantCoeff (rename (fun _ : P.Φ s × Unit ↦ ())
        (rescale (0 : P.Φ s × Unit → ℂ) (B.rescale (fun q ↦ r q.1)))) = constantCoeff B := by
      change PowerSeries.constantCoeff (alongLine (0 : P.Φ s × Unit → ℂ) (B.rescale (fun q ↦ r q.1))) = _
      rw [constantCoeff_alongLine, constantCoeff_rescale_any]
    have hrhs : PowerSeries.constantCoeff (taylorAtZero fun c : ℂ ↦ C.basis (x (c • 0)) i) = C.basis 0 i := by
      simp [hx0, taylorAtZero_const]
    exact hlhs.symm.trans (h0.trans hrhs)
  have hB0_ne : constantCoeff B ≠ 0 := hB0_eq ▸ C.nonzero 0 i hi₀
  let S₂ := ↥A_set ⊕ ↥B_set
  let R₂ := MvPowerSeries S₂ (embValRing (p := p))
  let subA : (P.Φ s × Unit) → R₂ := fun q ↦ if h : q.1 ∈ A_set then MvPowerSeries.X (.inl ⟨q.1, h⟩) else 0
  let subB : (P.Φ s × Unit) → R₂ := fun q ↦ if h : q.1 ∈ B_set then MvPowerSeries.X (.inr ⟨q.1, h⟩) else 0
  have hsubA : HasSubst subA := hasSubst_of_constantCoeff_zero fun q ↦ by dsimp only [subA]; split_ifs <;> simp
  have hsubB : HasSubst subB := hasSubst_of_constantCoeff_zero fun q ↦ by dsimp only [subB]; split_ifs <;> simp
  let homA : MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)) →+* R₂ := (substAlgHom hsubA).toRingHom
  let homB : MvPowerSeries (P.Φ s × Unit) (embValRing (p := p)) →+* R₂ := (substAlgHom hsubB).toRingHom
  let base₂ : Spec (CommRingCat.of R₂) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    specMap (MvPowerSeries.C : embValRing (p := p) →+* R₂) ≫ integralBase σ p
  have hD₀_hom := originDisk_comp_hom C x hx_ana D
  have hhomA_C : homA.comp MvPowerSeries.C = MvPowerSeries.C := by ext c; simp [homA, subst_C]
  have hhomB_C : homB.comp MvPowerSeries.C = MvPowerSeries.C := by ext c; simp [homB, subst_C]
  let gA : Over.mk base₂ ⟶ M.group := Over.homMk (specMap homA ≫ D₀.point) (by
    rw [Category.assoc, hD₀_hom, ← Category.assoc, ← Spec.map_comp]
    change specMap (homA.comp MvPowerSeries.C) ≫ integralBase σ p = base₂
    rw [hhomA_C])
  let gB : Over.mk base₂ ⟶ M.group := Over.homMk (specMap homB ≫ D₀.point) (by
    rw [Category.assoc, hD₀_hom, ← Category.assoc, ← Spec.map_comp]
    change specMap (homB.comp MvPowerSeries.C) ≫ integralBase σ p = base₂
    rw [hhomB_C])
  let t₂_over : Over.mk base₂ ⟶ T₂ := lift gA gB
  let t₂_emb : Spec (CommRingCat.of R₂) ⟶ T₂.left := t₂_over.left
  -- `constantCoeff` specialization of `t₂_emb` is `(0, 0)`, so `t₂_emb` lands in `diagonalAdjIndex i`.
  have ht₂_const : specMap (MvPowerSeries.constantCoeff (σ := S₂) (R := embValRing (p := p))) ≫ t₂_emb =
      integralBase σ p ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ T₂).left := by
    let base₀ := integralBase σ p
    have hcc_base : specMap (MvPowerSeries.constantCoeff (σ := S₂) (R := embValRing (p := p))) ≫ base₂ = base₀ := by
      dsimp only [base₂, base₀]
      rw [← Category.assoc, ← Spec.map_comp]
      have h1 : (MvPowerSeries.constantCoeff (σ := S₂) (R := embValRing (p := p))).comp MvPowerSeries.C =
          RingHom.id _ := by ext c; simp
      change specMap (MvPowerSeries.constantCoeff.comp MvPowerSeries.C) ≫ integralBase σ p = integralBase σ p
      rw [h1]
      change Spec.map (𝟙 _) ≫ integralBase σ p = integralBase σ p
      rw [Spec.map_id, Category.id_comp]
    let lhs_ov : Over.mk base₀ ⟶ T₂ :=
      Over.homMk (specMap MvPowerSeries.constantCoeff ≫ t₂_emb) (by rw [Category.assoc, t₂_over.w]; exact hcc_base)
    let rhs_ov : Over.mk base₀ ⟶ T₂ :=
      (Over.homMk base₀ (Category.comp_id _) : Over.mk base₀ ⟶ 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K))))) ≫
        (0 : 𝟙_ _ ⟶ T₂)
    suffices h : lhs_ov = rhs_ov from congrArg Over.Hom.left h
    have hcc_sub (sub : P.Φ s × Unit → R₂) (hs : HasSubst sub) (h0 : ∀ q, constantCoeff (sub q) = 0) :
        (MvPowerSeries.constantCoeff (σ := S₂) (R := embValRing (p := p))).comp (substAlgHom hs).toRingHom =
          MvPowerSeries.constantCoeff := by
      apply RingHom.ext; intro f
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
      have hsub0 : constantCoeff ((f - MvPowerSeries.C (constantCoeff f)).subst sub) = 0 :=
        constantCoeff_subst_eq_zero hs h0 (by simp)
      rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at hsub0
      exact hsub0
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · apply Over.OverMorphism.ext
      change (specMap MvPowerSeries.constantCoeff ≫ t₂_over.left) ≫ p₀.left =
        (base₀ ≫ (0 : 𝟙_ _ ⟶ T₂).left) ≫ p₀.left
      rw [Category.assoc, ← Over.comp_left, Category.assoc, ← Over.comp_left, lift_fst, AddMonObj.zero_comp]
      change specMap MvPowerSeries.constantCoeff ≫ specMap homA ≫ D₀.point = integralBase σ p ≫ M.origin
      rw [← Category.assoc, ← Spec.map_comp]
      change specMap (MvPowerSeries.constantCoeff.comp (substAlgHom hsubA).toRingHom) ≫ D₀.point = _
      rw [hcc_sub subA hsubA (fun q ↦ by dsimp only [subA]; split_ifs <;> simp)]
      exact C.originDisk_constantCoeff_eq_origin x hx0 D
    · apply Over.OverMorphism.ext
      change (specMap MvPowerSeries.constantCoeff ≫ t₂_over.left) ≫ p₁.left =
        (base₀ ≫ (0 : 𝟙_ _ ⟶ T₂).left) ≫ p₁.left
      rw [Category.assoc, ← Over.comp_left, Category.assoc, ← Over.comp_left, lift_snd, AddMonObj.zero_comp]
      change specMap MvPowerSeries.constantCoeff ≫ specMap homB ≫ D₀.point = integralBase σ p ≫ M.origin
      rw [← Category.assoc, ← Spec.map_comp]
      change specMap (MvPowerSeries.constantCoeff.comp (substAlgHom hsubB).toRingHom) ≫ D₀.point = _
      rw [hcc_sub subB hsubB (fun q ↦ by dsimp only [subB]; split_ifs <;> simp)]
      exact C.originDisk_constantCoeff_eq_origin x hx0 D
  have ht₂_lands : LandsIn t₂_emb ((adjointLine M b).opens (diagonalAdjIndex i)) := by
    apply landsIn_of_constantCoeff
    rw [ht₂_const]
    have h0_in : LandsIn (integralBase σ p ≫ M.origin) (M.line.opens i) := by
      rw [← C.originDisk_constantCoeff_eq_origin x hx0 D]
      exact hi.comp _
    simp only [adjointLine, pairingLine, diagonalAdjIndex, New.LineBundle.mul_opens,
      New.LineBundle.inv_opens, New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage,
      Category.assoc, ← Over.comp_left, comp_add, comp_zero,
      AddMonObj.zero_comp, add_zero, and_self]
    exact h0_in
  -- Step 3: Compare `f (diagonalAdjIndex i) _ t₂_emb` with `blockAdjointQuotient` via `IsTaylorPoint`!
  let vA (v : S₂ → ℂ) : V₁ := fun q ↦ if h : q.1 ∈ A_set then (r q.1 * a q.1) * v (.inl ⟨q.1, h⟩) else 0
  let vB (v : S₂ → ℂ) : V₁ := fun q ↦ if h : q.1 ∈ B_set then (r q.1 * a q.1) * v (.inr ⟨q.1, h⟩) else 0
  let e₂ (v : S₂ → ℂ) : Spec (CommRingCat.of ℂ) ⟶ T₂.left := (lift₂ ![vA v, vB v]).left
  have he₂_hol : HolomorphicAt e₂ 0 := by
    have hlin : AnalyticAt ℂ (fun (v : S₂ → ℂ) (j : Fin 2) ↦ ![vA v, vB v] j) 0 := by
      refine AnalyticAt.pi fun j ↦ ?_
      fin_cases j
      · exact AnalyticAt.pi fun q ↦ by
          change AnalyticAt ℂ (fun v : S₂ → ℂ ↦ vA v q) 0
          by_cases hqA : q.1 ∈ A_set
          · have heq : (fun v : S₂ → ℂ ↦ vA v q) = fun v ↦ (r q.1 * a q.1) * v (.inl ⟨q.1, hqA⟩) := by
              funext v; simp [vA, hqA]
            rw [heq]
            have hproj : AnalyticAt ℂ (fun v : S₂ → ℂ ↦ v (.inl ⟨q.1, hqA⟩)) 0 :=
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S₂ ↦ ℂ) (.inl ⟨q.1, hqA⟩)).analyticAt (0 : S₂ → ℂ)
            exact analyticAt_const.mul hproj
          · have heq : (fun v : S₂ → ℂ ↦ vA v q) = fun _ ↦ 0 := by funext v; simp [vA, hqA]
            rw [heq]; exact analyticAt_const
      · exact AnalyticAt.pi fun q ↦ by
          change AnalyticAt ℂ (fun v : S₂ → ℂ ↦ vB v q) 0
          by_cases hqB : q.1 ∈ B_set
          · have heq : (fun v : S₂ → ℂ ↦ vB v q) = fun v ↦ (r q.1 * a q.1) * v (.inr ⟨q.1, hqB⟩) := by
              funext v; simp [vB, hqB]
            rw [heq]
            have hproj : AnalyticAt ℂ (fun v : S₂ → ℂ ↦ v (.inr ⟨q.1, hqB⟩)) 0 :=
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : S₂ ↦ ℂ) (.inr ⟨q.1, hqB⟩)).analyticAt (0 : S₂ → ℂ)
            exact analyticAt_const.mul hproj
          · have heq : (fun v : S₂ → ℂ ↦ vB v q) = fun _ ↦ 0 := by funext v; simp [vB, hqB]
            rw [heq]; exact analyticAt_const
    have h0_eq : (fun j : Fin 2 ↦ ![vA 0, vB 0] j) = 0 := by
      funext j; fin_cases j <;> (ext q; simp [vA, vB]; rfl)
    have h20 : HolomorphicAt (fun w ↦ (lift₂ w).left) (fun j : Fin 2 ↦ ![vA 0, vB 0] j) := by
      rw [h0_eq]; exact hhol₂ 0
    exact HolomorphicAt.comp (φ := fun w ↦ (lift₂ w).left)
      (g := fun (v : S₂ → ℂ) (j : Fin 2) ↦ ![vA v, vB v] j) h20 hlin
  obtain ⟨q₂, hq₂⟩ := exists_isTaylorPoint e₂ he₂_hol
  have hq₂_eq : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₂_emb = q₂ := by
    let baseC : Spec (CommRingCat.of (MvPowerSeries S₂ ℂ)) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
      specMap (MvPowerSeries.C : ℂ →+* MvPowerSeries S₂ ℂ) ≫ complexBase σ
    have hbase_lhs : (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₂_emb) ≫ T₂.hom = baseC := by
      rw [Category.assoc, t₂_over.w]
      change specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫
        (specMap (MvPowerSeries.C : embValRing (p := p) →+* R₂) ≫ integralBase σ p) = baseC
      rw [← Category.assoc, ← Spec.map_comp]
      have h1 : (MvPowerSeries.map (σ := S₂) (embValRing (p := p)).subtype).comp
          (MvPowerSeries.C : embValRing (p := p) →+* R₂) =
          (MvPowerSeries.C : ℂ →+* MvPowerSeries S₂ ℂ).comp (embValRing (p := p)).subtype := by
        apply RingHom.ext; intro c; simp
      change specMap ((MvPowerSeries.map (σ := S₂) (embValRing (p := p)).subtype).comp
          (MvPowerSeries.C : embValRing (p := p) →+* R₂)) ≫ integralBase σ p = _
      rw [h1]
      change Spec.map (CommRingCat.ofHom (embValRing (p := p)).subtype ≫
          CommRingCat.ofHom (MvPowerSeries.C : ℂ →+* MvPowerSeries S₂ ℂ)) ≫ integralBase σ p = baseC
      rw [Spec.map_comp, Category.assoc]
      congr 1
      change specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ
      dsimp only [complexBase, integralBase, specMap]
      rw [← Spec.map_comp]
      rfl
    have hbase_rhs : q₂ ≫ T₂.hom = baseC := by
      have hq_b := hq₂.comp_hom T₂.hom
      have hfun : (fun v : S₂ → ℂ ↦ e₂ v ≫ T₂.hom) = fun _ ↦ complexBase σ := funext fun v ↦ (lift₂ _).w
      rw [hfun] at hq_b
      refine hq_b.unique ?_
      intro U hU
      refine ⟨hU.comp _, fun g hg v ↦ ?_⟩
      rw [hg (CommRingCat.ofHom MvPowerSeries.C) (complexBase σ) hU]
      change alongLine v (MvPowerSeries.C (g _ (complexBase σ))) = taylorAtZero (fun _ ↦ g _ (complexBase σ))
      rw [alongLine_C, taylorAtZero_const]
    let lhs_ov : Over.mk baseC ⟶ T₂ :=
      Over.homMk (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₂_emb) hbase_lhs
    let rhs_ov : Over.mk baseC ⟶ T₂ := Over.homMk q₂ hbase_rhs
    suffices h : lhs_ov = rhs_ov from congrArg Over.Hom.left h
    obtain ⟨q₁, hq₁⟩ := exists_isTaylorPoint (fun z ↦ C.point (x z)) ((C.holomorphic (x 0)).comp hx_ana)
    have hq₁_eq := integralMarkedDisk_comp_map_subtype_eq_taylorPoint D₀ hq₁
    have hfactor : ∀ (sub : P.Φ s × Unit → R₂) (hs : HasSubst sub)
        (projV : (S₂ → ℂ) → (P.Φ s × Unit → ℂ))
        (hsub_line : ∀ (v : S₂ → ℂ) (F : MvPowerSeries (P.Φ s × Unit) ℂ),
          alongLine v (F.subst (fun q ↦ (sub q).map (embValRing (p := p)).subtype)) =
            alongLine (projV v) F)
        (hproj0 : projV 0 = 0)
        (hproj_smul : ∀ (c : ℂ) (v : S₂ → ℂ), projV (c • v) = c • projV v),
        IsTaylorPoint (fun v ↦ C.point (x (projV v)))
          (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ specMap (substAlgHom hs).toRingHom ≫ D₀.point) := by
      intro sub hs projV hsub_line hproj0 hproj_smul
      have hsC : HasSubst (fun q ↦ (sub q).map (embValRing (p := p)).subtype) := hs.map _
      have hcomm : specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ specMap (substAlgHom hs).toRingHom =
          specMap (substAlgHom hsC).toRingHom ≫ specMap (MvPowerSeries.map (embValRing (p := p)).subtype) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
        change (MvPowerSeries.map (embValRing (p := p)).subtype) ((substAlgHom hs) f) =
          (substAlgHom hsC) ((MvPowerSeries.map (embValRing (p := p)).subtype) f)
        rw [substAlgHom_apply, substAlgHom_apply]
        exact MvPowerSeries.map_subst hs f
      rw [← Category.assoc, hcomm, Category.assoc, hq₁_eq]
      intro U hU
      have hU' : LandsIn (C.point (x 0)) U := by simpa [hproj0] using hU
      refine ⟨(hq₁ hU').1.comp _, fun g hg v ↦ ?_⟩
      rw [hg (CommRingCat.ofHom (substAlgHom hsC).toRingHom) q₁ (hq₁ hU').1]
      change alongLine v ((substAlgHom hsC) (g _ q₁)) = _
      rw [substAlgHom_apply, hsub_line v (g _ q₁), (hq₁ hU').2 g hg (projV v)]
      congr 1; funext c; dsimp only; rw [hproj_smul]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · apply Over.OverMorphism.ext
      change (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₂_over.left) ≫ p₀.left = q₂ ≫ p₀.left
      rw [Category.assoc, ← Over.comp_left, lift_fst]
      have hq₂_0 : IsTaylorPoint (fun v ↦ C.point (vA v)) (q₂ ≫ p₀.left) := by
        have hcomp := hq₂.comp_hom p₀.left
        have hfun : (fun v ↦ e₂ v ≫ p₀.left) = fun v ↦ C.point (vA v) := funext fun v ↦ by
          simp [e₂, lift₂, p₀, SignedCharts.point]
        rwa [hfun] at hcomp
      have hsub_A : ∀ (v : S₂ → ℂ) (F : MvPowerSeries (P.Φ s × Unit) ℂ),
          alongLine v (F.subst (fun q ↦ (subA q).map (embValRing (p := p)).subtype)) =
            alongLine (fun q : P.Φ s × Unit ↦ if h : q.1 ∈ A_set then v (.inl ⟨q.1, h⟩) else 0) F := by
        intro v F
        have hhs : HasSubst (fun q : P.Φ s × Unit ↦ (subA q).map (embValRing (p := p)).subtype) := hsubA.map _
        change rename (fun _ : S₂ ↦ ()) (rescale v (F.subst (fun q ↦ (subA q).map (embValRing (p := p)).subtype))) =
          rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (fun q ↦ if h : q.1 ∈ A_set then v (.inl ⟨q.1, h⟩) else 0) F)
        rw [rename_eq_subst, rescale_eq_subst, rename_eq_subst, rescale_eq_subst,
          subst_comp_subst_apply hhs (.smul_X _)]
        have hhs2 : HasSubst (fun s : P.Φ s × Unit ↦
            subst (v • MvPowerSeries.X (R := ℂ)) ((subA s).map (embValRing (p := p)).subtype)) :=
          hasSubst_of_constantCoeff_zero fun q ↦ by
            dsimp only [subA]; split_ifs
            · simp [map_X, subst_X (.smul_X _)]
            · rw [map_zero, ← coe_substAlgHom (.smul_X _), map_zero, map_zero]
        rw [subst_comp_subst_apply hhs2 (.X_comp _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext q
        dsimp only [subA]
        by_cases hqA : q.1 ∈ A_set
        · simp only [hqA, ↓reduceDIte, map_X, subst_X (.smul_X _), Pi.smul_apply',
            subst_smul (.X_comp _), subst_X (.X_comp _), Function.comp_apply]
        · simp only [hqA, ↓reduceDIte, map_zero, Pi.smul_apply', zero_smul]
          rw [← coe_substAlgHom (.smul_X _), map_zero, ← coe_substAlgHom (.X_comp _), map_zero,
            ← coe_substAlgHom (.X_comp _), map_zero]
      have hxA : (fun v : S₂ → ℂ ↦ C.point (x (fun q ↦ if h : q.1 ∈ A_set then v (.inl ⟨q.1, h⟩) else 0))) =
          fun v ↦ C.point (vA v) := funext fun v ↦ by congr 1; ext q; dsimp only [x, vA]; split_ifs <;> simp
      refine IsTaylorPoint.unique ?_ hq₂_0
      rw [← hxA]
      exact hfactor subA hsubA (fun v q ↦ if h : q.1 ∈ A_set then v (.inl ⟨q.1, h⟩) else 0)
        hsub_A (by ext q; split_ifs <;> rfl) (fun c v ↦ by ext q; by_cases hqA : q.1 ∈ A_set <;> simp [hqA])
    · apply Over.OverMorphism.ext
      change (specMap (MvPowerSeries.map (embValRing (p := p)).subtype) ≫ t₂_over.left) ≫ p₁.left = q₂ ≫ p₁.left
      rw [Category.assoc, ← Over.comp_left, lift_snd]
      have hq₂_1 : IsTaylorPoint (fun v ↦ C.point (vB v)) (q₂ ≫ p₁.left) := by
        have hcomp := hq₂.comp_hom p₁.left
        have hfun : (fun v ↦ e₂ v ≫ p₁.left) = fun v ↦ C.point (vB v) := funext fun v ↦ by
          simp [e₂, lift₂, p₁, SignedCharts.point]
        rwa [hfun] at hcomp
      have hsub_B : ∀ (v : S₂ → ℂ) (F : MvPowerSeries (P.Φ s × Unit) ℂ),
          alongLine v (F.subst (fun q ↦ (subB q).map (embValRing (p := p)).subtype)) =
            alongLine (fun q : P.Φ s × Unit ↦ if h : q.1 ∈ B_set then v (.inr ⟨q.1, h⟩) else 0) F := by
        intro v F
        have hhs : HasSubst (fun q : P.Φ s × Unit ↦ (subB q).map (embValRing (p := p)).subtype) := hsubB.map _
        change rename (fun _ : S₂ ↦ ()) (rescale v (F.subst (fun q ↦ (subB q).map (embValRing (p := p)).subtype))) =
          rename (fun _ : P.Φ s × Unit ↦ ()) (rescale (fun q ↦ if h : q.1 ∈ B_set then v (.inr ⟨q.1, h⟩) else 0) F)
        rw [rename_eq_subst, rescale_eq_subst, rename_eq_subst, rescale_eq_subst,
          subst_comp_subst_apply hhs (.smul_X _)]
        have hhs2 : HasSubst (fun s : P.Φ s × Unit ↦
            subst (v • MvPowerSeries.X (R := ℂ)) ((subB s).map (embValRing (p := p)).subtype)) :=
          hasSubst_of_constantCoeff_zero fun q ↦ by
            dsimp only [subB]; split_ifs
            · simp [map_X, subst_X (.smul_X _)]
            · rw [map_zero, ← coe_substAlgHom (.smul_X _), map_zero, map_zero]
        rw [subst_comp_subst_apply hhs2 (.X_comp _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext q
        dsimp only [subB]
        by_cases hqB : q.1 ∈ B_set
        · simp only [hqB, ↓reduceDIte, map_X, subst_X (.smul_X _), Pi.smul_apply',
            subst_smul (.X_comp _), subst_X (.X_comp _), Function.comp_apply]
        · simp only [hqB, ↓reduceDIte, map_zero, Pi.smul_apply', zero_smul]
          rw [← coe_substAlgHom (.smul_X _), map_zero, ← coe_substAlgHom (.X_comp _), map_zero,
            ← coe_substAlgHom (.X_comp _), map_zero]
      have hxB : (fun v : S₂ → ℂ ↦ C.point (x (fun q ↦ if h : q.1 ∈ B_set then v (.inr ⟨q.1, h⟩) else 0))) =
          fun v ↦ C.point (vB v) := funext fun v ↦ by congr 1; ext q; dsimp only [x, vB]; split_ifs <;> simp
      refine IsTaylorPoint.unique ?_ hq₂_1
      rw [← hxB]
      exact hfactor subB hsubB (fun v q ↦ if h : q.1 ∈ B_set then v (.inr ⟨q.1, h⟩) else 0)
        hsub_B (by ext q; split_ifs <;> rfl) (fun c v ↦ by ext q; by_cases hqB : q.1 ∈ B_set <;> simp [hqB])
  -- Step 4: Normalize the integral unit `W = f (diagonalAdjIndex i) _ t₂_emb` and equate its `ℂ_[p]`-image with `blockAdjointQuotient`!
  let j_diag := diagonalAdjIndex i
  let W : R₂ˣ := (hf.2 j_diag _ t₂_emb ht₂_lands).unit
  have hW_val : (W : R₂) = f j_diag _ t₂_emb := IsUnit.unit_spec _
  let W₀ : (embValRing (p := p))ˣ := Units.map MvPowerSeries.constantCoeff.toMonoidHom W
  let W_norm : R₂ := (W / Units.map MvPowerSeries.C.toMonoidHom W₀).val
  have hW_norm_int : WildThetaDisc.IntegralCoeffs ((W_norm.map (embValRing (p := p)).subtype).map ιₚ) := by
    intro d
    rw [coeff_map, coeff_map]
    exact (coeff d W_norm).property
  -- Show `(W_norm.map embValRing.subtype)` equals the complex `blockAdjointQuotient`!
  let B_normC : MvPowerSeries (P.Φ s) ℂ :=
    (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).rescale r
  have hB_normC1 : constantCoeff B_normC = 1 := by
    dsimp only [B_normC]
    rw [constantCoeff_rescale_any, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hB0_ne]
  let G_C : MvPowerSeries S₂ ℂ := MvPowerSeries.killCompl e B_normC
  have hG_C1 : constantCoeff G_C = 1 := by
    change coeff 0 (MvPowerSeries.killCompl e B_normC) = 1
    rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]
    exact hB_normC1
  have hB_normC_line (v : P.Φ s → ℂ) :
      alongLine v B_normC = taylorAtZero (fun c : ℂ ↦ C.basis (fun q ↦ (r q.1 * a q.1) * (c * v q.1)) i / C.basis 0 i) := by
    have hsmul : (fun c : ℂ ↦ C.basis (fun q ↦ (r q.1 * a q.1) * (c * v q.1)) i / C.basis 0 i) =
        fun c : ℂ ↦ (constantCoeff B)⁻¹ * C.basis (x (c • (fun q : P.Φ s × Unit ↦ v q.1))) i := by
      funext c; rw [hB0_eq, div_eq_inv_mul]; congr 2
    rw [hsmul, taylorAtZero_mul analyticAt_const (hB (fun q ↦ v q.1)).1, taylorAtZero_const,
      ← (hB (fun q ↦ v q.1)).2]
    exact alongLine_rescale_rename_prod_fst (constantCoeff B)⁻¹ r v B
  have hGC_line (v : S₂ → ℂ) (sA sB : ℂ) :
      alongLine v (WildThetaDisc.blockScale sA sB G_C) =
        taylorAtZero (fun c : ℂ ↦ C.basis (c • (sA • vA v + sB • vB v)) i / C.basis 0 i) := by
    let w_Φ : P.Φ s → ℂ := fun τ ↦
      if hA : τ ∈ A_set then sA * v (.inl ⟨τ, hA⟩)
      else if hB' : τ ∈ B_set then sB * v (.inr ⟨τ, hB'⟩) else 0
    have hal : alongLine v (WildThetaDisc.blockScale sA sB G_C) = alongLine w_Φ B_normC := by
      apply PowerSeries.ext; intro n
      change coeff (Finsupp.single () n) (rename (fun _ : S₂ ↦ ()) (rescale v (WildThetaDisc.blockScale sA sB G_C))) =
        coeff (Finsupp.single () n) (rename (fun _ : P.Φ s ↦ ()) (rescale w_Φ B_normC))
      dsimp only [WildThetaDisc.blockScale, G_C]
      rw [rescale_rescale, coeff_rename, coeff_rename]
      have hset :
          (∑ d ∈ (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain fun _ : S₂ ↦ ())
              (Finsupp.single () n)).toFinset,
            coeff d (rescale (Sum.elim (fun _ ↦ sA) (fun _ ↦ sB) * v) (MvPowerSeries.killCompl e B_normC))) =
          (∑ d ∈ (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain fun _ : P.Φ s ↦ ())
              (Finsupp.single () n)).toFinset,
            coeff d (rescale w_Φ B_normC)) := by
        let S_lhs := (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain fun _ : S₂ ↦ ())
          (Finsupp.single () n)).toFinset
        let S_rhs := (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain fun _ : P.Φ s ↦ ())
          (Finsupp.single () n)).toFinset
        have hzero_off : ∀ d ∈ S_rhs, (¬∀ τ ∈ d.support, τ ∈ Set.range e) →
            coeff d (rescale w_Φ B_normC) = 0 := by
          intro d _ hnot
          push Not at hnot
          obtain ⟨τ, hτ_supp, hτ_not⟩ := hnot
          have hnotA : τ ∉ A_set := fun hA ↦ hτ_not ⟨.inl ⟨τ, hA⟩, heL _⟩
          have hnotB : τ ∉ B_set := fun hB' ↦ hτ_not ⟨.inr ⟨τ, hB'⟩, heR _⟩
          rw [coeff_rescale, Finsupp.prod,
            Finset.prod_eq_zero hτ_supp (by simp [w_Φ, hnotA, hnotB, Finsupp.mem_support_iff.1 hτ_supp]),
            zero_mul]
        rw [← Finset.sum_filter_of_ne (p := fun d : P.Φ s →₀ ℕ ↦ ∀ τ ∈ d.support, τ ∈ Set.range e)
          (fun d hd hne ↦ by by_contra hnot; exact hne (hzero_off d hd hnot))]
        refine Finset.sum_nbij (fun d : S₂ →₀ ℕ ↦ d.embDomain e) ?_ ?_ ?_ ?_
        · intro d hd
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
          · simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd ⊢
            rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
            exact hd
          · intro τ hτ
            have hne0 : (d.embDomain e) τ ≠ 0 := Finsupp.mem_support_iff.1 hτ
            by_contra hnot
            exact hne0 (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
        · intro d₁ _ d₂ _ h; exact Finsupp.embDomain_injective e h
        · intro d hd
          obtain ⟨hd_mem, hsupp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
          have hemb : (d.comapDomain e e.injective.injOn).embDomain e = d := by
            ext τ
            by_cases hr : τ ∈ Set.range e
            · obtain ⟨z, rfl⟩ := hr
              rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
            · rw [Finsupp.embDomain_of_notMem_range _ _ _ hr]
              by_contra hne; exact hr (hsupp τ (Finsupp.mem_support_iff.2 (Ne.symm hne)))
          refine ⟨d.comapDomain e e.injective.injOn, ?_, hemb⟩
          simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_preimage,
            Set.mem_singleton_iff] at hd_mem ⊢
          rw [← hd_mem]
          conv_rhs => rw [← hemb]
          rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
        · intro d _
          rw [coeff_rescale, coeff_rescale, MvPowerSeries.coeff_killCompl, Finsupp.prod_embDomain]
          congr 1
          refine Finsupp.prod_congr fun z _ ↦ ?_
          cases z with
          | inl a' =>
            simp only [heL, Pi.mul_apply, Sum.elim_inl, w_Φ, a'.2, ↓reduceDIte]
          | inr b' =>
            have hnotA : b'.1 ∉ A_set := Finset.disjoint_right.1 hdisj b'.2
            simp only [heR, Pi.mul_apply, Sum.elim_inr, w_Φ, hnotA, ↓reduceDIte, b'.2]
      exact hset
    rw [hal, hB_normC_line w_Φ]
    congr 1; funext c; congr 2; ext q
    by_cases hqA : q.1 ∈ A_set
    · have hnotB : q.1 ∉ B_set := Finset.disjoint_left.1 hdisj hqA
      change (r q.1 * a q.1) * (c * w_Φ q.1) = c * (sA * vA v q + sB * vB v q)
      simp only [w_Φ, hqA, ↓reduceDIte, vA, vB, hnotB, mul_zero, add_zero]
      ring
    · by_cases hqB : q.1 ∈ B_set
      · change (r q.1 * a q.1) * (c * w_Φ q.1) = c * (sA * vA v q + sB * vB v q)
        simp only [w_Φ, hqA, hqB, ↓reduceDIte, vA, vB, mul_zero, zero_add]
        ring
      · change (r q.1 * a q.1) * (c * w_Φ q.1) = c * (sA * vA v q + sB * vB v q)
        simp [w_Φ, hqA, hqB, vA, vB]
  -- Compute `W_norm.map embValRing.subtype` along every line `v : S₂ → ℂ` and match with `blockAdjointQuotient`!
  have hcm_vA (v : S₂ → ℂ) : cmActionFock (P.E s) Unit b (vA v) = α • vA v := by
    ext q
    change Φ q.1 (b : P.E s) * vA v q = α * vA v q
    by_cases hqA : q.1 ∈ A_set
    · rw [hα q.1 hqA]
    · simp [vA, hqA]
  have hcm_vB (v : S₂ → ℂ) : cmActionFock (P.E s) Unit (star b) (vB v) = β • vB v := by
    ext q
    change Φ q.1 (star b : P.E s) * vB v q = β * vB v q
    by_cases hqB : q.1 ∈ B_set
    · rw [hβ q.1 hqB]
    · simp [vB, hqB]
  have hW_norm_eq :
      W_norm.map (embValRing (p := p)).subtype =
        WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_normC e) α β := by
    let Q_C := WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_normC e) α β
    have hPair_1 : constantCoeff (WildThetaDisc.blockPairMixed B_normC e) = 1 := by
      have h10 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 G_C) = 1 := by
        simp only [WildThetaDisc.blockScale, constantCoeff_rescale_any, hG_C1]
      have h01 : constantCoeff (WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = 1 := by
        simp only [WildThetaDisc.blockScale, constantCoeff_rescale_any, hG_C1]
      have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 G_C *
          WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = 1 := by rw [map_mul, h10, h01, mul_one]
      change constantCoeff (G_C * (WildThetaDisc.blockScale (1 : ℂ) 0 G_C *
        WildThetaDisc.blockScale 0 (1 : ℂ) G_C).invOfUnit 1) = 1
      rw [map_mul, hG_C1, one_mul]
      have hm := congrArg constantCoeff (mul_invOfUnit _ 1 h1)
      rw [map_mul, map_one, h1, one_mul] at hm; exact hm
    have hPair_eq : WildThetaDisc.blockPairMixed B_normC e *
        (WildThetaDisc.blockScale (1 : ℂ) 0 G_C * WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = G_C := by
      have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 G_C *
          WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = 1 := by
        simp only [map_mul, WildThetaDisc.blockScale, constantCoeff_rescale_any, hG_C1, mul_one]
      change G_C * (WildThetaDisc.blockScale (1 : ℂ) 0 G_C * WildThetaDisc.blockScale 0 (1 : ℂ) G_C).invOfUnit 1 * _ = _
      rw [mul_assoc, invOfUnit_mul _ 1 h1, mul_one]
    have hQ_rel : Q_C * WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B_normC e) =
        WildThetaDisc.blockScale α 1 (WildThetaDisc.blockPairMixed B_normC e) := by
      have h1 : constantCoeff (WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B_normC e)) = 1 := by
        simp only [WildThetaDisc.blockScale, constantCoeff_rescale_any, hPair_1]
      dsimp only [Q_C, WildThetaDisc.blockAdjointQuotient]
      rw [mul_assoc, invOfUnit_mul _ 1 h1, mul_one]
    -- Check equality of `W_norm.map embValRing.subtype` and `Q_C` on every line `v : S₂ → ℂ`!
    have h0_eq : e₂ 0 = (lift₂ 0).left := by
      dsimp only [e₂]; congr 1
      have h0 : ![vA 0, vB 0] = (0 : Fin 2 → V₁) := by
        funext j; fin_cases j <;> (ext q; simp [vA, vB]; rfl)
      rw [h0]
    have he2_0 : LandsIn (e₂ 0) ((adjointLine M b).opens j_diag) := by
      rw [h0_eq]
      simp only [adjointLine, pairingLine, j_diag, diagonalAdjIndex, New.LineBundle.mul_opens,
        New.LineBundle.inv_opens, New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage,
        ← Over.comp_left, comp_add, comp_zero, ModuleObj.comp_smul, lift₂, lift_fst, lift_snd,
        Pi.zero_apply, map_zero, smul_zero, add_zero, and_self]
      simpa only [SignedCharts.point, map_zero] using hi₀
    refine eq_of_forall_alongLine fun v ↦ ?_
    have hline_W : alongLine v (W_norm.map (embValRing (p := p)).subtype) =
        taylorAtZero (fun c : ℂ ↦ f j_diag _ (e₂ (c • v)) / f j_diag _ (e₂ 0)) := by
      have hW_q2 : (W : R₂).map (embValRing (p := p)).subtype = f j_diag _ q₂ := by
        rw [hW_val, ← hq₂_eq]
        exact (hf.1.1 j_diag (CommRingCat.ofHom (MvPowerSeries.map (embValRing (p := p)).subtype))
          t₂_emb ht₂_lands).symm
      have hW0_val : (embValRing (p := p)).subtype (W₀ : embValRing (p := p)) = f j_diag _ (e₂ 0) := by
        have hcc := congrArg MvPowerSeries.constantCoeff hW_q2
        rw [constantCoeff_map] at hcc
        have h1 : constantCoeff (f j_diag _ q₂) = f j_diag _ (e₂ 0) := by
          rw [← hq₂.constantCoeff_comp]
          exact (hf.1.1 j_diag (CommRingCat.ofHom MvPowerSeries.constantCoeff) q₂ (hq₂ he2_0).1).symm
        exact hcc.trans h1
      have hW0_ne : f j_diag _ (e₂ 0) ≠ 0 := (hf.2 j_diag _ (e₂ 0) he2_0).ne_zero
      have hdiv_eq : W_norm.map (embValRing (p := p)).subtype =
          MvPowerSeries.C (f j_diag _ (e₂ 0))⁻¹ * f j_diag _ q₂ := by
        have h1 : (W_norm : R₂) * MvPowerSeries.C (W₀ : embValRing (p := p)) = (W : R₂) := by
          dsimp only [W_norm]
          exact congrArg Units.val (div_mul_cancel W (Units.map MvPowerSeries.C.toMonoidHom W₀))
        have h2 := congrArg (MvPowerSeries.map (embValRing (p := p)).subtype) h1
        rw [map_mul, map_C, hW_q2, hW0_val] at h2
        have h3 := congrArg (MvPowerSeries.C (f j_diag _ (e₂ 0))⁻¹ * ·) h2
        rw [← mul_assoc, mul_comm (MvPowerSeries.C _), mul_assoc, ← map_mul, inv_mul_cancel₀ hW0_ne,
          map_one, mul_one] at h3
        exact h3
      rw [hdiv_eq, map_mul, alongLine_C, (hq₂ he2_0).2 (f j_diag) (hf.1.1 j_diag) v]
      have hf_ana : AnalyticAt ℂ (fun c : ℂ ↦ f j_diag _ (e₂ (c • v))) 0 := by
        have hsmul : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := analyticAt_id.smul analyticAt_const
        exact ((he₂_hol (hf.1.1 j_diag) he2_0).2).comp_of_eq hsmul (zero_smul ℂ v)
      rw [show (fun c : ℂ ↦ f j_diag _ (e₂ (c • v)) / f j_diag _ (e₂ 0)) =
          fun c : ℂ ↦ (f j_diag _ (e₂ 0))⁻¹ * f j_diag _ (e₂ (c • v)) by
        funext c; rw [div_eq_inv_mul],
        taylorAtZero_mul analyticAt_const hf_ana, taylorAtZero_const]
    -- Show `f j_diag (e₂ (c • v)) / f j_diag (e₂ 0)` agrees near `0` with the basis ratio of `Q_C`!
    have hP_line (sA sB : ℂ) :
        alongLine v (WildThetaDisc.blockScale sA sB (WildThetaDisc.blockPairMixed B_normC e)) *
          (alongLine v (WildThetaDisc.blockScale sA 0 G_C) * alongLine v (WildThetaDisc.blockScale 0 sB G_C)) =
        alongLine v (WildThetaDisc.blockScale sA sB G_C) := by
      have h1 := congrArg (alongLine v ∘ WildThetaDisc.blockScale sA sB) hPair_eq
      simp only [Function.comp_apply, map_mul] at h1
      have hsc1 : WildThetaDisc.blockScale sA sB (WildThetaDisc.blockScale (1 : ℂ) 0 G_C) =
          WildThetaDisc.blockScale sA 0 G_C := by
        simp only [WildThetaDisc.blockScale, rescale_rescale]
        congr 2; funext z; cases z <;> simp
      have hsc2 : WildThetaDisc.blockScale sA sB (WildThetaDisc.blockScale 0 (1 : ℂ) G_C) =
          WildThetaDisc.blockScale 0 sB G_C := by
        simp only [WildThetaDisc.blockScale, rescale_rescale]
        congr 2; funext z; cases z <;> simp
      rwa [hsc1, hsc2] at h1
    have hpair_ana (sA sB : ℂ) :
        AnalyticAt ℂ (fun c : ℂ ↦ pairVal (C.basis · i) (c • (sA • vA v)) (c • (sB • vB v))) 0 := by
      have hnz0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi₀
      have hsmulA : AnalyticAt ℂ (fun c : ℂ ↦ c • (sA • vA v)) 0 := analyticAt_id.smul analyticAt_const
      have hsmulB : AnalyticAt ℂ (fun c : ℂ ↦ c • (sB • vB v)) 0 := analyticAt_id.smul analyticAt_const
      have hnum : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • (sA • vA v) + c • (sB • vB v)) i * C.basis 0 i) 0 :=
        ((C.analytic 0 i hi₀).comp_of_eq (hsmulA.add hsmulB) (by simp)).mul analyticAt_const
      have hden : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • (sA • vA v)) i * C.basis (c • (sB • vB v)) i) 0 :=
        ((C.analytic 0 i hi₀).comp_of_eq hsmulA (by simp)).mul ((C.analytic 0 i hi₀).comp_of_eq hsmulB (by simp))
      exact hnum.div hden (by simp [hnz0])
    have hpair_taylor (sA sB : ℂ) :
        alongLine v (WildThetaDisc.blockScale sA sB (WildThetaDisc.blockPairMixed B_normC e)) =
          taylorAtZero (fun c : ℂ ↦
            pairVal (C.basis · i) (c • (sA • vA v)) (c • (sB • vB v))) := by
      have hana_u (u : V₁) : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • u) i / C.basis 0 i) 0 :=
        ((C.analytic 0 i hi₀).comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ u)).div_const
      have hnz0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi₀
      have h1 := hP_line sA sB
      rw [hGC_line v sA 0, hGC_line v 0 sB, hGC_line v sA sB] at h1
      have h0A : sA • vA v + (0 : ℂ) • vB v = sA • vA v := by simp
      have h0B : (0 : ℂ) • vA v + sB • vB v = sB • vB v := by simp
      rw [h0A, h0B] at h1
      have hprod_ana : AnalyticAt ℂ (fun c : ℂ ↦
          (C.basis (c • (sA • vA v)) i / C.basis 0 i) * (C.basis (c • (sB • vB v)) i / C.basis 0 i)) 0 :=
        (hana_u _).mul (hana_u _)
      have hprod_ne : ((C.basis ((0 : ℂ) • (sA • vA v)) i / C.basis 0 i) *
          (C.basis ((0 : ℂ) • (sB • vB v)) i / C.basis 0 i)) ≠ 0 := by
        simp [div_self hnz0]
      have hunit : IsUnit (taylorAtZero (fun c : ℂ ↦
          (C.basis (c • (sA • vA v)) i / C.basis 0 i) * (C.basis (c • (sB • vB v)) i / C.basis 0 i))) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorAtZero]
        exact hprod_ne.isUnit
      apply hunit.mul_right_cancel
      rw [← taylorAtZero_mul (hana_u _) (hana_u _)] at h1
      rw [h1, ← taylorAtZero_mul (hpair_ana sA sB) hprod_ana]
      apply taylorAtZero_eq_of_germ
      have hnear_A : ∀ᶠ c : ℂ in 𝓝 0, C.basis (c • (sA • vA v)) i ≠ 0 :=
        ((C.analytic 0 i hi₀).comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)).continuousAt.eventually_ne
          (by simpa using hnz0)
      have hnear_B : ∀ᶠ c : ℂ in 𝓝 0, C.basis (c • (sB • vB v)) i ≠ 0 :=
        ((C.analytic 0 i hi₀).comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)).continuousAt.eventually_ne
          (by simpa using hnz0)
      filter_upwards [hnear_A, hnear_B] with c hA_ne hB_ne
      dsimp only [pairVal]
      rw [← smul_add]
      field_simp [hnz0, hA_ne, hB_ne]
    -- Apply `hG_const` near `0` to get `f j_diag (e₂ (c • v)) / f j_diag (e₂ 0) = pairVal(α vA, vB) / pairVal(vA, β vB)`!
    have hQ_line := congrArg (alongLine v) hQ_rel
    rw [map_mul, hpair_taylor 1 β, hpair_taylor α 1] at hQ_line
    have hpair_1β_ana := hpair_ana 1 β
    have hunit_1β : IsUnit (taylorAtZero (fun c : ℂ ↦
        pairVal (C.basis · i) (c • ((1 : ℂ) • vA v)) (c • (β • vB v)))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorAtZero]
      have hnz0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi₀
      simp [pairVal, hnz0]
    apply hunit_1β.mul_right_cancel
    rw [hQ_line, hline_W]
    have hf_div_ana : AnalyticAt ℂ (fun c : ℂ ↦ f j_diag _ (e₂ (c • v)) / f j_diag _ (e₂ 0)) 0 :=
      (((he₂_hol (hf.1.1 j_diag) he2_0).2).comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)).div_const
    rw [← taylorAtZero_mul hf_div_ana hpair_1β_ana]
    apply taylorAtZero_eq_of_germ
    have hnear : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (e₂ (c • v)) ((adjointLine M b).opens j_diag) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)).eventually
        (he₂_hol (hf.1.1 j_diag) he2_0).1
    have hnz0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi₀
    have hnear_p : ∀ᶠ c : ℂ in 𝓝 0,
        pairVal (C.basis · i) (c • (α • vA v)) (c • ((1 : ℂ) • vB v)) ≠ 0 ∧
        pairVal (C.basis · i) (c • ((1 : ℂ) • vA v)) (c • (β • vB v)) ≠ 0 :=
      ((hpair_ana α 1).continuousAt.eventually_ne (by simp [pairVal, hnz0])).and
        (hpair_1β_ana.continuousAt.eventually_ne (by simp [pairVal, hnz0]))
    filter_upwards [hnear, hnear_p] with c hc ⟨hp1_ne, hp2_ne⟩
    have hG_c := hframe_const i (vA (c • v)) (vB (c • v)) (by simpa [e₂, lift₂] using hc) hi₀
    have hvA_smul : vA (c • v) = c • vA v := by
      ext q; change vA (c • v) q = c * vA v q
      by_cases hqA : q.1 ∈ A_set
      · simp only [vA, hqA, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring
      · simp [vA, hqA]
    have hvB_smul : vB (c • v) = c • vB v := by
      ext q; change vB (c • v) q = c * vB v q
      by_cases hqB : q.1 ∈ B_set
      · simp only [vB, hqB, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring
      · simp [vB, hqB]
    have hf0_ne : f j_diag _ (e₂ 0) ≠ 0 := (hf.2 j_diag _ (e₂ 0) he2_0).ne_zero
    have he2_eq : (lift (C.expMap (vA (c • v))) (C.expMap (vB (c • v)))).left = e₂ (c • v) := rfl
    have he2_0_eq : (lift (C.expMap 0) (C.expMap 0)).left = e₂ 0 := by
      have hv0A : vA 0 = 0 := by
        ext q; change (if _ : q.1 ∈ A_set then (r q.1 * a q.1) * (0 : ℂ) else 0) = 0; split_ifs <;> simp
      have hv0B : vB 0 = 0 := by
        ext q; change (if _ : q.1 ∈ B_set then (r q.1 * a q.1) * (0 : ℂ) else 0) = 0; split_ifs <;> simp
      change (lift (C.expMap 0) (C.expMap 0)).left = (lift (C.expMap (vA 0)) (C.expMap (vB 0))).left
      rw [hv0A, hv0B]
    rw [he2_eq, he2_0_eq] at hG_c
    change (f j_diag _ (e₂ (c • v)) / f j_diag _ (e₂ 0)) *
      pairVal (C.basis · i) (c • ((1 : ℂ) • vA v)) (c • (β • vB v)) =
      pairVal (C.basis · i) (c • (α • vA v)) (c • ((1 : ℂ) • vB v))
    have hG_c' : pairVal (C.basis · i) (c • ((1 : ℂ) • vA v)) (c • (β • vB v)) /
        pairVal (C.basis · i) (c • (α • vA v)) (c • ((1 : ℂ) • vB v)) *
        f j_diag _ (e₂ (c • v)) = f j_diag _ (e₂ 0) := by
      simpa only [hvA_smul, hvB_smul, map_smul, hcm_vA, hcm_vB, pairVal, one_smul,
        div_eq_mul_inv] using hG_c
    field_simp [hf0_ne, hp1_ne, hp2_ne] at hG_c' ⊢
    linear_combination hG_c'
  -- Step 5: Map `hW_norm_eq` to `ℂ_[p]` via `ιₚ`!
  have hmap_eq :
      (W_norm.map (embValRing (p := p)).subtype).map ιₚ =
        WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e) (ιₚ α) (ιₚ β) := by
    rw [hW_norm_eq]
    have hB_map : B_normC.map ιₚ = B_init := by
      dsimp only [B_normC, B_init, B_norm]
      rw [map_rescale]
      rfl
    have hmap_kill : (MvPowerSeries.killCompl e B_normC).map ιₚ = MvPowerSeries.killCompl e B_init := by
      rw [← hB_map]; ext d; simp [MvPowerSeries.coeff_killCompl]
    have hmap_bscale (c₁ c₂ : ℂ) (F : MvPowerSeries S₂ ℂ) :
        (WildThetaDisc.blockScale c₁ c₂ F).map ιₚ = WildThetaDisc.blockScale (ιₚ c₁) (ιₚ c₂) (F.map ιₚ) := by
      dsimp only [WildThetaDisc.blockScale]
      rw [map_rescale]
      congr 2; funext z; cases z <;> simp
    have hmap_inv (F : MvPowerSeries S₂ ℂ) (hF1 : constantCoeff F = 1) :
        (F.invOfUnit 1).map ιₚ = (F.map ιₚ).invOfUnit 1 := by
      have h1 : constantCoeff (F.map ιₚ) = 1 := by rw [constantCoeff_map, hF1, map_one]
      have hm := congrArg (MvPowerSeries.map ιₚ) (mul_invOfUnit F 1 hF1)
      rw [map_mul, map_one] at hm
      exact (isUnit_iff_constantCoeff.2 (h1 ▸ isUnit_one)).mul_left_cancel (hm.trans (mul_invOfUnit _ 1 h1).symm)
    have hpair_map : (WildThetaDisc.blockPairMixed B_normC e).map ιₚ = WildThetaDisc.blockPairMixed B_init e := by
      have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 (MvPowerSeries.killCompl e B_normC) *
          WildThetaDisc.blockScale 0 (1 : ℂ) (MvPowerSeries.killCompl e B_normC)) = 1 := by
        change constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 G_C * WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = 1
        simp only [map_mul, WildThetaDisc.blockScale, constantCoeff_rescale_any, hG_C1, mul_one]
      dsimp only [WildThetaDisc.blockPairMixed]
      rw [map_mul, hmap_kill, hmap_inv _ h1, map_mul, hmap_bscale, hmap_bscale, hmap_kill, map_one, map_zero]
    have h1β : constantCoeff (WildThetaDisc.blockScale 1 β (WildThetaDisc.blockPairMixed B_normC e)) = 1 := by
      have hP1 : constantCoeff (WildThetaDisc.blockPairMixed B_normC e) = 1 := by
        have h1 : constantCoeff (WildThetaDisc.blockScale (1 : ℂ) 0 G_C *
            WildThetaDisc.blockScale 0 (1 : ℂ) G_C) = 1 := by
          simp only [map_mul, WildThetaDisc.blockScale, constantCoeff_rescale_any, hG_C1, mul_one]
        change constantCoeff (G_C * (WildThetaDisc.blockScale (1 : ℂ) 0 G_C *
          WildThetaDisc.blockScale 0 (1 : ℂ) G_C).invOfUnit 1) = 1
        rw [map_mul, hG_C1, one_mul]
        have hm := congrArg constantCoeff (mul_invOfUnit _ 1 h1)
        rw [map_mul, map_one, h1, one_mul] at hm; exact hm
      simp only [WildThetaDisc.blockScale, constantCoeff_rescale_any, hP1]
    dsimp only [WildThetaDisc.blockAdjointQuotient]
    rw [map_mul, hmap_bscale, hpair_map, map_one, hmap_inv _ h1β, hmap_bscale, hpair_map, map_one]
  rwa [← hmap_eq]

/-- **General-`k` `HasCanonicalAuxBasis` from formal-group data + CM Rosati adjunction (ZERO `hCube`,
ZERO `hDeltaAdj`, ZERO `hnat_ram`!):**
discharges `hCube` automatically via `SignedCharts.hasIntegralCube_on_originDisk` and `hDeltaAdj`
automatically via `SignedCharts.integral_blockAdjoint_on_originDisk` at `b = algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ`! -/
theorem SignedCharts.hasCanonicalAuxBasis_of_formalGroup_and_rosati
    [ModuleObj (𝓞 (P.E s)) M.group]
    (par : M.line.picClass.ParallelogramLaw)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      Ch.expMap (cmActionFock (P.E s) Unit a z) = a • Ch.expMap z)
    (hros : M.line.picClass.pairing
        (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ • fst M.group M.group) (snd M.group M.group) =
      M.line.picClass.pairing
        (fst M.group M.group) (star (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) • snd M.group M.group))
    {a : P.Φ s → ℂ}
    (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries Z₁ ℂ)
    (D : IntegralMarkedDisk P.d (fun z : Z₁ → ℂ ↦
      (Ch.integralChartPoint (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : M.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := σ) (M := M) (p := P.d)).left) (M.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ Ch.basis (fun q ↦ (r q.1 * a q.1) * z q) i))
    -- Ramified block formal-group & `[ramPi]`-multiplication inputs:
    (N_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hN_low : ∀ q d, d.degree < 2 → coeff d (N_ram q) = 0)
    (hN_mod : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      N_ram q + MvPowerSeries.X ((AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d)
    (hN_eq : ∀ (u : (ZMod P.d)ˣ) q,
      rescale (fun _ ↦ (teichmullerZMod P.d u : ℂ_[P.d])) (seriesToCp (N_ram q)) =
        (teichmullerZMod P.d u : ℂ_[P.d]) • seriesToCp (N_ram q))
    (H_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hH_ram0 : constantCoeff H_ram = 0) (l₀ : valRingCp P.d)
    (hmul_ram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
      ∀ Y : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
        MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d),
        (∀ q, constantCoeff (Y q) = 0) →
        (∀ q d, d.degree ≤ 1 → coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries _ (valRingCp P.d))) →
        (∀ q, rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) (seriesToCp (Y q)) =
          AuxPrimeRamified.ramPi P s • (seriesToCp (Y q) + (seriesToCp (N_ram q)).subst (fun j ↦ seriesToCp (Y j)))) →
        AuxPrimeRamified.ramQ P s • New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) -
          rescale (fun _ ↦ AuxPrimeRamified.ramPi P s)
            (New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val)))) =
          New.mvLogOf (1 + AuxPrimeRamified.ramPi P s •
            (seriesToCp H_ram).subst (fun q ↦ ιₚ (r q.val) • seriesToCp (Y q))))
    (hquad_ram : ∀ d : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →₀ ℕ, d.degree = 2 →
      ‖((coeff d H_ram : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun q e ↦ (ιₚ (r q.val)) ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
            (MvPowerSeries.X q * MvPowerSeries.X (AuxPrimeMarked.ramBlockPermM P s q) :
              MvPowerSeries _ ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖)
    -- Unramified block formal-parameter inputs (or empty unramified block, e.g. `k = ℚ`):
    (h_unram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
      IsEmpty (AuxPrimeMarked.UnramEmb P s) ∨
        ∃ F : NativeFormalParamInputs P.d (AuxPrimeMarked.unramWord P s)
            (rename (Equiv.prodPUnit (AuxPrimeMarked.unramWord P s).Mark).symm
              (rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm θ_unram)),
          ∀ y, (F.t y : ℂ_[P.d]) = ιₚ (r (AuxPrimeMarked.unramWordMarkEquiv P s y).val)) :
    Ch.HasCanonicalAuxBasis a := by
  have hCube := Ch.hasIntegralCube_on_auxOriginDisk (AuxPrimeRamified.three_le_d P) par r B D i hi hB
  refine Ch.hasCanonicalAuxBasis_of_formalGroup_and_cube S hS r hr B D i hi hB hCube ?_
    N_ram hN_low hN_mod hN_eq H_ram hH_ram0 l₀ hmul_ram hquad_ram h_unram
  intro B_norm B_init B_ram ς hne
  let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
  have hdisj : Disjoint B_ram B_ς := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    have hrow1 := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 h1).2
      (AuxPrimeRamified.nonempty_ramRow P s).some.property
    exact hne (((Finset.mem_filter.1 h2).2).symm.trans hrow1)
  have hstar_δ : star (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) = algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ := by
    apply Subtype.ext
    change star (algebraMap k (P.E s) (P.δ : k)) = algebraMap k (P.E s) (P.δ : k)
    let τ₀ : P.Φ s := (AuxPrimeRamified.nonempty_ramRow P s).some.val
    apply (Φ τ₀).injective
    rw [map_star_complex (Φ τ₀)]
    have h1 : Φ τ₀ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ₀).embedding (P.δ : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ₀).symm (P.δ : k)
    rw [h1]
    exact RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.1
      (NumberField.IsTotallyReal.isReal (P.placeRow s τ₀))) (P.δ : k)
  have hα : ∀ τ ∈ B_ram, Φ τ ((algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ : 𝓞 (P.E s)) : P.E s) =
      (P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val).embedding (P.δ : k) := by
    intro τ hτ
    have hrow := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 hτ).2
      (AuxPrimeRamified.nonempty_ramRow P s).some.property
    change Φ τ (algebraMap k (P.E s) (P.δ : k)) = _
    have h1 : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
    rw [h1, hrow]
  have hβ : ∀ τ ∈ B_ς, Φ τ ((star (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) : 𝓞 (P.E s)) : P.E s) =
      ς.embedding (P.δ : k) := by
    intro τ hτ
    rw [hstar_δ]
    change Φ τ (algebraMap k (P.E s) (P.δ : k)) = _
    have h1 : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
    rw [h1, (Finset.mem_filter.1 hτ).2]
  have hramQ_eq : ιₚ ((P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val).embedding (P.δ : k)) =
      AuxPrimeRamified.ramQ P s := by
    rfl
  rw [← hramQ_eq]
  exact Ch.integral_blockAdjoint_on_auxOriginDisk cm (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) hros
    hdisj _ (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ hα hβ r B D i hi hB

/-- **Flagship `PrincipalThetaModel` general-`k` `HasCanonicalAuxBasis` (ZERO `par`, ZERO `hCube`,
ZERO `hDeltaAdj`, ZERO `hnat_ram`!):**
discharges `par` via `MarkedThetaPowersCube.parallelogramLaw_of_markedThetaPowers` and `[P.δ]`-Rosati
adjunction via `MarkedThetaPowersCube.rosati_of_markedThetaPowers`, directly on the shared
`PrincipalThetaModel` `(D₀, u, lat, powers, cm)`! -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.hasCanonicalAuxBasis_of_formalGroup
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    {K_emb : IntermediateField ℚ ℂ} [NumberField K_emb]
    (D₀ : PrincipalThetaModel K_emb) [ModuleObj (𝓞 (P.E s)) D₀.group]
    (u : Uniformisation ((Over.pullback (complexBase K_emb.val.toRingHom)).obj D₀.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : IntegralMarkedDisk P.d (fun z : (P.Φ s × Unit) → ℂ ↦
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) u lat D₀.isSection
        (powers.signedDivisor lat (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers))).integralChartPoint
        (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : D₀.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) (p := P.d)).left)
      (D₀.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) u lat D₀.isSection
        (powers.signedDivisor lat (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers))).basis
        (fun q ↦ (r q.1 * a q.1) * z q) i))
    (N_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hN_low : ∀ q d, d.degree < 2 → coeff d (N_ram q) = 0)
    (hN_mod : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      N_ram q + MvPowerSeries.X ((AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d)
    (hN_eq : ∀ (u₀ : (ZMod P.d)ˣ) q,
      rescale (fun _ ↦ (teichmullerZMod P.d u₀ : ℂ_[P.d])) (seriesToCp (N_ram q)) =
        (teichmullerZMod P.d u₀ : ℂ_[P.d]) • seriesToCp (N_ram q))
    (H_ram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hH_ram0 : constantCoeff H_ram = 0) (l₀ : valRingCp P.d)
    (hmul_ram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
      ∀ Y : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
        MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d),
        (∀ q, constantCoeff (Y q) = 0) →
        (∀ q d, d.degree ≤ 1 → coeff d (Y q) = coeff d (MvPowerSeries.X q : MvPowerSeries _ (valRingCp P.d))) →
        (∀ q, rescale (fun _ ↦ AuxPrimeRamified.ramPi P s) (seriesToCp (Y q)) =
          AuxPrimeRamified.ramPi P s • (seriesToCp (Y q) + (seriesToCp (N_ram q)).subst (fun j ↦ seriesToCp (Y j)))) →
        AuxPrimeRamified.ramQ P s • New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) -
          rescale (fun _ ↦ AuxPrimeRamified.ramPi P s)
            (New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val)))) =
          New.mvLogOf (1 + AuxPrimeRamified.ramPi P s •
            (seriesToCp H_ram).subst (fun q ↦ ιₚ (r q.val) • seriesToCp (Y q))))
    (hquad_ram : ∀ d : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →₀ ℕ, d.degree = 2 →
      ‖((coeff d H_ram : valRingCp P.d) : ℂ_[P.d]) * d.prod (fun q e ↦ (ιₚ (r q.val)) ^ e) -
        (l₀ : ℂ_[P.d]) * ((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) *
          coeff d (∑ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
            (MvPowerSeries.X q * MvPowerSeries.X (AuxPrimeMarked.ramBlockPermM P s q) :
              MvPowerSeries _ ℂ_[P.d]))‖ ≤
        ‖((P.d : ℂ_[P.d]) * auxPrimeCommonKappa P.d) * (auxPrimePiRam P.d : ℂ_[P.d])‖)
    (h_unram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
      IsEmpty (AuxPrimeMarked.UnramEmb P s) ∨
        ∃ F : NativeFormalParamInputs P.d (AuxPrimeMarked.unramWord P s)
            (rename (Equiv.prodPUnit (AuxPrimeMarked.unramWord P s).Mark).symm
              (rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm θ_unram)),
          ∀ y, (F.t y : ℂ_[P.d]) = ιₚ (r (AuxPrimeMarked.unramWordMarkEquiv P s y).val)) :
    let par := D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers
    (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
      (M := D₀.model par) u lat D₀.isSection (powers.signedDivisor lat par)).HasCanonicalAuxBasis a := by
  let par := D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers
  let : ModuleObj (𝓞 (P.E s)) (D₀.model par).group := inferInstanceAs (ModuleObj (𝓞 (P.E s)) D₀.group)
  let Ch := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
    (M := D₀.model par) u lat D₀.isSection (powers.signedDivisor lat par)
  have hcm_ch : ∀ (a₀ : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      Ch.expMap (cmActionFock (P.E s) Unit a₀ z) = a₀ • Ch.expMap z := fun a₀ z ↦ by
    let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K_emb.val.toRingHom) (A := D₀.group)
    change (complexBaseIso K_emb.val.toRingHom).hom ≫ hbc.pointEquiv (u.expMap (cmActionFock (P.E s) Unit a₀ z)) =
      a₀ • ((complexBaseIso K_emb.val.toRingHom).hom ≫ hbc.pointEquiv (u.expMap z))
    rw [cm a₀ z, map_smul, ModuleObj.comp_smul]
  have hros := D₀.rosati_of_markedThetaPowers P s u lat powers cm
    (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) (fst D₀.group D₀.group) (snd D₀.group D₀.group)
  exact Ch.hasCanonicalAuxBasis_of_formalGroup_and_rosati par hcm_ch hros
    D₀.section D₀.isSection r hr B D i hi hB N_ram hN_low hN_mod hN_eq
    H_ram hH_ram0 l₀ hmul_ram hquad_ram h_unram

/-- **Soundness-upgraded general-`k` `HasCanonicalAuxBasis` from `U_π` with `C π_ram ∣ pderiv U_π`
and per-row weighted ramified Hessian (ZERO `H_ram`, ZERO constant-`c_ram` obstruction, ZERO `par`,
ZERO `hCube`, ZERO `hDeltaAdj`, ZERO `hnat_ram`!):**
consumes `AuxPrimeRamified.exists_ramified_block_of_pderiv_dvd`, `hasIntegralCube_on_auxOriginDisk`,
`integral_blockAdjoint_on_auxOriginDisk`, and `ramBlock_nat_mul_quotient_mem_of_originDisk` directly
on `PrincipalThetaModel`! -/
theorem _root_.ERH.VacuumDescent.PrincipalThetaModel.hasCanonicalAuxBasis_of_pderiv_dvd
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} [PadicPlace P.d]
    {K_emb : IntermediateField ℚ ℂ} [NumberField K_emb]
    (D₀ : PrincipalThetaModel K_emb) [ModuleObj (𝓞 (P.E s)) D₀.group]
    (u : Uniformisation ((Over.pullback (complexBase K_emb.val.toRingHom)).obj D₀.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ u)
    (cm : ∀ (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z)
    {a : P.Φ s → ℂ} (r : P.Φ s → ℂ)
    (hr : ∀ τ, ‖ιₚ (r τ)‖ = (P.d : ℝ) ^ (-((AuxPrimeMarked.numer P s τ : ℝ) / AuxPrimeMarked.denom P s)))
    (B : MvPowerSeries (P.Φ s × Unit) ℂ)
    (D : IntegralMarkedDisk P.d (fun z : (P.Φ s × Unit) → ℂ ↦
      ((signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) u lat D₀.isSection
        (powers.signedDivisor lat (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers))).integralChartPoint
        (p := P.d) (fun q ↦ (r q.1 * a q.1) * z q)).left))
    (i : D₀.chart)
    (hi : LandsIn (D.point ≫ (chartProjection (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) (p := P.d)).left)
      (D₀.line.opens i))
    (hB : ReadsTaylor (B.rescale (fun q ↦ r q.1))
      (fun z ↦ (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
        (M := D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers)) u lat D₀.isSection
        (powers.signedDivisor lat (D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers))).basis
        (fun q ↦ (r q.1 * a q.1) * z q) i))
    -- Ramified block: equivariant Frobenius chart `Y_ram` + integral unit `U_π` with `C π_ram ∣ pderiv U_π`:
    (Y_ram : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true →
      MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hY0 : ∀ q, constantCoeff (Y_ram q) = 0)
    (hYfrob : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣
      Y_ram q - (MvPowerSeries.X q + Y_ram ((AuxPrimeMarked.ramBlockPermG P s).symm q) ^ P.d))
    (hYeq : ∀ (u₀ : (ZMod P.d)ˣ) q,
      rescale (fun _ ↦ (teichmullerZMod P.d u₀ : ℂ_[P.d])) (seriesToCp (Y_ram q)) =
        (teichmullerZMod P.d u₀ : ℂ_[P.d]) • seriesToCp (Y_ram q))
    (U_π : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) (valRingCp P.d))
    (hU1 : constantCoeff U_π = 1)
    (hpderiv : ∀ q, MvPowerSeries.C (auxPrimePiRam P.d) ∣ pderiv q U_π)
    (hmul_ram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
      AuxPrimeRamified.ramQ P s • New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val))) -
        rescale (fun _ ↦ AuxPrimeRamified.ramPi P s)
          (New.mvLogOf (θ_ram.rescale (fun q ↦ ιₚ (r q.val)))) =
        New.mvLogOf ((seriesToCp U_π).subst (fun q ↦ ιₚ (r q.val) • seriesToCp (Y_ram q))))
    (hdeg2_nonpartner : ∀ r₁ r₂ : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
      r₂ ≠ AuxPrimeMarked.ramBlockPermM P s r₁ →
      ‖((coeff (Finsupp.single r₁ 1 + Finsupp.single r₂ 1) U_π : valRingCp P.d) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹)
    -- Unramified block: empty OR `NativeChartInputs` matching `ιₚ (r τ)`:
    (h_unram :
      let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
        (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
      let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
      IsEmpty (AuxPrimeMarked.UnramEmb P s) ∨
        ∃ N : NativeChartInputs P.d (AuxPrimeMarked.unramWord P s)
            (rename (Equiv.prodPUnit (AuxPrimeMarked.unramWord P s).Mark).symm
              (rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm θ_unram)),
          ∀ y, (N.t y : ℂ_[P.d]) = ιₚ (r (AuxPrimeMarked.unramWordMarkEquiv P s y).val)) :
    let par := D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers
    (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
      (M := D₀.model par) u lat D₀.isSection (powers.signedDivisor lat par)).HasCanonicalAuxBasis a := by
  classical
  let par := D₀.parallelogramLaw_of_markedThetaPowers P s u lat powers
  let : ModuleObj (𝓞 (P.E s)) (D₀.model par).group := inferInstanceAs (ModuleObj (𝓞 (P.E s)) D₀.group)
  let Ch := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K_emb.val.toRingHom)
    (M := D₀.model par) u lat D₀.isSection (powers.signedDivisor lat par)
  have hcm_ch : ∀ (a₀ : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      Ch.expMap (cmActionFock (P.E s) Unit a₀ z) = a₀ • Ch.expMap z := fun a₀ z ↦ by
    let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K_emb.val.toRingHom) (A := D₀.group)
    change (complexBaseIso K_emb.val.toRingHom).hom ≫ hbc.pointEquiv (u.expMap (cmActionFock (P.E s) Unit a₀ z)) =
      a₀ • ((complexBaseIso K_emb.val.toRingHom).hom ≫ hbc.pointEquiv (u.expMap z))
    rw [cm a₀ z, map_smul, ModuleObj.comp_smul]
  have hros := D₀.rosati_of_markedThetaPowers P s u lat powers cm
    (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) (fst D₀.group D₀.group) (snd D₀.group D₀.group)
  have hB0_norm : ‖ιₚ (constantCoeff B)‖ = 1 :=
    Ch.norm_constantCoeff_of_originDisk a r B D hi hB
  have hB0_ne : constantCoeff B ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hB0_norm; norm_num at hB0_norm
  let B_norm : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    (MvPowerSeries.rename Prod.fst ((constantCoeff B)⁻¹ • B)).map ιₚ
  have hB_norm1 : constantCoeff B_norm = 1 := by
    dsimp only [B_norm]
    rw [constantCoeff_map, constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply, coeff_smul,
      coeff_zero_eq_constantCoeff_apply, inv_mul_cancel₀ hB0_ne, map_one]
  let B_init : MvPowerSeries (P.Φ s) ℂ_[P.d] := B_norm.rescale (fun τ ↦ ιₚ (r τ))
  have hB_init1 : constantCoeff B_init = 1 := by
    dsimp only [B_init]; rw [New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
  let θ_ram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s true) B_norm
  let θ_unram := MvPowerSeries.killCompl (AuxPrimeMarked.ramBlockEmb P s false) B_norm
  have hθ_ram1 : constantCoeff θ_ram = 1 := by
    change coeff 0 (MvPowerSeries.killCompl _ B_norm) = 1
    rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]; exact hB_norm1
  have hr_ram : ∀ q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true,
      ‖ιₚ (r q.val)‖ = (P.d : ℝ) ^ (-(1 / (2 * ((P.d : ℝ) - 1)))) := fun q ↦ by
    have hq_ram : ‖ιₚ (Φ q.val (P.rE s))‖ < 1 := by
      have hprop := q.property; simpa [AuxPrimeMarked.ramBlock] using hprop
    rw [hr q.val, AuxPrimeRamified.radius_eq_of_ram P s hq_ram]
  have hm_inv (q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      AuxPrimeMarked.ramBlockPermM P s (AuxPrimeMarked.ramBlockPermM P s q) = q :=
    Subtype.ext (AuxPrimeMarked.partner_zero_involutive P s q.val)
  have hm_ne (q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true) :
      AuxPrimeMarked.ramBlockPermM P s q ≠ q := by
    intro h
    have hcoord := congrArg (fun x : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) true ↦
      (P.placeCoord s x.val : ZMod (P.q₁ s))) h
    change (P.placeCoord s (P.partner s P.d 0 q.val) : ZMod (P.q₁ s)) = _ at hcoord
    rw [P.placeCoord_partner s (P.coprime_q₁_d s).symm, pow_zero, neg_mul, one_mul] at hcoord
    have h20 : (2 : ZMod (P.q₁ s)) * (P.placeCoord s q.val : ZMod (P.q₁ s)) = 0 := by
      linear_combination -hcoord
    have h2 : (2 : ZMod (P.q₁ s)) = 0 := by
      have hmul := congrArg (· * (((P.placeCoord s q.val)⁻¹ : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s))) h20
      simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] using hmul
    have hdvd : P.q₁ s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (P.q₁ s)).1 (by exact_mod_cast h2)
    have hq_ge : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_18480.mul_right _)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  -- (1) Ramified block via `AuxPrimeRamified.exists_ramified_block_of_pderiv_dvd`.
  obtain ⟨W_ram, Ξ_ram, c_ram, -, hΞ_ram0, hrf, hrh⟩ :=
    AuxPrimeRamified.exists_ramified_block_of_pderiv_dvd P s
      (AuxPrimeMarked.ramBlockPermG P s) (AuxPrimeMarked.ramBlockPermM P s) hm_inv hm_ne
      hr_ram hθ_ram1 (fun n hn ↦ Ch.ramBlock_nat_mul_quotient_mem_of_originDisk D₀.section D₀.isSection
        r hr B D i hi hB n hn)
      Y_ram hY0 hYfrob hYeq U_π hU1 hpderiv hmul_ram hdeg2_nonpartner
  -- (2) Unramified block via `AuxPrimeUnramified.exists_unramified_block_of_chartInputs` (or empty).
  have h_unram_out :
      ∃ (W_unram Ξ_unram : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) (valRingCp P.d)),
        constantCoeff Ξ_unram = 0 ∧
        θ_unram.rescale (fun q ↦ ιₚ (r q.val)) = seriesToCp W_unram *
          New.expSubst (((auxPrimeClassScale P.d false : ℂ_[P.d]) * auxPrimeCommonKappa P.d) •
            seriesToCp Ξ_unram) ∧
        (∃ (Y : AuxPrimeMarked.UnramEmb P s → MvPowerSeries (AuxPrimeMarked.unramWord P s).Mark (valRingCp P.d)),
          (∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y)) ∧
          (∀ y, MvPowerSeries.C (P.d : valRingCp P.d) ∣ Y ((AuxPrimeMarked.unramWord P s).g y) -
            ((if h : (AuxPrimeMarked.unramWord P s).mark ((AuxPrimeMarked.unramWord P s).g y) then
                MvPowerSeries.X (⟨(AuxPrimeMarked.unramWord P s).g y, h⟩ : (AuxPrimeMarked.unramWord P s).Mark) else 0) +
              (Y y) ^ P.d)) ∧
          ∃ (terms : ℕ) (src : Fin terms → AuxPrimeMarked.UnramEmb P s) (exp : Fin terms → ℕ)
            (ca ca' : Fin terms → valRingCp P.d),
            MvPowerSeries.C (P.d : valRingCp P.d) ∣ rename (AuxPrimeMarked.unramWordMarkEquiv P s).symm Ξ_unram - ∑ j,
              let A := Y (src j) ^ P.d ^ exp j *
                Y ((AuxPrimeMarked.unramWord P s).c ((AuxPrimeMarked.unramWord P s).g^[exp j] (src j)))
              MvPowerSeries.C (ca j) * A + MvPowerSeries.C (ca' j) * A ^ P.d) := by
    rcases h_unram with hempty | ⟨N, hNt⟩
    · have : IsEmpty (AuxPrimeMarked.UnramEmb P s) := hempty
      have : IsEmpty (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) :=
        (AuxPrimeMarked.unramWordMarkEquiv P s).symm.isEmpty
      refine ⟨1, 0, by simp, ?_, fun y ↦ (hempty.false y).elim, fun y ↦ (hempty.false y).elim,
        fun y ↦ (hempty.false y).elim, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      · have hθ_u1 : constantCoeff θ_unram = 1 := by
          change coeff 0 (MvPowerSeries.killCompl _ B_norm) = 1
          rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero]; exact hB_norm1
        have h0_exp : New.expSubst (0 : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) ℂ_[P.d]) = 1 := by
          simpa using New.expSubst_nsmul
            (g := (0 : MvPowerSeries (AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false) ℂ_[P.d]))
            (by simp) 0
        rw [map_zero, smul_zero, h0_exp, map_one, mul_one]
        ext d
        have hd0 : d = 0 := Subsingleton.elim d 0
        subst hd0
        rw [coeff_zero_eq_constantCoeff_apply, New.Raynaud.constantCoeff_rescale_mv, hθ_u1]; simp
      · simp only [map_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; exact dvd_zero _
    · obtain ⟨W_u, Ξ_u, hΞ_u0, huf, hrec⟩ :=
        AuxPrimeUnramified.exists_unramified_block_of_chartInputs
          (AuxPrimeMarked.unramWord P s) (AuxPrimeMarked.unramWordMarkEquiv P s) N
      have hscale : (fun q : AuxPrimeMarked.Row (AuxPrimeMarked.ramBlock P s) false ↦
          (N.t ((AuxPrimeMarked.unramWordMarkEquiv P s).symm q) : ℂ_[P.d])) =
          fun q ↦ ιₚ (r q.val) := by
        funext q; rw [hNt, Equiv.apply_symm_apply]
      rw [hscale] at huf
      exact ⟨W_u, Ξ_u, hΞ_u0, huf, hrec⟩
  obtain ⟨W_unram, Ξ_unram, hΞ_unram0, huf, hur⟩ := h_unram_out
  -- (3) Cross-block residual via `hasIntegralCube_on_auxOriginDisk` + `integral_blockAdjoint_on_auxOriginDisk`.
  have hCube := Ch.hasIntegralCube_on_auxOriginDisk (AuxPrimeRamified.three_le_d P) par r B D i hi hB
  let B_ram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ‖ιₚ (Φ τ (P.rE s))‖ < 1
  let B_unram : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ ¬‖ιₚ (Φ τ (P.rE s))‖ < 1
  have hDeltaAdj :
      ∀ (ς : InfinitePlace k) (hne : ς ≠ P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val),
        let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
        let e : ↥B_ram ⊕ ↥B_ς ↪ P.Φ s :=
          ⟨Sum.elim Subtype.val Subtype.val, fun u v huv ↦ by
            cases u with
            | inl x => cases v with
              | inl y => exact congrArg Sum.inl (Subtype.ext huv)
              | inr y =>
                have hx := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 x.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hy := (Finset.mem_filter.1 y.2).2
                exact absurd (hy.symm.trans ((congrArg (P.placeRow s) huv.symm).trans hx)) hne
            | inr x => cases v with
              | inl y =>
                have hy := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 y.2).2
                  (AuxPrimeRamified.nonempty_ramRow P s).some.property
                have hx := (Finset.mem_filter.1 x.2).2
                exact absurd (hx.symm.trans ((congrArg (P.placeRow s) huv).trans hy)) hne
              | inr y => exact congrArg Sum.inr (Subtype.ext huv)⟩
        WildThetaDisc.IntegralCoeffs
          (WildThetaDisc.blockAdjointQuotient (WildThetaDisc.blockPairMixed B_init e)
            (AuxPrimeRamified.ramQ P s) (ιₚ (ς.embedding (P.δ : k)))) := by
    intro ς hne
    let B_ς : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ P.placeRow s τ = ς
    have hdisj : Disjoint B_ram B_ς := by
      rw [Finset.disjoint_left]; intro τ h1 h2
      have hrow1 := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 h1).2
        (AuxPrimeRamified.nonempty_ramRow P s).some.property
      exact hne (((Finset.mem_filter.1 h2).2).symm.trans hrow1)
    have hstar_δ : star (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) = algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ := by
      apply Subtype.ext; change star (algebraMap k (P.E s) (P.δ : k)) = algebraMap k (P.E s) (P.δ : k)
      let τ₀ : P.Φ s := (AuxPrimeRamified.nonempty_ramRow P s).some.val
      apply (Φ τ₀).injective; rw [map_star_complex (Φ τ₀)]
      have h1 : Φ τ₀ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ₀).embedding (P.δ : k) :=
        RingHom.congr_fun (P.placeRow_embedding s τ₀).symm (P.δ : k)
      rw [h1]
      exact RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.1
        (NumberField.IsTotallyReal.isReal (P.placeRow s τ₀))) (P.δ : k)
    have hα : ∀ τ ∈ B_ram, Φ τ ((algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ : 𝓞 (P.E s)) : P.E s) =
        (P.placeRow s (AuxPrimeRamified.nonempty_ramRow P s).some.val).embedding (P.δ : k) := by
      intro τ hτ
      have hrow := AuxPrimeRamified.placeRow_eq_of_ram P s (Finset.mem_filter.1 hτ).2
        (AuxPrimeRamified.nonempty_ramRow P s).some.property
      change Φ τ (algebraMap k (P.E s) (P.δ : k)) = _
      have h1 : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
        RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
      rw [h1, hrow]
    have hβ : ∀ τ ∈ B_ς, Φ τ ((star (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) : 𝓞 (P.E s)) : P.E s) =
        ς.embedding (P.δ : k) := by
      intro τ hτ; rw [hstar_δ]; change Φ τ (algebraMap k (P.E s) (P.δ : k)) = _
      have h1 : Φ τ (algebraMap k (P.E s) (P.δ : k)) = (P.placeRow s τ).embedding (P.δ : k) :=
        RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : k)
      rw [h1, (Finset.mem_filter.1 hτ).2]
    exact Ch.integral_blockAdjoint_on_auxOriginDisk hcm_ch (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ) hros
      hdisj _ (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ hα hβ r B D i hi hB
  obtain ⟨hres_init_int, -⟩ :=
    AuxPrimeRamified.integral_twoBlock_residual_of_cube_and_delta_adj P s hB_init1 hCube hDeltaAdj
  have hB_ram_eq : B_ram = Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = true := by
    ext τ; simp [B_ram, AuxPrimeMarked.ramBlock]
  have hB_unram_eq : B_unram = Finset.univ.filter fun τ : P.Φ s ↦ AuxPrimeMarked.ramBlock P s τ = false := by
    ext τ; simp [B_unram, AuxPrimeMarked.ramBlock]
  have hface_res (S : Finset (P.Φ s)) :
      WildThetaDisc.face S B_init = (WildThetaDisc.face S B_norm).rescale (fun τ ↦ ιₚ (r τ)) := by
    dsimp only [B_init, WildThetaDisc.face]; rw [rescale_rescale, rescale_rescale, mul_comm]
  let res_Φ : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    C (ιₚ (constantCoeff B)) * WildThetaDisc.subsetPairQuotient B_norm B_ram B_unram
  let residual : MvPowerSeries (P.Φ s × Unit) ℂ_[P.d] := rename (fun τ : P.Φ s ↦ (τ, ())) res_Φ
  have hres_rescale_Φ : res_Φ.rescale (fun τ ↦ ιₚ (r τ)) =
      C (ιₚ (constantCoeff B)) * WildThetaDisc.subsetPairQuotient B_init B_ram B_unram := by
    have h1_norm : constantCoeff (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm) = 1 := by
      simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
    have h1_init : constantCoeff (WildThetaDisc.face B_ram B_init * WildThetaDisc.face B_unram B_init) = 1 := by
      simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_init1]
    have hinv_res :
        ((WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm).invOfUnit 1).rescale
            (fun τ ↦ ιₚ (r τ)) =
          (WildThetaDisc.face B_ram B_init * WildThetaDisc.face B_unram B_init).invOfUnit 1 := by
      have hmul := congrArg (rescale (fun τ ↦ ιₚ (r τ))) (mul_invOfUnit _ 1 h1_norm)
      rw [map_mul, map_mul, ← hface_res B_ram, ← hface_res B_unram, map_one] at hmul
      exact (isUnit_iff_constantCoeff.2 (h1_init ▸ isUnit_one)).mul_left_cancel
        (hmul.trans (mul_invOfUnit _ 1 h1_init).symm)
    dsimp only [res_Φ, WildThetaDisc.subsetPairQuotient]
    rw [map_mul, map_mul, show (C (ιₚ (constantCoeff B))).rescale (fun τ ↦ ιₚ (r τ)) =
      C (ιₚ (constantCoeff B)) by rw [rescale_eq_subst, subst_C], ← hface_res (B_ram ∪ B_unram), hinv_res]
  have hres_int : residual.rescale (fun z ↦ ιₚ (r z.1)) ∈ seriesToCp.range := by
    have hres_Φ_int : WildThetaDisc.IntegralCoeffs (res_Φ.rescale (fun τ ↦ ιₚ (r τ))) := by
      rw [hres_rescale_Φ]; intro d; rw [coeff_C_mul, norm_mul, hB0_norm, one_mul]; exact hres_init_int d
    obtain ⟨L, hL⟩ := New.Raynaud.mem_range_seriesToCp_iff.2 hres_Φ_int
    refine ⟨rename (fun τ : P.Φ s ↦ (τ, ())) L, ?_⟩
    have hcomm : residual.rescale (fun z ↦ ιₚ (r z.1)) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (res_Φ.rescale (fun τ ↦ ιₚ (r τ))) := by
      dsimp only [residual]; simp only [rescale_eq_subst, rename_eq_subst]
      rw [subst_comp_subst_apply (.X_comp _) (.smul_X _), subst_comp_subst_apply (.smul_X _) (.X_comp _)]
      congr 1; funext τ
      simp [MvPowerSeries.subst_X (.smul_X _), MvPowerSeries.subst_smul (.X_comp _), MvPowerSeries.subst_X (.X_comp _)]
    rw [hcomm, ← hL]; exact (MvPowerSeries.rename_map _ _ _).symm
  have hphys : B.map ιₚ = rename AuxPrimeMarked.rowVar θ_ram *
      rename AuxPrimeMarked.rowVar θ_unram * residual := by
    have hB_Φ : B.map ιₚ = rename (fun τ : P.Φ s ↦ (τ, ())) (C (ιₚ (constantCoeff B)) * B_norm) := by
      have hren_id : rename (fun τ : P.Φ s ↦ (τ, ())) (rename Prod.fst ((constantCoeff B)⁻¹ • B)) =
          (constantCoeff B)⁻¹ • B := by
        rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.X_comp _)]
        have hcomp : (fun s_1 : P.Φ s × Unit ↦
            subst (MvPowerSeries.X (R := ℂ) ∘ fun τ : P.Φ s ↦ (τ, ()))
              ((MvPowerSeries.X (R := ℂ) ∘ Prod.fst) s_1)) = MvPowerSeries.X (R := ℂ) := by
          funext ⟨τ, ⟨⟩⟩; simp [subst_X (.X_comp _)]
        rw [hcomp, subst_self]; rfl
      rw [map_mul, rename_C, show rename (fun τ : P.Φ s ↦ (τ, ())) B_norm =
        (rename (fun τ : P.Φ s ↦ (τ, ())) (rename Prod.fst ((constantCoeff B)⁻¹ • B))).map ιₚ from
          (MvPowerSeries.rename_map (fun τ : P.Φ s ↦ (τ, ())) ιₚ _), hren_id, ← smul_eq_C_mul,
        show ((constantCoeff B)⁻¹ • B).map ιₚ = (ιₚ (constantCoeff B))⁻¹ • B.map ιₚ by
          ext d; simp [coeff_map, map_inv₀],
        smul_smul, mul_inv_cancel₀ ((map_ne_zero ιₚ).2 hB0_ne), one_smul]
    have hfac_norm : B_norm = WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm *
        WildThetaDisc.subsetPairQuotient B_norm B_ram B_unram := by
      have hunion : B_ram ∪ B_unram = Finset.univ := by
        ext τ; simp only [B_ram, B_unram, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hface_univ : WildThetaDisc.face (Finset.univ : Finset (P.Φ s)) B_norm = B_norm := by
        simp only [WildThetaDisc.face, Finset.mem_univ, ↓reduceIte]
        change rescale 1 B_norm = B_norm; rw [rescale_one, RingHom.id_apply]
      have h1_prod : constantCoeff (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm) = 1 := by
        simp [WildThetaDisc.face, New.Raynaud.constantCoeff_rescale_mv, hB_norm1]
      unfold WildThetaDisc.subsetPairQuotient
      rw [hunion, hface_univ, mul_comm (WildThetaDisc.face B_ram B_norm * WildThetaDisc.face B_unram B_norm),
        mul_assoc, invOfUnit_mul _ 1 h1_prod, mul_one]
    have hrow_ram : rename AuxPrimeMarked.rowVar θ_ram =
        rename (fun τ : P.Φ s ↦ (τ, ())) (WildThetaDisc.face B_ram B_norm) := by
      rw [hB_ram_eq, ← rename_ramBlockEmb_killCompl P s true B_norm, rename_rename]; rfl
    have hrow_unram : rename AuxPrimeMarked.rowVar θ_unram =
        rename (fun τ : P.Φ s ↦ (τ, ())) (WildThetaDisc.face B_unram B_norm) := by
      rw [hB_unram_eq, ← rename_ramBlockEmb_killCompl P s false B_norm, rename_rename]; rfl
    rw [hB_Φ, hrow_ram, hrow_unram]; dsimp only [residual, res_Φ]; rw [← map_mul, ← map_mul]; congr 1
    conv_lhs => rw [hfac_norm]
    ring
  exact ⟨r, B, D, i, hr, hi, hB, (fun τ ↦ ιₚ (r τ)), θ_ram, W_ram, Ξ_ram, c_ram, (fun _ ↦ 0), θ_unram, W_unram, Ξ_unram, residual,
    hr, hΞ_ram0, hrf, by simpa only [zero_smul, Finset.sum_const_zero, add_zero] using hrh, hΞ_unram0, huf, hur, hres_int, hphys⟩

end OriginDiskCubeAndRosati

end ERH.VacuumDescent.CubicalFibreModel
