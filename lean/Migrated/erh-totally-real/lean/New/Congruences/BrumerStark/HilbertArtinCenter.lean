import New.Congruences.BrumerStark.HilbertIdelicCenter
import New.Congruences.BrumerStark.HilbertLocalizedHeckePolynomial
import New.Congruences.BrumerStark.HilbertRayIdeleCharacter

/-! # Central action through the prescribed ray character at every finite place -/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter
open DedekindZetaZeroFree.AbelianQuotient
open scoped Classical Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {n L : Ideal (𝓞 F)} {hn : n ≠ ⊥}
  {p k : ℕ} {η : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "I∞" => V → ℝˣ
local notation "If" => (𝔸f F)ˣ
local notation "sc" => GeneralLinearGroup.scalar (Fin 2)

/-- The full center acts on the stabilized vector by its parallel real sign and by
the class-field character used by the representation receiver. This also specifies
the scalar action at the primes of the tame conductor and above the residue prime. -/
theorem hilbertFullGroupValue_ray_center
    (H : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a) (hL : L ≠ ⊥)
    (r : I∞) (t : If) x g :
    hilbertFullGroupValue H hL (fun v ↦ x v * sc (r v)) (g * sc t) =
      ((((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k) *
        ι (hilbertRayFiniteCharacter η t : K)) * hilbertFullGroupValue H hL x g := by
  obtain ⟨χ, hopen, -, hprin, hgood, hreal, hact⟩ := hilbertFullGroupValue_idelic_center H hL
  let ρ := χ.comp (MonoidHom.inr (I∞) If)
  let ν := (Units.map ι.toMonoidHom).comp (hilbertRayFiniteCharacter η)
  have ho : ρ.ker.IsOpen := hopen.preimage (continuous_const.prodMk continuous_id)
  have hv : ν.ker.IsOpen := ((locallyConstant_hilbertRayFiniteCharacter η).comp (Units.map ι.toMonoidHom)).isOpen_fiber 1
  have hW : ρ.eqLocus ν = ⊤ := by
    apply hilbert_idele_subgroup_eq_top
    · exact Subgroup.isOpen_mono (H₁ := ρ.ker ⊓ ν.ker)
        (fun _ h ↦ (MonoidHom.mem_ker.mp h.1).trans (MonoidHom.mem_ker.mp h.2).symm) (ho.inter hv)
    · intro b hb
      let R (v : V) := Units.map (realEmb F v).toMonoidHom b
      have hpos : 0 < ∏ v, (R v).val := Finset.prod_pos fun v _ ↦ hb (realEmb F v)
      have hR : χ (R,1) = 1 := Units.ext (by simpa [abs_of_pos hpos, hpos.ne'] using hreal R)
      have h := hprin b
      change χ (R,principalIdele b) = 1 at h
      rw [show (R, principalIdele b) = (R,1) * (1,principalIdele b) by simp, map_mul, hR, one_mul] at h
      change χ (1,principalIdele b) = Units.map ι.toMonoidHom (hilbertRayFiniteCharacter η (principalIdele b))
      rw [h, hilbertRayFiniteCharacter_positive η b hb, map_one]
    · filter_upwards [(Ideal.finite_factors hL).eventually_cofinite_notMem,
        (Ideal.finite_factors hn).eventually_cofinite_notMem] with w hw hn'
      apply Units.ext
      change (χ (1,hilbertPrimeIdele w) : ℂ) = ι (hilbertRayFiniteCharacter η (hilbertPrimeIdele w) : K)
      rw [hgood w hw, hilbertLocalizedWeight_at_good_prime ι η hn', hilbertRayFiniteCharacter_uniformizer η w hn']
  have he : ρ t = ν t := show t ∈ ρ.eqLocus ν from hW ▸ Subgroup.mem_top _
  rw [hact, show (r,t) = (r,1) * (1,t) by simp, map_mul, Units.val_mul, hreal]
  change _ * (ρ t : ℂ) * _ = _
  rw [he]
  rfl

end ERH.DKRibet
