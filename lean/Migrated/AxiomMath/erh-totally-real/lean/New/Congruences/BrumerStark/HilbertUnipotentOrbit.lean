import New.Congruences.BrumerStark.HilbertUnipotentPeriod
import New.Congruences.BrumerStark.HilbertGroupSmoothness

/-! # The upper unipotent orbit of the Hilbert eigenvector

The rational points are dense in the finite additive adeles. Modulo the
stabilizer of the finite frame this brings every unipotent translate back
to one frame, where a single Fourier lattice controls all real translates.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter
open scoped Classical Topology nonZeroDivisors ContDiff Matrix.Norms.Elementwise

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "A" => (V → ℝ) × 𝔸f F
local notation "GL₂" => GL (Fin 2)
local notation "upper" => GeneralLinearGroup.upperRightHom
local notation "fin" => algebraMap F (𝔸f F)

/-- The additive adelic coordinate of a rational upper unipotent. -/
def hilbertUnipotentDiagonal (F : Type) [Field F] [NumberField F] :
    F →+ (({v : InfinitePlace F // InfinitePlace.IsReal v} → ℝ) × 𝔸f F) :=
  (AddMonoidHom.pi fun v ↦ (realEmb F v).toAddMonoidHom).prod (algebraMap F (𝔸f F)).toAddMonoidHom

/-- The actual adelic Hilbert vector restricted to a left upper unipotent orbit. -/
def hilbertUnipotentValue (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (u : A) : ℂ :=
  hilbertFullGroupValue H hN (fun v ↦ upper (u.1 v) * x v) (upper u.2 * g)

private theorem map_upper {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    GeneralLinearGroup.map f (upper r) = upper (f r) := by
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp

theorem hilbertUnipotentValue_rational (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (r : F) (u : A) :
    hilbertUnipotentValue H hN x g (hilbertUnipotentDiagonal F r + u) =
      hilbertUnipotentValue H hN x g u := by
  change hilbertFullGroupValue H hN (fun v ↦ upper (realEmb F v r + u.1 v) * x v)
    (upper (fin r + u.2) * g) = _
  simpa only [hilbertUnipotentValue, AddChar.map_add_eq_mul, map_upper, mul_assoc] using
    hilbertFullGroupValue_rational H hN (upper r) (fun v ↦ upper (u.1 v) * x v) (upper u.2 * g)

/-- Every finite unipotent translate admits a rational adjustment which works
on a whole neighborhood, uniformly over the real unipotent coordinates. -/
theorem hilbertUnipotentValue_finite_adjustment (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (b : 𝔸f F) :
    ∃ r : F, ∀ᶠ b' in 𝓝 b, ∀ y : V → ℝ,
      hilbertUnipotentValue H hN x g (y,b') =
        hilbertUnipotentValue H hN x g (fun v ↦ y v - realEmb F v r,0) := by
  let U := hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)
  have ho : IsOpen {z : 𝔸f F | g⁻¹ * upper z * g ∈ U} :=
    (isOpen_hilbertFrameLevel N hN _).preimage (by fun_prop)
  have hopen : IsOpen {z : 𝔸f F | g⁻¹ * upper (b - z) * g ∈ U} :=
    ho.preimage (continuous_const.sub continuous_id)
  have hmem : g⁻¹ * upper (b - b) * g ∈ U := by
    rw [sub_self, AddChar.map_zero_eq_one, mul_one, inv_mul_cancel]
    exact U.one_mem
  obtain ⟨r, hr⟩ := denseRange_algebraMap_finAdele.exists_mem_open hopen ⟨b, hmem⟩
  have hn : ∀ᶠ b' in 𝓝 b, g⁻¹ * upper (b' - fin r) * g ∈ U :=
    (ho.preimage (show Continuous (fun b' : 𝔸f F ↦ b' - fin r) from
      continuous_id.sub continuous_const)).mem_nhds hr
  refine ⟨r, ?_⟩
  filter_upwards [hn] with b' hb
  intro y
  let w : A := (fun v ↦ y v - realEmb F v r, b' - fin r)
  have h : hilbertUnipotentDiagonal F r + w = (y,b') := by
    apply Prod.ext
    · funext v; change realEmb F v r + (y v - realEmb F v r) = y v; abel
    · change fin r + (b' - fin r) = b'; abel
  rw [← h, hilbertUnipotentValue_rational]
  unfold hilbertUnipotentValue
  simp only [AddChar.map_zero_eq_one, one_mul]
  simpa only [mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel, one_mul] using
    hilbertFullGroupValue_level H hN (fun v ↦ upper (w.1 v) * x v) g _ hb

/-- Joint continuity in the real and finite upper unipotent coordinates. -/
theorem hilbertUnipotentValue_continuous (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) : Continuous (hilbertUnipotentValue H hN x g) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨r,hr⟩ := hilbertUnipotentValue_finite_adjustment H hN x g u.2
  let X (w : A) (v : V) := upper (w.1 v - realEmb F v r) * x v
  have he : (fun w : A ↦ hilbertMatrixChart (fun y ↦ hilbertFullGroupValue H hN y g)
      (fun v ↦ (X w v).val)) =ᶠ[𝓝 u] hilbertUnipotentValue H hN x g := by
    filter_upwards [continuous_snd.continuousAt.eventually hr] with w hw
    simpa only [hilbertMatrixChart_units, hilbertUnipotentValue, AddChar.map_zero_eq_one,
      one_mul, X] using (hw w.1).symm
  apply (continuousAt_congr he).mp
  have hX : Continuous (fun w : A ↦ fun v ↦ (X w v).val) := by dsimp [X]; fun_prop
  exact (hilbertFullGroupValue_contDiffAt H hN g (X u)).continuousAt.comp hX.continuousAt

end ERH.DKRibet
