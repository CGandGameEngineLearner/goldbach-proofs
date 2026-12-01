import New.Congruences.BrumerStark.HilbertSimultaneousFrames
import New.Congruences.BrumerStark.HilbertHeckeResidues

/-!
# Arithmetic Hecke eigenvalues on the normalized adelic Hilbert vector

The neighbours all have finite determinant of norm |u| / q. In the normalized
group vector the arithmetic eigenvalue therefore acquires the factor q^(-k/2)
when the neighbour sum is averaged with the arithmetic factor 1/q.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)

omit [IsTotallyReal F] in
private theorem det_pair (u v : (𝔸f F)ˣ) : (diagGL ![u,v]).det = u*v := by
  apply Units.ext
  simp [GeneralLinearGroup.val_det_apply, Fin.prod_univ_two]

omit [IsTotallyReal F] in
private theorem det_chartTranslate (u : (𝔸f F)ˣ) (w : FinPlace F) (s : F) :
    (hilbertChartTranslate u w s).det = u * hilbertPrimeIdele w := by
  have h (x : 𝔸f F) : (GeneralLinearGroup.upperRightHom x).det = 1 := by
    apply Units.ext
    simp [GeneralLinearGroup.val_det_apply, det_fin_two]
  simp only [hilbertChartTranslate, hilbertHeckeTranslate, map_mul, det_pair, h, mul_one, one_mul]

private theorem component_hecke (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (u : (𝔸f F)ˣ) (w : FinPlace F) [Fintype (ResField w)] (x : V → GL₂ ℝ)
    (hx : ∀ v, 0 < (x v).det.val) :
    let value := hilbertFullGroupValue H hN x
    let shifts := ∑ r : ResField w, value (diagGL ![u,1] * hilbertHeckeTranslate w (hilbertResidueLift w r).val)
    let eig := ((((w.q : ℝ)⁻¹) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * ι (a w.asIdeal) * value (diagGL ![u,1])
    (¬w.asIdeal ∣ N → (w.q : ℂ)⁻¹ * (value (diagGL ![u,hilbertPrimeIdele w]) + shifts) = eig) ∧
    (w.asIdeal ∈ above F p → (w.q : ℂ)⁻¹ * shifts = eig) := by
  obtain ⟨S, hS, hcard, he⟩ := hilbertOrdinaryAdelicForm_hecke H hN u w
  obtain ⟨z, hz, C, hC⟩ := hilbertGroupValue_finite_factor H hN x hx
  let f := fun g ↦ hilbertOrdinaryAdelicForm H hN g z
  let value := hilbertFullGroupValue H hN x
  let μ (t : (𝔸f F)ˣ) : ℂ := C * ((finIdeleAbs t ^ ((k : ℝ) / 2) : ℝ) : ℂ)
  have read (g : GL₂ (𝔸f F)) : value g = μ g.det * f g :=
    (hilbertFullGroupValue_positive H hN x hx g).trans (hC g)
  let qFactor : ℂ := ((((w.q : ℝ)⁻¹) ^ ((k : ℝ) / 2) : ℝ) : ℂ)
  have hπ : finIdeleAbs (hilbertPrimeIdele w) = (w.q : ℝ)⁻¹ := by
    rw [hilbertPrimeIdele, finIdeleAbs_locIdele, norm_locField_eq_q_zpow (uniformizer w).ne_zero]
    simp
  have hchange : μ (u * hilbertPrimeIdele w) = qFactor * μ u := by
    dsimp only [μ, qFactor]
    have hq : 0 ≤ (w.q : ℝ)⁻¹ := by positivity
    rw [map_mul, hπ, Real.mul_rpow (show 0 < finIdeleAbs u from ideleAbs_pos).le hq, Complex.ofReal_mul]
    ring
  have hbase : value (diagGL ![u,1]) = μ u * f (diagGL ![u,1]) := by simpa only [det_pair, mul_one] using read (diagGL ![u,1])
  have hver := read (diagGL ![u,hilbertPrimeIdele w])
  rw [det_pair, hchange] at hver
  have hsum : (∑ s ∈ S, value (hilbertChartTranslate u w s)) =
      (qFactor * μ u) * ∑ s ∈ S, f (hilbertChartTranslate u w s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [read, det_chartTranslate, hchange]
  obtain ⟨hT,hU⟩ := he z hz
  have hr := hilbert_sum_local_residues N u w hS hcard value (hilbertFullGroupValue_level H hN x)
  change (¬w.asIdeal ∣ N → (w.q : ℂ)⁻¹ * (value _ + ∑ r : ResField w, value _) =
      qFactor * ι (a w.asIdeal) * value _) ∧
    (w.asIdeal ∈ above F p → (w.q : ℂ)⁻¹ * (∑ r : ResField w, value _) =
      qFactor * ι (a w.asIdeal) * value _)
  rw [← hr, hsum, hver, hbase]
  constructor
  · intro hoff
    linear_combination (qFactor * μ u) * hT hoff
  · intro hp
    linear_combination (qFactor * μ u) * hU hp

/-- Arithmetic-normalized finite translation equations at all adelic frames. The local
residue representatives are fixed independently of the determinant and all other places. -/
def HasHilbertHeckeReadings (p k : ℕ) (N : Ideal (𝓞 F)) (a : Ideal (𝓞 F) → ℂ)
    (f : (V → GL₂ ℝ) → GL₂ (𝔸f F) → ℂ) : Prop :=
  ∀ (w : FinPlace F) [Fintype (ResField w)] (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)),
    let affine := ∑ r : ResField w, f x (g * hilbertHeckeTranslate w (hilbertResidueLift w r).val)
    let eig := ((((w.q : ℝ)⁻¹) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * a w.asIdeal * f x g
    (¬w.asIdeal ∣ N → (w.q : ℂ)⁻¹ * (f x (g * diagGL ![1,hilbertPrimeIdele w]) + affine) = eig) ∧
    (w.asIdeal ∈ above F p → (w.q : ℂ)⁻¹ * affine = eig)

/-- At a good place the normalized vector has its original T coefficient; above p
the affine sum alone gives the ordinary U coefficient. -/
theorem hilbertFullGroupValue_hecke (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    HasHilbertHeckeReadings p k N (fun I ↦ ι (a I)) (hilbertFullGroupValue H hN) := by
  intro w _ x g
  let π := hilbertPrimeIdele w
  let T : Option (Option (ResField w)) → GL₂ (𝔸f F)
    | none => 1
    | some none => diagGL ![1,π]
    | some (some r) => hilbertHeckeTranslate w (hilbertResidueLift w r).val
  obtain ⟨y,u,hy,h⟩ := hilbertFullGroupValue_simultaneous H hN T x g
  let d := diagGL (![u,1] : Fin 2 → (𝔸f F)ˣ)
  let f := hilbertFullGroupValue H hN
  have hd : d * diagGL ![1,π] = diagGL ![u,π] := by
    apply Units.ext
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]
  have hbase : f x g = f y d := by simpa only [T, mul_one] using! h none
  have hvert : f x (g * diagGL ![1,π]) = f y (diagGL ![u,π]) := (h (some none)).trans (congrArg (f y) hd)
  have hshift (r : ResField w) : f x (g * hilbertHeckeTranslate w (hilbertResidueLift w r).val) =
      f y (d * hilbertHeckeTranslate w (hilbertResidueLift w r).val) := h (some (some r))
  dsimp only
  change (¬w.asIdeal ∣ N → (w.q : ℂ)⁻¹ * (f x (g * diagGL ![1,π]) + ∑ r : ResField w, f x _) =
      _ * _ * f x g) ∧ (w.asIdeal ∈ above F p → (w.q : ℂ)⁻¹ * (∑ r : ResField w, f x _) = _ * _ * f x g)
  simp only [hbase, hvert, hshift]
  exact component_hecke H hN u w y hy

end ERH.DKRibet
