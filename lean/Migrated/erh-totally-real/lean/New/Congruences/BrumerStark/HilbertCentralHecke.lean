import New.Congruences.BrumerStark.HilbertGroupHecke

/-! # The central Hecke eigenvalue of a marked Hilbert form

The central translate at a good prime scales both chart ideals by its inverse.
The finite determinant normalization cancels the norm power in the lattice
form's homogeneity law, giving precisely the nebentype of the constituent.
-/

noncomputable section

open New New.CMType New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)

omit [IsTotallyReal F] in
private theorem central_chart (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (u : (𝔸f F)ˣ) (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) {z : V → ℂ} (hz : z ∈ hilbertTube V) :
    hilbertOrdinaryAdelicForm H hN (diagGL ![u * hilbertPrimeIdele w,hilbertPrimeIdele w]) z =
      ψ w.asIdeal * (w.q : ℂ)^k * hilbertOrdinaryAdelicForm H hN (diagGL ![u,1]) z := by
  let A := ideleDivisor F u⁻¹
  obtain ⟨-, c, hlev, -⟩ := H.2.2.choose_spec.1
  have hcop := (sup_comm w.asIdeal N).trans ((coprime_prime_iff w.prime).mpr hw)
  have hh := hlev.ideal_homog w.asIdeal ⊤ w.ne_bot top_ne_bot hcop (top_sup_eq N) A.val A.ne_zero z hz
  simp only [coeIdeal_top, inv_one, mul_one] at hh
  have he : (ideleDivisor F (u * hilbertPrimeIdele w)⁻¹).val =
      (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * A.val := by
    simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, map_inv, Units.val_inv_eq_inv_val, hilbertPrimeIdele_divisor, A]
  have hv := hilbertAdelicValue_vertical hlev hN (u * hilbertPrimeIdele w) w hw z
  rw [he] at hv
  have hd := hilbertAdelicValue_chart hlev hN A _ (hilbert_diagonal_chart u).1 (hilbert_diagonal_chart u).2 z
  exact hv.trans (hh.trans (congrArg (ψ w.asIdeal * (w.q : ℂ)^k * ·) hd.symm))

private theorem central_positive (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (u : (𝔸f F)ˣ) (w : FinPlace F) (hw : ¬w.asIdeal ∣ N)
    (y : V → GL (Fin 2) ℝ) (hy : ∀ v, 0 < (y v).det.val) :
    hilbertFullGroupValue H hN y (diagGL ![u * hilbertPrimeIdele w,hilbertPrimeIdele w]) =
      ψ w.asIdeal * hilbertFullGroupValue H hN y (diagGL ![u,1]) := by
  let π := hilbertPrimeIdele w
  obtain ⟨z,hz,C,hC⟩ := hilbertGroupValue_finite_factor H hN y hy
  have read (g : G) := (hilbertFullGroupValue_positive H hN y hy g).trans (hC g)
  have det (b d : (𝔸f F)ˣ) : (diagGL ![b,d]).det = b*d := by
    apply Units.ext
    simp [GeneralLinearGroup.val_det_apply, Fin.prod_univ_two]
  have hπ : finIdeleAbs π = (w.q : ℝ)⁻¹ := by
    rw [show π = locIdele w (uniformizer w) from rfl, finIdeleAbs_locIdele,
      norm_locField_eq_q_zpow (uniformizer w).ne_zero]
    simp
  have hq : 0 < (w.q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.q_ne_zero)
  have hn : (finIdeleAbs (u * π * π)) ^ ((k : ℝ)/2) * (w.q : ℝ)^k = (finIdeleAbs u) ^ ((k : ℝ)/2) := by
    rw [mul_assoc, map_mul, map_mul, hπ, Real.mul_rpow (show 0 < finIdeleAbs u from ideleAbs_pos).le (by positivity),
      ← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.mpr hq).le]
    rw [Nat.cast_ofNat, show (2 : ℝ) * (k / 2 : ℝ) = k by ring, Real.rpow_natCast, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq.ne'), mul_one]
  have hc := congrArg Complex.ofReal hn
  push_cast at hc
  rw [read, read, det, det, mul_one, central_chart H hN u w hw hz]
  linear_combination C * ψ w.asIdeal * hilbertOrdinaryAdelicForm H hN (diagGL ![u,1]) z * hc

/-- The central uniformizer at any good prime acts by the actual central character
in every archimedean and finite frame of the normalized vector. -/
theorem hilbertFullGroupValue_central (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) (x : V → GL (Fin 2) ℝ) (g : G) :
    hilbertFullGroupValue H hN x (g * diagGL ![hilbertPrimeIdele w,hilbertPrimeIdele w]) =
      ψ w.asIdeal * hilbertFullGroupValue H hN x g := by
  let π := hilbertPrimeIdele w
  let b : Bool → G := fun i ↦ if i then diagGL ![π,π] else 1
  obtain ⟨y,u,hy,h⟩ := hilbertFullGroupValue_simultaneous H hN b x g
  have hd : diagGL ![u,1] * diagGL ![π,π] = diagGL ![u * π,π] := by
    rw [← map_mul diagGL]
    congr 1
    ext1 i
    fin_cases i <;> simp
  have hbase := h false
  have hshift := h true
  simp only [b, Bool.false_eq_true, ↓reduceIte, mul_one] at hbase
  simp only [b, ↓reduceIte, hd] at hshift
  rw [hshift, hbase]
  exact central_positive H hN u w hw y hy

end ERH.DKRibet
