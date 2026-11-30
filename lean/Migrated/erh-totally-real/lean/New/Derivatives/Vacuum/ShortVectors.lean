import New.Derivatives.Field.ChosenPlaces
import New.Derivatives.Vacuum.TightFrames

/-!
# Tight frames in `𝔞₀`

A tight frame of length `h` is a finite family of vectors `y` of the lattice `𝔞₀`, counted with
multiplicities, such that `∑ y, (y† z) y = h z` for all `z`: a resolution of `h`.

* `New.Parameters.exists_isTightFrame_coprime`: a tight frame in `𝔞₀` of a length `h` prime to `q₁`,
  namely `New.Parameters.dualResolutionFactor`.
* `New.Parameters.exists_isTightFrame_of_coprime`: this frame and the powers of `ζ` give tight
  frames of every length `m ≥ q₁ h + R (q₁ + h)` with multiplicities at least `R`.
* `New.Data.exists_short_isTightFrame_coprime`: the length `h` is at most the weight `b`, and the
  two frames contain a vector `y` with `HasUnitLinearForm`.
* `New.Data.exists_isTightFrame`: a tight frame of length `p₀ p₁ = D.M` with large multiplicities,
  where `p₀` and `p₁` are the two primes `D.levelPrime 0` and `D.levelPrime 1` of the data.

The powers of `ζ` are a tight frame of length `q₁`. The frame of length `h` comes from the powers of
`ζ⁻¹` and the orbits `ζ ^ k * τ(e i)` of a multiple `e i` in `𝔞₀` of their dual basis for the
Hermitian form `y'† y`, by replacing some pairs of members by their sums; the cross terms add
`β ^ j + conj β ^ j` to the length, which makes it prime to `q₁`.

Notions from other files:
* `P.E s` is the field `E = F(ζ)`, where `F = P.F = k(√-δ)` and `ζ = P.ζ s` is a primitive root of
  unity of order `q₁ = P.q₁ s = P.q₀ * towerDeg s`; here `q₀ = P.q₀` is the fixed modulus of the
  parameters and `towerDeg s = 3 ^ (log₃ s + 5) * 2 ^ s`. `P.zetaInt s` is `ζ` as an element of
  `𝓞 E`. For admissible data `D` the exponent `s` is `D.towerExp`, so that `D.E = P.E D.towerExp`.
* `P.Φ s` is the set of infinite places of `E`; `Φ τ` is the complex embedding of `E` chosen at the
  infinite place `τ`.
* `finiteImage id y ∈ Ô E` says that `y` lies in the lattice `𝔞₀ = E ∩ α Ô`, where `α` is the idele
  of the Weil data and `Ô` is the ring of integral finite adeles.
* `P.periodFactor s` is a complex number; by `norm_iota_periodFactor` its absolute value at an
  embedding `ιₚ : ℂ →+* ℂ_[p]` is given by the idele `α`.
* `β_F = (1 + r_F) / 2` is `P.betaF` in `𝓞 F` and `P.betaFInE s` in `𝓞 E`.

In comments `P'(ζ)` is `P.relDifferentGen s`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; `φ(q₁)` is the totient of `q₁`, `j` is the least integer with
`2 ^ j ≥ q₁`, and `y'† y = ∑ τ, τ(y) conj τ(y')`.
-/

open Polynomial Finset ComplexConjugate NumberField

namespace New

section Families

variable {E I J : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [Fintype J]

/-- The lattice of the `y` with `finiteImage id y = α⁻¹ y` integral at every finite place, that is
`E ∩ α Ô`, is closed under multiplication by integers of `E`. -/
lemma finiteImage_mul_mem (a : 𝓞 E) {y : E} (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (a * y) ∈ Ô E := by
  simpa [finiteImage, mul_left_comm] using mul_mem (algebraMap_mem_Ô.2 a.isIntegral_coe) hy

/-- The disjoint union of a tight frame `w` with multiplicities `m` and frame bound `M` and a tight
frame `w'` with multiplicities `m'` and frame bound `M'` is a tight frame with frame bound `M + M'`.
This disjoint union is the family `Sum.elim w w'` with multiplicities `Sum.elim m m'`. -/
lemma IsTightFrame.sumElim {w : I → E} {w' : J → E} {m : I → ℕ} {m' : J → ℕ} {M M' : ℕ}
    (hw : IsTightFrame w m M) (hw' : IsTightFrame w' m' M') :
    IsTightFrame (Sum.elim w w') (Sum.elim m m') (M + M') := by
  refine ⟨Sum.forall.2 ⟨hw.finiteImage_mem, hw'.finiteImage_mem⟩, fun σ τ ↦ ?_⟩
  simp [Fintype.sum_sum_type, hw.sum_mul_conj, hw'.sum_mul_conj, ite_add_ite]

/-- The disjoint union of finitely many tight frames `v i` of lengths `L i`, all with multiplicities
`1`, is a tight frame of length `∑ i, L i`. -/
lemma IsTightFrame.join_family {v : I → J → E} {L : I → ℕ}
    (hv : ∀ i : I, IsTightFrame (v i) 1 (L i)) :
    IsTightFrame (fun x : I × J ↦ v x.1 x.2) 1 (∑ i : I, L i) := by
  refine ⟨fun ⟨i, j⟩ ↦ (hv i).finiteImage_mem j, fun σ τ ↦ ?_⟩
  have h_sum (i : I) : ∑ j, Φ σ (v i j) * conj (Φ τ (v i j)) = if σ = τ then ↑(L i) else 0 := by
    simpa using (hv i).sum_mul_conj σ τ
  simp [Fintype.sum_prod_type, h_sum]

/-- Combining any two tight frames `(v₁, c₁)` of length `L₁` and `(v₂, c₂)` of length `L₂` with
coprime lengths `L₁.Coprime L₂` and positive multiplicities gives a tight frame of every length
`m ≥ L₁ * L₂ + R * (L₁ + L₂)` with all multiplicities at least `R`. -/
lemma exists_isTightFrame_of_coprime_frames {v₁ : I → E} {v₂ : J → E} {c₁ : I → ℕ} {c₂ : J → ℕ}
    {L₁ L₂ m R : ℕ} (hv₁ : IsTightFrame v₁ c₁ L₁) (hv₂ : IsTightFrame v₂ c₂ L₂)
    (hc₁ : ∀ i : I, 1 ≤ c₁ i) (hc₂ : ∀ j : J, 1 ≤ c₂ j)
    (h_coprime : L₁.Coprime L₂) (h_large : L₁ * L₂ + R * (L₁ + L₂) ≤ m) :
    ∃ c : I ⊕ J → ℕ, IsTightFrame (Sum.elim v₁ v₂) c m ∧ ∀ x : I ⊕ J, R ≤ c x := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * L₁ + b * L₂ = m - R * (L₁ + L₂) :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le L₁ L₂ _
      (by simp [h_coprime.gcd_eq_one])
      ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans (Nat.le_sub_of_add_le h_large))
  have h_sum : (a + R) * L₁ + (b + R) * L₂ = m := by lia
  have h₁ : IsTightFrame v₁ (fun i ↦ (a + R) * c₁ i) ((a + R) * L₁) := hv₁.mul_left (a + R)
  have h₂ : IsTightFrame v₂ (fun j ↦ (b + R) * c₂ j) ((b + R) * L₂) := hv₂.mul_left (b + R)
  refine ⟨_, by simpa only [h_sum] using h₁.sumElim h₂, Sum.forall.2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · exact le_trans (Nat.le_add_left R a) (Nat.le_mul_of_pos_right _ (hc₁ i))
  · exact le_trans (Nat.le_add_left R b) (Nat.le_mul_of_pos_right _ (hc₂ j))

/-- **Roadmap §4.1, Lemma `lem:frame` (tight frames over an arbitrary CM field `E`).**
For any CM field `E` with `CMType E` and `WeilData E` whose integers lie in `𝔞₀ = E ∩ α Ô`, and
any nonzero ideal `I` of `𝓞 E`, there are `w : Fin (Core.numInfPlaces E) → E`, positive integer
multiplicities `c`, and a positive integer frame bound `M'` with every `w i` in `I` forming a tight
frame `IsTightFrame w c M'`. -/
lemma exists_isTightFrame_of_ideal
    (h_int : ∀ a : 𝓞 E, finiteImage id (a : E) ∈ Ô E)
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ (w : Fin (Core.numInfPlaces E) → E) (c : Fin (Core.numInfPlaces E) → ℕ) (M' : ℕ),
      0 < M' ∧ (∀ i, 0 < c i) ∧ (∀ i, ∃ a ∈ I, (a : E) = w i) ∧ IsTightFrame w c M' := by
  classical
  -- Abstract `f = Core.numInfPlaces E` so matrix tactics never unfold `Fintype.card (InfinitePlace E)`.
  suffices ∀ (f : ℕ) (hf : f = Core.numInfPlaces E),
      ∃ (w : Fin f → E) (c : Fin f → ℕ) (M' : ℕ),
        0 < M' ∧ (∀ i, 0 < c i) ∧ (∀ i, ∃ a ∈ I, (a : E) = w i) ∧ IsTightFrame w c M' from
    this (Core.numInfPlaces E) rfl
  intro f hf
  let Eplus := maximalRealSubfield E
  have h_finrank : Module.finrank ℚ Eplus = f := by
    have h2 := Module.finrank_mul_finrank ℚ Eplus E
    rw [Algebra.IsQuadraticExtension.finrank_eq_two Eplus E,
      finrank_eq_two_mul_card_infinitePlace E, ← hf] at h2
    omega
  let b : Module.Basis (Fin f) ℚ Eplus := (Module.finBasis ℚ Eplus).reindex (finCongr h_finrank)
  -- Every embedding `Φ σ` takes real values on `E⁺`.
  have h_real (σ : InfinitePlace E) (x : Eplus) : (Φ σ (x : E)).im = 0 := by
    have hstar : star (x : E) = x := mem_maximalRealSubfield_iff_star_eq.1 x.2
    have hconj : conj (Φ σ (x : E)) = Φ σ (x : E) := by
      simpa [hstar] using (map_star_complex (Φ σ) (x : E)).symm
    exact Complex.conj_eq_iff_im.1 hconj
  have h_coe_re (σ : InfinitePlace E) (x : Eplus) : ((Φ σ (x : E)).re : ℂ) = Φ σ (x : E) :=
    Complex.ext rfl (by simp [h_real σ x])
  -- The rational trace Gram matrix `H i j = ½ Tr_{E/ℚ}(b_i b_j) = ∑ σ, Re(Φ σ b_i) Re(Φ σ b_j)`.
  let B : Matrix (InfinitePlace E) (Fin f) ℝ := Matrix.of fun σ i ↦ (Φ σ (b i : E)).re
  let H : Matrix (Fin f) (Fin f) ℚ :=
    Matrix.of fun i j ↦ Algebra.trace ℚ E ((b i : E) * (b j : E)) / 2
  have hH_symm : H.IsSymm := by
    ext i j
    simp [H, mul_comm]
  have hH_map : H.map (algebraMap ℚ ℝ) = B.transpose * B := by
    ext i j
    simp only [Matrix.map_apply, H, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
    rw [trace_eq_sum_Φ, ← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, Complex.mul_re, h_real σ (b i), h_real σ (b j)]
    ring
  have hH_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (H.mulVec v) := by
    intro v hv
    let x : Eplus := ∑ i, v i • b i
    have hx : x ≠ 0 := fun hx0 ↦
      hv (funext fun i ↦ Fintype.linearIndependent_iff.1 b.linearIndependent v hx0 i)
    have h_cast : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
        ∑ σ : InfinitePlace E, (Φ σ (x : E)).re ^ 2 := by
      have h_mul : ((dotProduct v (H.mulVec v) : ℚ) : ℝ) =
          ∑ i, (v i : ℝ) * ∑ j, (B.transpose * B) i j * (v j : ℝ) := by
        simp only [dotProduct, Matrix.mulVec, Rat.cast_sum, Rat.cast_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine sum_congr rfl fun j _ ↦ ?_
        have hij : (H i j : ℝ) = (B.transpose * B) i j := by
          simpa only [Matrix.map_apply, eq_ratCast] using congrFun (congrFun hH_map i) j
        rw [hij]
      have h_sq (σ : InfinitePlace E) :
          (Φ σ (x : E)).re ^ 2 =
            ∑ i, ∑ j, ((v i : ℝ) * (Φ σ (b i : E)).re) * ((v j : ℝ) * (Φ σ (b j : E)).re) := by
        have hre : (Φ σ (x : E)).re = ∑ i, (v i : ℝ) * (Φ σ (b i : E)).re := by
          have hx_coe : (x : E) = ∑ i, (v i : ℚ) • (b i : E) := by simp [x]
          rw [hx_coe, map_sum, Complex.re_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
            Complex.re_ofReal_mul]
        rw [hre, sq, Finset.sum_mul]
        exact sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [h_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
      calc ∑ i, (v i : ℝ) * ∑ j, (∑ σ : InfinitePlace E,
              (Φ σ (b i : E)).re * (Φ σ (b j : E)).re) * (v j : ℝ)
          = ∑ i, ∑ j, ∑ σ : InfinitePlace E,
              ((v i : ℝ) * (Φ σ (b i : E)).re) * ((v j : ℝ) * (Φ σ (b j : E)).re) := by
              refine sum_congr rfl fun i _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_mul, mul_sum]
              refine sum_congr rfl fun σ _ ↦ ?_
              ring
        _ = ∑ i, ∑ σ : InfinitePlace E, ∑ j,
              ((v i : ℝ) * (Φ σ (b i : E)).re) * ((v j : ℝ) * (Φ σ (b j : E)).re) := by
              refine sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ σ : InfinitePlace E, ∑ i, ∑ j,
              ((v i : ℝ) * (Φ σ (b i : E)).re) * ((v j : ℝ) * (Φ σ (b j : E)).re) :=
              Finset.sum_comm
        _ = ∑ σ : InfinitePlace E, (Φ σ (x : E)).re ^ 2 :=
              sum_congr rfl fun σ _ ↦ (h_sq σ).symm
    have h_pos_real : (0 : ℝ) < ∑ σ : InfinitePlace E, (Φ σ (x : E)).re ^ 2 := by
      obtain ⟨σ₀⟩ : Nonempty (InfinitePlace E) := inferInstance
      have hσ₀ : 0 < (Φ σ₀ (x : E)).re ^ 2 := by
        apply sq_pos_of_ne_zero
        intro hre
        apply hx
        have hzero : Φ σ₀ (x : E) = 0 := by rw [← h_coe_re, hre, Complex.ofReal_zero]
        exact Subtype.ext ((Φ σ₀).injective (by simpa using hzero))
      exact Finset.sum_pos' (fun σ _ ↦ sq_nonneg _) ⟨σ₀, mem_univ σ₀, hσ₀⟩
    exact_mod_cast h_cast.symm ▸ h_pos_real
  -- `H` is invertible, so `G = H⁻¹` is symmetric positive definite over `ℚ`, and `B G Bᵀ = 1`.
  have hH_det : H.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    exact (hH_pos v hv).ne' (by simp [hHv])
  let G : Matrix (Fin f) (Fin f) ℚ := H⁻¹
  have hHG : H * G = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.2 hH_det)
  have hGH : G * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det)
  have hG_symm : G.IsSymm := by
    have h1 : G.transpose * H = 1 := by
      have := congrArg Matrix.transpose hHG
      rwa [Matrix.transpose_mul, Matrix.transpose_one, hH_symm.eq] at this
    calc G.transpose = G.transpose * (H * G) := by rw [hHG, Matrix.mul_one]
      _ = (G.transpose * H) * G := by rw [Matrix.mul_assoc]
      _ = G := by rw [h1, Matrix.one_mul]
  have hG_pos : ∀ v : Fin f → ℚ, v ≠ 0 → 0 < dotProduct v (G.mulVec v) := by
    intro v hv
    have hGv : G.mulVec v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg H.mulVec h0
      simpa [Matrix.mulVec_mulVec, hHG] using this)
    have h_eq : dotProduct v (G.mulVec v) = dotProduct (G.mulVec v) (H.mulVec (G.mulVec v)) := by
      rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec, dotProduct_comm]
    rw [h_eq]
    exact hH_pos (G.mulVec v) hGv
  have hBGB : B * G.map (algebraMap ℚ ℝ) * B.transpose = 1 := by
    have hB_left : (G.map (algebraMap ℚ ℝ) * B.transpose) * B = 1 := by
      rw [Matrix.mul_assoc, ← hH_map, ← Matrix.map_mul, hGH,
        Matrix.map_one _ (map_zero _) (map_one _)]
    let e : InfinitePlace E ≃ Fin f := (Fintype.equivFin (InfinitePlace E)).trans (finCongr hf.symm)
    let B' : Matrix (Fin f) (Fin f) ℝ := B.submatrix e.symm id
    let C' : Matrix (Fin f) (Fin f) ℝ := (G.map (algebraMap ℚ ℝ) * B.transpose).submatrix id e.symm
    have hCB' : C' * B' = 1 := by
      ext i j
      have h := congrFun (congrFun hB_left i) j
      simp only [C', B', Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h ⊢
      exact (e.symm.sum_comp (fun x ↦
        (∑ k, G.map (algebraMap ℚ ℝ) i k * B.transpose k x) * B x j)).trans h
    have hBC' : B' * C' = 1 := mul_eq_one_comm.1 hCB'
    ext σ τ
    have h := congrFun (congrFun hBC' (e σ)) (e τ)
    simp only [B', C', Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
      Matrix.one_apply, e.apply_eq_iff_eq] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
    exact h
  -- Diagonalise `G` over `ℚ` and scale into the nonzero ideal `I`.
  obtain ⟨d, u, hd, hG_eq⟩ := exists_rat_posDef_sum_rankOne hG_symm hG_pos
  let w₀ : Fin f → E := fun l ↦ ∑ i, (u l i : ℚ) • (b i : E)
  have h_w₀_frame (σ τ : InfinitePlace E) :
      ∑ l : Fin f, (d l : ℂ) * (Φ σ (w₀ l) * conj (Φ τ (w₀ l))) = if σ = τ then 1 else 0 := by
    have h_entry (l : Fin f) (ρ : InfinitePlace E) :
        Φ ρ (w₀ l) = ((∑ i, (u l i : ℝ) * B ρ i : ℝ) : ℂ) := by
      simp only [w₀, map_sum, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_ratCast, B, Matrix.of_apply, h_coe_re]
    have h_real_sum :
        ∑ l : Fin f, (d l : ℝ) * ((∑ i, (u l i : ℝ) * B σ i) * (∑ j, (u l j : ℝ) * B τ j)) =
            (B * G.map (algebraMap ℚ ℝ) * B.transpose) σ τ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, eq_ratCast]
      calc _ = ∑ l, ∑ i, ∑ j, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) * B σ i * B τ j := by
              refine sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ i, ∑ j, (∑ l, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ)) * B σ i * B τ j := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ j, (∑ i, B σ i * (G i j : ℝ)) * B τ j := by
              rw [Finset.sum_comm]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine sum_congr rfl fun i _ ↦ ?_
              have hij : (G i j : ℝ) = ∑ l, (d l : ℝ) * (u l i : ℝ) * (u l j : ℝ) := by
                have := congrArg (Rat.cast (K := ℝ)) (hG_eq i j)
                simpa [Rat.cast_sum, Rat.cast_mul] using this
              rw [hij]
              ring
    have h_cast := congrArg Complex.ofReal h_real_sum
    rw [hBGB, Matrix.one_apply] at h_cast
    simp only [h_entry, Complex.conj_ofReal]
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h_cast
  -- Clear denominators so each `n l * w₀ l` lies in `I`.
  let N₀ : ℕ := I.absNorm
  have hN₀_pos : 0 < N₀ := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have hN₀_mem : (N₀ : 𝓞 E) ∈ I := I.absNorm_mem
  have h_mult (l : Fin f) :
      ∃ (n : ℕ) (a : 𝓞 E), 0 < n ∧ a ∈ I ∧ (a : E) = (n : E) * w₀ l := by
    obtain ⟨⟨a₁, ha₁_nz⟩, ha₁_int⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors (𝓞 E)) ({w₀ l} : Finset E) id
    obtain ⟨b₁, hb₁⟩ := ha₁_int (w₀ l) (by simp)
    have ha₁_ne : a₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha₁_nz
    have hspan_ne : Ideal.span ({a₁} : Set (𝓞 E)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 ha₁_ne
    let m : ℕ := (Ideal.span ({a₁} : Set (𝓞 E))).absNorm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hspan_ne)
    obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.1 (Ideal.span ({a₁} : Set (𝓞 E))).absNorm_mem
    let a₂ : 𝓞 E := c₁ * b₁
    have ha₂ : (a₂ : E) = (m : E) * w₀ l := by
      have hb₁' : (a₁ : E) * w₀ l = (b₁ : E) := by simpa [Algebra.smul_def] using hb₁.symm
      have hm_coe : (m : E) = (a₁ : E) * (c₁ : E) := by
        simpa [m] using congrArg (algebraMap (𝓞 E) E) hc₁
      rw [hm_coe, mul_comm (a₁ : E) (c₁ : E), mul_assoc, hb₁']
      simp [a₂]
    refine ⟨N₀ * m, (N₀ : 𝓞 E) * a₂, Nat.mul_pos hN₀_pos hm_pos,
      I.mul_mem_right a₂ hN₀_mem, ?_⟩
    simp [ha₂, mul_assoc]
  choose n a hn_pos ha_mem ha_eq using h_mult
  let q : Fin f → ℚ := fun l ↦ d l / ((n l : ℚ) ^ 2)
  have hq_pos (l : Fin f) : 0 < q l :=
    div_pos (hd l) (sq_pos_of_pos (Nat.cast_pos.2 (hn_pos l)))
  let M' : ℕ := ∏ l : Fin f, (q l).den
  have hM'_pos : 0 < M' := Finset.prod_pos fun l _ ↦ (q l).pos
  have h_c_exists (l : Fin f) : ∃ c : ℕ, 0 < c ∧ (c : ℚ) = (M' : ℚ) * q l := by
    have h_dvd : (q l).den ∣ M' := Finset.dvd_prod_of_mem _ (mem_univ l)
    obtain ⟨k, hk⟩ := h_dvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hk] at hM'_pos
      · exact hpos
    have hnum_pos : 0 < (q l).num := Rat.num_pos.2 (hq_pos l)
    have hnum_nat_pos : 0 < (q l).num.toNat := by
      have := Int.toNat_of_nonneg hnum_pos.le
      omega
    refine ⟨k * (q l).num.toNat, Nat.mul_pos hk_pos hnum_nat_pos, ?_⟩
    have hnum_eq : ((q l).num.toNat : ℚ) = (q l).num := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hden_ne : ((q l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q l).den_nz
    calc ((k * (q l).num.toNat : ℕ) : ℚ)
        = (k : ℚ) * (q l).num := by rw [Nat.cast_mul, hnum_eq]
      _ = ((q l).den : ℚ) * (k : ℚ) * ((q l).num / ((q l).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (M' : ℚ) * q l := by rw [← Nat.cast_mul, ← hk, Rat.num_div_den]
  choose c hc_pos hc_eq using h_c_exists
  refine ⟨fun l ↦ (a l : E), c, M', hM'_pos, hc_pos, fun l ↦ ⟨a l, ha_mem l, rfl⟩,
    fun l ↦ h_int (a l), fun σ τ ↦ ?_⟩
  have h_term (l : Fin f) :
      (c l : ℂ) * (Φ σ (a l : E) * conj (Φ τ (a l : E))) =
        (M' : ℂ) * ((d l : ℂ) * (Φ σ (w₀ l) * conj (Φ τ (w₀ l)))) := by
    have hc_c : (c l : ℂ) = (M' : ℂ) * (d l : ℂ) / ((n l : ℂ) ^ 2) := by
      have := congrArg (Rat.cast (K := ℂ)) (hc_eq l)
      simpa [q, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, mul_div_assoc] using this
    rw [ha_eq l, map_mul, map_mul, map_natCast, map_natCast, map_mul, Complex.conj_natCast, hc_c]
    have hn_ne : (n l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hn_pos l).ne'
    field_simp [hn_ne]
  simp_rw [h_term, ← Finset.mul_sum, h_w₀_frame σ τ]
  split_ifs <;> simp

end Families

namespace Parameters

section GeneralParameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase} {s : ℕ}

/-- The least integer `j` with `2 ^ j ≥ q₁`. -/
abbrev ceilLogQ₁ (P : Parameters kBase) (s : ℕ) : ℕ := Nat.clog 2 (P.q₁ s)

/-- `q₁` divides `(β_F (1 - β_F)) ^ j` in `𝓞 (P.E s)` for every totally real base field `kBase`,
where `j = ceilLogQ₁` is the least integer with `2 ^ j ≥ q₁`. -/
lemma q₁_dvd_pow_betaFInE_mul_one_sub :
    (P.q₁ s : 𝓞 (P.E s)) ∣ (P.betaFInE s * (1 - P.betaFInE s)) ^ P.ceilLogQ₁ s := by
  classical
  have h_fac : (P.q₁ s : ℕ) = (P.q₁ s).factorization.prod (fun p e ↦ p ^ e) :=
    (Nat.prod_factorization_pow_eq_self (NeZero.ne (P.q₁ s))).symm
  rw [h_fac, Finsupp.prod, Nat.cast_prod]
  have h_cop : ∀ p ∈ (P.q₁ s).factorization.support, ∀ q ∈ (P.q₁ s).factorization.support, p ≠ q →
      IsCoprime ((p ^ (P.q₁ s).factorization p : ℕ) : 𝓞 (P.E s))
        ((q ^ (P.q₁ s).factorization q : ℕ) : 𝓞 (P.E s)) := by
    intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization (P.q₁ s) ▸ hp)
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization (P.q₁ s) ▸ hq)
    exact (((Nat.coprime_primes hp' hq').2 hpq).pow _ _).cast
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ h_cop p hp q hq hpq) fun p hp ↦ ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization (P.q₁ s) ▸ hp)
  have hp_dvd : p ∣ P.q₁ s := Nat.dvd_of_mem_primeFactors (Nat.support_factorization (P.q₁ s) ▸ hp)
  have hk_le : (P.q₁ s).factorization p ≤ P.ceilLogQ₁ s :=
    (Nat.pow_le_pow_iff_right one_lt_two).1 <|
      calc 2 ^ (P.q₁ s).factorization p ≤ p ^ (P.q₁ s).factorization p :=
            Nat.pow_le_pow_left hp'.two_le _
        _ ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (Nat.ordProj_dvd _ _)
        _ ≤ 2 ^ P.ceilLogQ₁ s := Nat.le_pow_clog one_lt_two _
  rw [Nat.cast_pow]
  exact pow_dvd_pow_of_dvd_of_le (P.dvd_betaFInE_mul_one_sub_of_dvd_q₁ hp' hp_dvd) hk_le

lemma one_lt_q₁ : 1 < P.q₁ s :=
  (Nat.one_lt_two_pow s.succ_ne_zero).trans_le (Nat.le_of_dvd (NeZero.pos _) two_pow_dvd_q₁)

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. -/
def HasUnitLinearForm (P : Parameters kBase) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

/-- The coefficients of the cyclotomic polynomial of order `q₁ = q₀ * towerDeg s` have absolute
value at most `2 ^ q₀`. -/
lemma norm_coeff_cyclotomic_le (j : ℕ) : ‖(cyclotomic (P.q₁ s) ℂ).coeff j‖ ≤ 2 ^ P.q₀ := by
  rw [← expand_towerDeg_cyclotomic, coeff_expand (NeZero.pos _)]
  split_ifs
  · have h_roots : ∀ z ∈ ((cyclotomic P.q₀ ℂ).map (.id ℂ)).roots, ‖z‖ ≤ 1 := fun z hz ↦ by
      rw [map_id, mem_roots (cyclotomic_ne_zero _ _), isRoot_cyclotomic_iff] at hz
      exact (hz.norm'_eq_one (NeZero.ne _)).le
    calc ‖(cyclotomic P.q₀ ℂ).coeff (j / towerDeg s)‖
        ≤ P.q₀.totient.choose (j / towerDeg s) := by
          simpa only [map_id, one_pow, one_mul, natDegree_cyclotomic] using
            coeff_le_of_roots_le (j / towerDeg s) (cyclotomic.monic P.q₀ ℂ)
              (IsAlgClosed.splits _) h_roots
      _ ≤ 2 ^ P.q₀.totient := mod_cast Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ P.q₀ := pow_le_pow_right₀ one_le_two P.q₀.totient_le
  · simp

/-- The least integer `j` with `2 ^ j ≥ q₁` is at most `q₀ + 3 s + 10`. -/
lemma ceilLogQ₁_le : P.ceilLogQ₁ s ≤ P.q₀ + 3 * s + 10 := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
  calc P.q₁ s = P.q₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := rfl
    _ ≤ 2 ^ P.q₀ * (4 ^ (s + 5) * 2 ^ s) := by
        have h_log : 3 ^ (Nat.log 3 s + 5) ≤ 4 ^ (s + 5) :=
          (Nat.pow_le_pow_left (by lia) _).trans
            (Nat.pow_le_pow_right (by lia) (Nat.add_le_add_right (Nat.log_le_self 3 s) 5))
        exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_right _ h_log)
    _ = 2 ^ (P.q₀ + 3 * s + 10) := by
        rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
        ring

/-- For an element `u` of `P.galSubgroup s`, the valuation of `galOfSubgroup u y` at the finite
place `w` is the valuation of `y` at the pullback place `w.comap (galOfSubgroup u)`. -/
lemma valuation_galOfSubgroup (u : P.galSubgroup s) (w : FinPlace (P.E s)) (y : P.E s) :
    w.valuation (P.E s) (P.galOfSubgroup s u y) =
      (w.comap (P.galOfSubgroup s u).toRingHom).valuation (P.E s) y := by
  let g : P.E s →+* P.E s := P.galOfSubgroup s u
  have h_place : w.comap g = w.comap (P.galOfSubgroup s u).toRingHom := rfl
  rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation,
    ← v_locMap_eq_of_surjective g h_place (P.galOfSubgroup s u).surjective, locMap_algebraMap,
    RingHom.coe_coe]

/-- For every totally real base field `kBase`, the lattice `𝔞₀ = E ∩ α Ô` is stable under
`P.galOfSubgroup s u` for every `u` (since `galOfSubgroup s u` preserves `P.offHostDifferent s`
and fixes `P.betaFInE s`). -/
lemma finiteImage_galOfSubgroup_mem (u : P.galSubgroup s) {y : P.E s}
    (hy : finiteImage id y ∈ Ô (P.E s)) :
    finiteImage id (P.galOfSubgroup s u y) ∈ Ô (P.E s) := by
  classical
  refine mem_Ô.2 fun w ↦ ?_
  let g : P.E s →+* P.E s := (P.galOfSubgroup s u).toRingHom
  let w' : FinPlace (P.E s) := FinPlace.comap g w
  let σInt : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) :=
    NumberField.RingOfIntegers.mapRingEquiv (P.galOfSubgroup s u).toRingEquiv
  have hw'_asIdeal : w'.asIdeal = w.asIdeal.comap σInt.toRingHom := by
    ext x
    rfl
  have h_fixed : σInt (P.betaFInE s) = P.betaFInE s :=
    RingOfIntegers.ext ((P.galOfSubgroup s u).commutes P.betaF.val)
  have h_mem_iff : P.betaFInE s ∈ w'.asIdeal ↔ P.betaFInE s ∈ w.asIdeal := by
    rw [hw'_asIdeal, Ideal.mem_comap]
    change σInt (P.betaFInE s) ∈ w.asIdeal ↔ P.betaFInE s ∈ w.asIdeal
    rw [h_fixed]
  have h_mult : multiplicity w'.asIdeal (P.offHostDifferent s) =
      multiplicity w.asIdeal (P.offHostDifferent s) :=
    P.multiplicity_comap_offHostDifferent_eq_of_galOfSubgroup u w
  have hv_alpha : Valued.v ((P.α s).val w') = Valued.v ((P.α s).val w) := by
    rw [P.v_alpha_apply w', P.v_alpha_apply w, h_mem_iff, h_mult]
  have h_inv_eq (v : FinPlace (P.E s)) :
      Valued.v ((P.α s)⁻¹.val v) = (Valued.v ((P.α s).val v))⁻¹ := by
    have h1 : (P.α s).val v * (P.α s)⁻¹.val v = 1 :=
      congrArg (fun x : 𝔸f (P.E s) ↦ x v) (P.α s).mul_inv
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, h1, map_one])
  have h_bound : Valued.v ((P.α s)⁻¹.val w' * algebraMap (P.E s) (LocField w') y) ≤ 1 :=
    mem_Ô.1 hy w'
  change Valued.v ((P.α s)⁻¹.val w * algebraMap (P.E s) (LocField w) (P.galOfSubgroup s u y)) ≤ 1
  rw [map_mul, h_inv_eq w, v_algebraMap_eq_valuation, valuation_galOfSubgroup u w y]
  rw [map_mul, h_inv_eq w', v_algebraMap_eq_valuation, hv_alpha] at h_bound
  exact h_bound

/-- The orbit of `y`: the family `ζ ^ i * galOfSubgroup u y`, indexed by `Fin q₁ × galSubgroup`. -/
noncomputable def orbit (y : P.E s) (x : Fin (P.q₁ s) × P.galSubgroup s) : P.E s :=
  P.ζ s ^ x.1.val * P.galOfSubgroup s x.2 y

/-- The quotient of the cyclotomic polynomial of order `q₁` by `X - ζ`, over the integers of `E`. -/
noncomputable def cyclotomicQuotient (P : Parameters kBase) (s : ℕ) : (𝓞 (P.E s))[X] :=
  cyclotomic (P.q₁ s) (𝓞 (P.E s)) /ₘ (X - C (P.zetaInt s))

/-- The vector `e i`: the `i`-th coefficient of `cyclotomicQuotient`, divided by the value
`relDifferentGen` at `ζ` of the derivative of the cyclotomic polynomial and multiplied by
`conj β_F ^ j`, where `β_F = betaFInE` and `j = ceilLogQ₁`. -/
noncomputable def dualVector (P : Parameters kBase) (s i : ℕ) : P.E s :=
  star (P.betaFInE s : P.E s) ^ P.ceilLogQ₁ s * (P.cyclotomicQuotient s).coeff i /
    P.relDifferentGen s

/-- `X - ζ`, with `ζ = P.zetaInt s` the primitive root of unity of order `q₁` in `𝓞 E`, times
`cyclotomicQuotient` is the cyclotomic polynomial of order `q₁`. -/
lemma X_sub_C_mul_cyclotomicQuotient :
    (X - C (P.zetaInt s)) * P.cyclotomicQuotient s = cyclotomic (P.q₁ s) (𝓞 (P.E s)) :=
  mul_divByMonic_eq_iff_isRoot.2 (isPrimitiveRoot_zetaInt.isRoot_cyclotomic (NeZero.pos _))

lemma natDegree_cyclotomicQuotient :
    (P.cyclotomicQuotient s).natDegree = (P.q₁ s).totient - 1 := by
  simp [cyclotomicQuotient, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_cyclotomic]

lemma monic_cyclotomicQuotient : (P.cyclotomicQuotient s).Monic := by
  refine (monic_X_sub_C (P.zetaInt s)).of_mul_monic_left ?_
  simpa [X_sub_C_mul_cyclotomicQuotient] using cyclotomic.monic (P.q₁ s) (𝓞 (P.E s))

/-- For every totally real base field `kBase`, `P.dualVector s i` lies in `𝔞₀ = E ∩ α Ô` (since
`span {P.relDifferentGen s} ∣ P.offHostDifferent s`). -/
lemma finiteImage_dualVector_mem (i : ℕ) : finiteImage id (P.dualVector s i) ∈ Ô (P.E s) := by
  classical
  refine mem_Ô.2 fun w ↦ ?_
  set j : ℕ := P.ceilLogQ₁ s
  set a : 𝓞 (P.E s) := (P.cyclotomicQuotient s).coeff i
  have h_inv_eq : Valued.v ((P.α s)⁻¹.val w) = (Valued.v ((P.α s).val w))⁻¹ := by
    have h1 : (P.α s).val w * (P.α s)⁻¹.val w = 1 :=
      congrArg (fun x : 𝔸f (P.E s) ↦ x w) (P.α s).mul_inv
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, h1, map_one])
  change Valued.v ((P.α s)⁻¹.val w * algebraMap (P.E s) (LocField w) (P.dualVector s i)) ≤ 1
  rw [map_mul, h_inv_eq, P.v_alpha_apply w, v_algebraMap_eq_valuation]
  split_ifs with hw
  · -- At places dividing `β = betaFInE`, `(relDifferentGen) ∣ P.offHostDifferent s` so
    -- `α⁻¹` clears the denominator `relDifferentGen` of `dualVector`.
    have h_dvd : Ideal.span {P.relDifferentGen s} ∣ P.offHostDifferent s :=
      P.span_relDifferentGen_dvd_offHostDifferent
    have h_ne : P.relDifferentGen s ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.1 (P.relDifferentGen_ne_zero s)
    have hfin₁ : FiniteMultiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) :=
      FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 h_ne)
    have hfin₂ : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
      FiniteMultiplicity.of_prime_left w.prime P.offHostDifferent_ne_bot
    have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
    rw [hfin₁.emultiplicity_eq_multiplicity, hfin₂.emultiplicity_eq_multiplicity] at h_em
    have h_mult_le : multiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) ≤
        multiplicity w.asIdeal (P.offHostDifferent s) := Nat.cast_le.1 h_em
    have h_inv_le : (WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ))⁻¹ ≤
        w.valuation (P.E s) (P.relDifferentGen s : P.E s) := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        w.intValuation_eq_exp_neg_multiplicity h_ne,
        ← WithZero.exp_neg, WithZero.exp_le_exp]
      omega
    have h_clear :
        P.relDifferentGen s * P.dualVector s i = (star (P.betaFInE s) ^ j * a : 𝓞 (P.E s)) := by
      rw [dualVector, mul_div_cancel₀ _ (P.relDifferentGen_ne_zero s), ← coe_star_ringOfIntegers]
      norm_cast
    calc (WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ))⁻¹ *
            w.valuation (P.E s) (P.dualVector s i)
        ≤ w.valuation (P.E s) (P.relDifferentGen s : P.E s) *
            w.valuation (P.E s) (P.dualVector s i) := by gcongr
      _ = w.valuation (P.E s) (P.relDifferentGen s * P.dualVector s i) := (map_mul _ _ _).symm
      _ ≤ 1 := by rw [h_clear]; exact w.valuation_le_one _
  · -- Elsewhere `β_F` is a unit, and `relDifferentGen` divides `q₁`, which divides `(β_F conj β_F) ^ j`.
    rw [inv_one, one_mul]
    obtain ⟨b, hb⟩ : P.relDifferentGen s ∣ P.betaFInE s ^ j * star (P.betaFInE s) ^ j := by
      rw [← mul_pow, star_betaFInE]
      exact relDifferentGen_dvd_q₁.trans q₁_dvd_pow_betaFInE_mul_one_sub
    have h_clear : (P.betaFInE s : P.E s) ^ j * P.dualVector s i = (b * a : 𝓞 (P.E s)) := by
      rw [dualVector, ← mul_div_assoc, div_eq_iff (P.relDifferentGen_ne_zero s)]
      exact_mod_cast (by linear_combination a * hb :
        P.betaFInE s ^ j * (star (P.betaFInE s) ^ j * a) = b * a * P.relDifferentGen s)
    have h_unit : w.valuation (P.E s) (P.betaFInE s : P.E s) = 1 :=
      w.valuation_eq_one_iff_notMem.2 hw
    simpa [h_unit] using (congrArg (w.valuation (P.E s)) h_clear).trans_le
      (w.valuation_le_one (b * a))

/-- Let `φ` be a `p`-adic embedding of `E` whose prime `placeOfEmb φ` contains `β_F` (`betaFInE`).
Then `φ(ζ e (f - 1))` has the absolute value of `1 / φ(P'(ζ))`. Here `f` is the totient of `q₁`,
and `P'(ζ) = relDifferentGen` is the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial. -/
lemma norm_map_zeta_mul_dualVector {p : ℕ} [Fact p.Prime] {φ : P.E s →+* ℂ_[p]}
    (hβ : P.betaFInE s ∈ (placeOfEmb φ).asIdeal) :
    ‖φ (P.ζ s * P.dualVector s ((P.q₁ s).totient - 1))‖ = 1 / ‖φ (P.relDifferentGen s)‖ := by
  have h_notMem : star (P.betaFInE s) ∉ (placeOfEmb φ).asIdeal := fun h_mem ↦
    (placeOfEmb φ).isPrime.one_notMem (by simpa [star_betaFInE] using add_mem h_mem hβ)
  have h_conj : ‖φ (star (P.betaFInE s : P.E s))‖ = 1 :=
    (norm_ringOfIntegers_le φ _).eq_of_not_lt (mt (mem_placeOfEmb φ _).2 h_notMem)
  have h_zeta : ‖φ (P.ζ s)‖ = 1 :=
    ((isPrimitiveRoot_zeta.map_of_injective φ.injective).isOfFinOrder (NeZero.ne _)).norm_eq_one
  rw [dualVector, ← natDegree_cyclotomicQuotient, monic_cyclotomicQuotient.coeff_natDegree]
  simp [h_conj, h_zeta]

/-- The coefficients of `cyclotomicQuotient`, the quotient of the cyclotomic polynomial of order
`q₁` by `X - ζ`, have absolute value at most `q₁ 2 ^ q₀` under the embedding `Φ τ : E → ℂ` chosen at
any infinite place `τ`. -/
lemma norm_phi_coeff_cyclotomicQuotient_le (τ : P.Φ s) (i : ℕ) :
    ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ ≤ P.q₁ s * 2 ^ P.q₀ := by
  let φ : 𝓞 (P.E s) →+* ℂ := (Φ τ).comp (algebraMap (𝓞 (P.E s)) (P.E s))
  have h_zeta : ‖φ (P.zetaInt s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ τ).injective).norm'_eq_one (NeZero.ne _)
  calc ‖φ ((P.cyclotomicQuotient s).coeff i)‖
      = ‖∑ j ∈ Icc (i + 1) (P.q₁ s).totient,
          φ (P.zetaInt s) ^ (j - (i + 1)) * (cyclotomic (P.q₁ s) ℂ).coeff j‖ := by
        simp only [cyclotomicQuotient, coeff_divByMonic_X_sub_C, natDegree_cyclotomic, map_sum,
          map_mul, map_pow, ← coeff_map, map_cyclotomic]
    _ ≤ ∑ j ∈ Icc (i + 1) (P.q₁ s).totient, (2 : ℝ) ^ P.q₀ :=
        norm_sum_le_of_le _ fun j _ ↦ by simpa [h_zeta] using norm_coeff_cyclotomic_le j
    _ ≤ P.q₁ s * 2 ^ P.q₀ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        gcongr
        exact (Nat.sub_le_of_le_add (by lia)).trans (P.q₁ s).totient_le

/-- Whenever `kBase ∩ ℚ^ab = ℚ` (`Module.finrank ℚ (abelianSubfield kBase) = 1`, holding for `ℚ`
and every totally real field linearly disjoint from `ℚ^ab`, e.g. `S₃`-cubics), every unit in
`(ZMod (P.q₁ s))ˣ` lies in `P.galSubgroup s`. -/
lemma mem_galSubgroup_of_finrank_abelianSubfield_eq_one
    (h_ab : Module.finrank ℚ (abelianSubfield kBase) = 1) (u : (ZMod (P.q₁ s))ˣ) :
    u ∈ P.galSubgroup s := by
  classical
  have h_card : Fintype.card (P.galSubgroup s) = (P.q₁ s).totient := by
    have h1 := P.card_galSubgroup_mul_finrank s
    rw [h_ab, mul_one] at h1
    exact h1
  have h_fin : Nat.card (P.galSubgroup s) = Nat.card (ZMod (P.q₁ s))ˣ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h_card, ZMod.card_units_eq_totient]
  have h_eq : P.galSubgroup s = ⊤ := Subgroup.eq_top_of_card_eq _ h_fin
  rw [h_eq]; trivial

/-- Euler's formula over `P.F`: whenever `kBase ∩ ℚ^ab = ℚ`
(`Module.finrank ℚ (abelianSubfield kBase) = 1`), the elements `b i / P'(ζ)` (`b i` the
coefficients of `cyclotomicQuotient`, `P'(ζ) = relDifferentGen`) form the basis of `P.E s / P.F`
dual to the powers `ζ ^ k` for the trace form. -/
lemma trace_coeff_cyclotomicQuotient_div_mul_pow
    (h_ab : Module.finrank ℚ (abelianSubfield kBase) = 1) (i k : Fin (P.q₁ s).totient) :
    Algebra.trace P.F (P.E s)
        ((P.cyclotomicQuotient s).coeff i / P.relDifferentGen s * P.ζ s ^ k.val) =
      if k = i then 1 else 0 := by
  classical
  have h_E : Module.finrank P.F (P.E s) = (P.q₁ s).totient := by
    have h1 := P.card_galSubgroup_mul_finrank s
    rw [h_ab, mul_one] at h1
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (P.galOfSubgroup s).toEquiv,
      Nat.card_eq_fintype_card]
    exact h1
  have h_gen_F : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta
  let pb : PowerBasis P.F (P.E s) :=
    (Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (P.ζ s))).map
      ((Subalgebra.equivOfEq _ _ h_gen_F).trans Subalgebra.topEquiv)
  have h_gen : pb.gen = P.ζ s := by simp [pb]
  have h_minpoly : minpoly P.F pb.gen = cyclotomic (P.q₁ s) P.F := by
    have h_dvd : minpoly P.F (P.ζ s) ∣ cyclotomic (P.q₁ s) P.F :=
      minpoly.dvd P.F (P.ζ s) (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, map_cyclotomic]
        exact isPrimitiveRoot_zeta.isRoot_cyclotomic (NeZero.pos _))
    have h_deg : (minpoly P.F (P.ζ s)).natDegree = (P.q₁ s).totient := by
      rw [← h_gen, pb.natDegree_minpoly, ← pb.finrank, h_E]
    rw [h_gen]
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (cyclotomic.monic (P.q₁ s) P.F)
      (Polynomial.associated_of_dvd_of_natDegree_le h_dvd (cyclotomic.monic (P.q₁ s) P.F).ne_zero
        (by rw [natDegree_cyclotomic, h_deg]))
  have h_dim : (P.q₁ s).totient = pb.dim := by
    rw [← pb.natDegree_minpoly, h_minpoly, natDegree_cyclotomic]
  have h_quotient : minpolyDiv P.F pb.gen =
      (P.cyclotomicQuotient s).map (algebraMap (𝓞 (P.E s)) (P.E s)) := by
    rw [minpolyDiv, h_minpoly, cyclotomicQuotient, map_divByMonic _ (monic_X_sub_C _)]
    simp [h_gen]
  have h_deriv : aeval pb.gen (derivative (minpoly P.F pb.gen)) = P.relDifferentGen s := by
    rw [h_minpoly, aeval_def, eval₂_eq_eval_map, ← derivative_map]
    simp [h_gen, relDifferentGen, ← eval_map_apply, ← derivative_map]
  have h_dual : pb.basis.traceDual (i.cast h_dim) =
      (P.cyclotomicQuotient s).coeff i / P.relDifferentGen s := by
    simp [Module.Basis.traceDual_powerBasis_eq, h_quotient, h_deriv]
  simpa [h_dual, h_gen] using pb.basis.trace_traceDual_mul (i.cast h_dim) (k.cast h_dim)

/-- For every totally real `kBase`, if `P'(ζ) = relDifferentGen` has absolute value at least 1
under `Φ τ`, then `|τ(e i)| ≤ |τ(β_F)| ^ j * (q₁ * 2 ^ q₀)`. -/
lemma norm_phi_dualVector_le {τ : P.Φ s} (h_different : 1 ≤ ‖Φ τ (P.relDifferentGen s : P.E s)‖)
    (i : ℕ) :
    ‖Φ τ (P.dualVector s i)‖ ≤
      ‖Φ τ (P.betaFInE s : P.E s)‖ ^ P.ceilLogQ₁ s * (P.q₁ s * 2 ^ P.q₀) := by
  calc ‖Φ τ (P.dualVector s i)‖
      = ‖Φ τ (P.betaFInE s : P.E s)‖ ^ P.ceilLogQ₁ s *
          ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ /
          ‖Φ τ (P.relDifferentGen s : P.E s)‖ := by
        simp only [dualVector, map_div₀, map_mul, map_pow, map_star_complex, norm_div, norm_mul,
          norm_pow, norm_star]
    _ ≤ ‖Φ τ (P.betaFInE s : P.E s)‖ ^ P.ceilLogQ₁ s *
          ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ :=
        div_le_self (by positivity) h_different
    _ ≤ ‖Φ τ (P.betaFInE s : P.E s)‖ ^ P.ceilLogQ₁ s * (P.q₁ s * 2 ^ P.q₀) := by
        grw [norm_phi_coeff_cyclotomicQuotient_le]

end GeneralParameters

section RatParameters

open scoped Classical

variable {P : Parameters ℚ} {s : ℕ}

/-- At `k = ℚ`, every embedding `Φ τ` of the CM type maps `betaFInE` to `quadGen d`. -/
private lemma phi_betaFInE_eq_quadGen (τ : P.Φ s) : Φ τ (P.betaFInE s : P.E s) = quadGen P.d :=
  P.phi_betaFInE_rat τ

/-- Take `y` in the lattice `𝔞₀ = E ∩ α Ô` at `k = ℚ`. Then the sum of `‖Φ τ y‖ ^ 2` over the
infinite places `τ` of `E` is a natural number. -/
lemma exists_natCast_eq_sum_norm_sq {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∃ ν : ℕ, (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by
  have h_tr : (Algebra.trace ℚ (P.E s) (y * star y) : ℝ) =
      2 * ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by
    rw [trace_eq_sum_Φ, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h_real : ((Algebra.trace ℚ (P.E s) (y * star y) / 2 : ℚ) : ℝ) =
      ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by
    push_cast; linarith
  have h_sum_eq : ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ y) =
      ((Algebra.trace ℚ (P.E s) (y * star y) / 2 : ℚ) : ℂ) := by
    rw [← Complex.ofReal_ratCast, h_real, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]
  obtain ⟨c, hc⟩ := exists_integers_eq_discr_mul_trace_mul_star hy hy
  rw [NumberField.discr_rat] at hc
  have h_val : ((c : P.F) : ℂ) = ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ y) := by
    rw [show (c : P.F) = Algebra.trace P.F (P.E s) (y * star y) by simpa using hc]
    simpa [map_star_complex] using coe_trace_eq_sum (y * star y)
  have h_int_c : IsIntegral ℤ ((Algebra.trace ℚ (P.E s) (y * star y) / 2 : ℚ) : ℂ) := by
    rw [← h_sum_eq, ← h_val]
    exact c.2.map P.F.val.toRingHom.toIntAlgHom
  have h_int_q : IsIntegral ℤ (Algebra.trace ℚ (P.E s) (y * star y) / 2 : ℚ) :=
    (isIntegral_algebraMap_iff (B := ℂ)).1 (by simpa using h_int_c)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h_int_q
  have hn_real : (n : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by
    simpa [← hn] using h_real
  have hn_nonneg : (0 : ℝ) ≤ n := (sum_nonneg fun τ _ ↦ sq_nonneg _).trans_eq hn_real.symm
  lift n to ℕ using mod_cast hn_nonneg
  exact ⟨n, mod_cast hn_real⟩

lemma isCoprime_of_pow_add_conj_pow_eq {t : ℤ} {j : ℕ} (hj : j ≠ 0)
    (ht : quadGen P.d ^ j + conj (quadGen P.d) ^ j = t) : IsCoprime t (P.q₁ s) := by
  refine Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_dvd fun p hp hpt hpq₁ ↦ ?_)
  have h1_sub : 1 - quadGen P.d = conj (quadGen P.d) := by
    have : quadGen P.d + conj (quadGen P.d) = 1 := by
      simp only [quadGen, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      ring
    linear_combination -this
  have ht_int : P.betaFInE s ^ j + (1 - P.betaFInE s) ^ j = t := by
    apply RingOfIntegers.ext
    apply (Φ (P.basePlaceE s)).injective
    simpa [phi_betaFInE_eq_quadGen, h1_sub] using ht
  obtain ⟨𝔭, h𝔭, hp𝔭⟩ : ∃ 𝔭 : Ideal (𝓞 (P.E s)), 𝔭.IsMaximal ∧ algebraMap ℤ (𝓞 (P.E s)) p ∈ 𝔭 := by
    refine exists_max_ideal_of_mem_nonunits ?_
    rw [mem_nonunits_iff, isUnit_map_iff, Int.isUnit_iff_natAbs_eq]
    exact hp.ne_one
  have h_prod : P.betaFInE s * (1 - P.betaFInE s) ∈ 𝔭 :=
    𝔭.mem_of_dvd (P.dvd_betaFInE_mul_one_sub_of_dvd_q₁ hp hpq₁) (by simpa using hp𝔭)
  have h_one : Ideal.Quotient.mk 𝔭 t = 1 := by
    rw [← ht_int]
    rcases h𝔭.isPrime.mem_or_mem h_prod with h_mem | h_mem
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 h_mem, hj]
    · simp [← Ideal.Quotient.eq.2 h_mem, hj]
  have h_dvd : (p : 𝓞 (P.E s)) ∣ t := mod_cast Int.cast_dvd_cast _ _ (Int.natCast_dvd.2 hpt)
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (𝔭.mem_of_dvd h_dvd (by simpa using hp𝔭))] at h_one

lemma exists_pow_add_conj_pow_eq_intCast (j : ℕ) :
    ∃ t : ℤ, quadGen P.d ^ j + conj (quadGen P.d) ^ j = t := by
  have h_sum : quadGen P.d + conj (quadGen P.d) = 1 := by
    simp only [quadGen, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  have h_mul : quadGen P.d * conj (quadGen P.d) = (((P.d + 1) / 4 : ℕ) : ℂ) := by
    have h4 : 4 ∣ P.d + 1 := by have := P.instPrimeSevenModEightRat.mod_eight; omega
    have h_cast : (((P.d + 1) / 4 : ℕ) : ℂ) = ((P.d : ℂ) + 1) / 4 := by
      rw [Nat.cast_div h4 (by norm_num)]; push_cast; rfl
    rw [h_cast]
    simp only [quadGen, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    have hsq : (Real.sqrt P.d : ℂ) ^ 2 = P.d := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg P.d)
    ring_nf
    rw [Complex.I_sq, hsq]
    ring
  suffices ∀ n : ℕ, ∃ t₀ t₁ : ℤ,
      quadGen P.d ^ n + conj (quadGen P.d) ^ n = t₀ ∧
      quadGen P.d ^ (n + 1) + conj (quadGen P.d) ^ (n + 1) = t₁ from
    let ⟨t, _, ht, _⟩ := this j; ⟨t, ht⟩
  intro n; induction n with
  | zero => exact ⟨2, 1, by norm_num, by simpa using h_sum⟩
  | succ n ih =>
    obtain ⟨t₀, t₁, h0, h1⟩ := ih
    let m_d : ℤ := ((P.d + 1) / 4 : ℕ)
    refine ⟨t₁, t₁ - m_d * t₀, h1, ?_⟩
    have h_step : quadGen P.d ^ (n + 2) + conj (quadGen P.d) ^ (n + 2) =
        (quadGen P.d + conj (quadGen P.d)) * (quadGen P.d ^ (n + 1) + conj (quadGen P.d) ^ (n + 1)) -
          (quadGen P.d * conj (quadGen P.d)) * (quadGen P.d ^ n + conj (quadGen P.d) ^ n) := by ring
    rw [h_step, h_sum, h_mul, h1, h0]
    simp only [m_d, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring

/-- The number `β = quadGen d = (1 + √-d) / 2` has absolute value at most `d`. -/
lemma norm_quadGen_le : ‖quadGen P.d‖ ≤ P.d := by
  have h_one : (1 : ℝ) ≤ P.d := by exact_mod_cast Nat.one_le_of_lt P.sixty_four_lt_d
  have h_sqrt : √(P.d : ℝ) ≤ P.d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc ‖quadGen P.d‖ ≤ |(quadGen P.d).re| + |(quadGen P.d).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ P.d := by
      suffices 2⁻¹ + √(P.d : ℝ) / 2 ≤ P.d by
        simpa [quadGen, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith

/-- Special to `ℚ`: the complex number `q₁ (1 + ∑ (e i)† (e i)) + β ^ j + conj β ^ j`. Here `e i`
is `dualVector`, for `i` below `φ(q₁)`, `y† y = ∑ |τ(y)| ^ 2` is a sum over the CM type,
`β = (1 + √-d) / 2` is `quadGen` and `j` is `ceilLogQ₁`. -/
noncomputable def dualResolutionFactor (P : Parameters ℚ) (s : ℕ) : ℂ :=
  P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 : ℝ) +
    (quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s)

/-- Special to `ℚ`: for every prime `p`, one of the vectors `y = 1` and
`y = ζ * dualVector (φ(q₁) - 1)` has `HasUnitLinearForm`. -/
lemma exists_hasUnitLinearForm (P : Parameters ℚ) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ y : P.E s, (y = 1 ∨ y = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1)) ∧
      P.HasUnitLinearForm s p y := by
  classical
  have hp_discr : ¬p ∣ (NumberField.discr ℚ).natAbs := fun h ↦
    (Fact.out : p.Prime).not_dvd_one (by simpa using h)
  have h_emb (τ : P.Φ s) (y : P.E s) : weightEmbedding ιₚ τ y = ιₚ (conj (Φ τ y)) :=
    congrArg ιₚ (map_star_complex _ y)
  have h_place (τ : P.Φ s) : P.betaFInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal ↔
      ‖ιₚ (conj (quadGen P.d))‖ < 1 := by
    rw [mem_placeOfEmb, h_emb, phi_betaFInE_eq_quadGen]
  rcases le_or_gt 1 ‖ιₚ (conj (quadGen P.d))‖ with hβ | hβ
  · refine ⟨1, .inl rfl, fun τ ↦ ?_⟩
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = 1 := by
      rw [P.norm_iota_periodFactor τ,
        norm_adeleExtension_alpha_of_not_dvd_discr hp_discr τ,
        ite_eq_right (mt (h_place τ).1 hβ.not_gt), inv_one]
    rw [map_one, map_one, mul_one, h_factor]
  · refine ⟨P.ζ s * P.dualVector s ((P.q₁ s).totient - 1), .inr rfl, fun τ ↦ ?_⟩
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
    have hβ_mem : P.betaFInE s ∈ (placeOfEmb φ).asIdeal := (h_place τ).2 hβ
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = ‖φ (P.relDifferentGen s)‖ := by
      rw [P.norm_iota_periodFactor τ,
        norm_adeleExtension_alpha_of_not_dvd_discr hp_discr τ, ite_eq_left hβ_mem, inv_inv]
    rw [map_mul, norm_mul, ← h_emb, h_factor, norm_map_zeta_mul_dualVector hβ_mem,
      mul_one_div_cancel (by simp)]

/-- For `k = ℚ`, the action `u ↦ u • τ` of `P.galSubgroup s` on `P.Φ s` is bijective. -/
private lemma smul_bijective_rat (τ : P.Φ s) :
    Function.Bijective (fun u : P.galSubgroup s ↦ u • τ) := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
  · have h := congrArg (P.placeCoord s) huv
    rw [P.placeCoord_smul s, P.placeCoord_smul s] at h
    exact Subtype.ext (mul_right_cancel h)
  · refine ⟨⟨P.placeCoord s w * (P.placeCoord s τ)⁻¹,
      mem_galSubgroup_of_finrank_abelianSubfield_eq_one finrank_rat_abelianSubfield_rat _⟩, ?_⟩
    apply P.placeRow_placeCoord_injective s
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change P.placeCoord s _ = P.placeCoord s w
    rw [P.placeCoord_smul s]
    simp

/-- Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, and let `ν` be `∑ τ, |τ(y)| ^ 2`. Then the vectors
`w = ζ ^ i * ρ(y)` with `i < q₁` and `ρ ∈ P.galSubgroup s` form a tight frame of length `q₁ ν`
(at `k = ℚ`, where `P.galSubgroup s` acts transitively on `P.Φ s`). -/
lemma isTightFrame_orbit {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) {ν : ℕ}
    (hν : (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2) :
    IsTightFrame (orbit y) 1 (P.q₁ s * ν) := by
  classical
  refine ⟨fun ⟨i, ρ⟩ ↦ ?_, fun σ τ ↦ ?_⟩
  · change finiteImage id ((P.zetaInt s ^ i.val : 𝓞 (P.E s)) * P.galOfSubgroup s ρ y) ∈ Ô (P.E s)
    exact finiteImage_mul_mem _ (finiteImage_galOfSubgroup_mem ρ hy)
  obtain ⟨-, h_pow⟩ : IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) 1 (P.q₁ s) :=
    isTightFrame_pow isPrimitiveRoot_zeta
  have h_split : ∑ x, Φ σ (orbit y x) * conj (Φ τ (orbit y x)) =
      (if σ = τ then (P.q₁ s : ℂ) else 0) *
        ∑ ρ : P.galSubgroup s, Φ (ρ • σ) y * conj (Φ (ρ • τ) y) := by
    rw [← h_pow σ τ, sum_mul_sum, Fintype.sum_prod_type]
    simp only [orbit, map_mul, ← P.phi_smul s, Pi.one_apply, Nat.cast_one, one_mul,
      mul_mul_mul_comm]
  have h_diag : ∑ ρ : P.galSubgroup s, Φ (ρ • τ) y * conj (Φ (ρ • τ) y) = ν :=
    calc ∑ ρ : P.galSubgroup s, Φ (ρ • τ) y * conj (Φ (ρ • τ) y)
        = ∑ ρ : P.Φ s, Φ ρ y * conj (Φ ρ y) :=
          (Equiv.ofBijective _ (smul_bijective_rat τ)).sum_comp fun ρ ↦ Φ ρ y * conj (Φ ρ y)
      _ = ν := mod_cast (sum_mul_conj_eq_ofReal_iff univ (fun ρ ↦ Φ ρ y) ν).2 hν
  simp only [Pi.one_apply, Nat.cast_one, one_mul, h_split]
  split_ifs with h
  · rw [h, h_diag, Nat.cast_mul (P.q₁ s)]
  · rw [zero_mul]

/-- The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/F` dual to the powers of
`ζ` under the trace. For `σ`, `τ` in `P.Φ s`, the infinite places of `E`, the sum of
`σ(e i) * conj τ(ζ ^ (-i))` over `i < φ(q₁)` is `conj β ^ j` for `σ = τ` and `0` otherwise. -/
lemma sum_dualVector_mul_conj (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ (P.dualVector s i) * conj (Φ τ ((P.ζ s)⁻¹ ^ i.val)) =
      if σ = τ then conj (quadGen P.d) ^ P.ceilLogQ₁ s else 0 := by
  let A : Matrix (Fin (P.q₁ s).totient) (P.Φ s) ℂ :=
    .of fun i ρ ↦ Φ ρ ((P.cyclotomicQuotient s).coeff i / P.relDifferentGen s : P.E s)
  let B : Matrix (P.Φ s) (Fin (P.q₁ s).totient) ℂ := .of fun ρ k ↦ Φ ρ (P.ζ s ^ k.val)
  have h_dual : A * B = 1 := by
    ext i k
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, ← map_mul,
      ← coe_trace_eq_sum_of_cmType (K := P.F) (P.phi_algebraMap_F_rat (s := s)),
      trace_coeff_cyclotomicQuotient_div_mul_pow finrank_rat_abelianSubfield_rat,
      Matrix.one_apply, eq_comm (a := i)]
    split_ifs <;> simp
  have h_card : Fintype.card (Fin (P.q₁ s).totient) = Fintype.card (P.Φ s) := by
    rw [Fintype.card_fin, P.totient_q₁_eq, ← Core.numInfPlaces, P.numInfPlaces_E s,
      finrank_abelianSubfield_rat, one_mul, mul_comm]
  have h_swap : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ h_card).1 h_dual
  calc ∑ i : Fin (P.q₁ s).totient, Φ σ (P.dualVector s i) * conj (Φ τ ((P.ζ s)⁻¹ ^ i.val))
      = conj (quadGen P.d) ^ P.ceilLogQ₁ s * (B * A) τ σ := by
        simp only [A, B, Matrix.mul_apply, mul_sum, Matrix.of_apply, dualVector, ← star_zeta,
          map_mul, map_div₀, map_pow, map_star_complex, phi_betaFInE_eq_quadGen, starRingEnd_apply,
          star_star]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by simp [h_swap, Matrix.one_apply, eq_comm]

/-- The conjugate transpose of `sum_dualVector_mul_conj`. For the vectors `e i = dualVector i`, the
sum of `σ(ζ ^ (-i)) * conj τ(e i)` over `i < φ(q₁)` is `β ^ j` for `σ = τ` and `0` otherwise. -/
lemma sum_mul_conj_dualVector (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ ((P.ζ s)⁻¹ ^ i.val) * conj (Φ τ (P.dualVector s i)) =
      if σ = τ then quadGen P.d ^ P.ceilLogQ₁ s else 0 := by
  simpa [mul_comm, apply_ite conj, eq_comm (a := τ)] using
    congrArg conj (sum_dualVector_mul_conj τ σ)

/-- Let the natural number `ν i` be the sum of `|τ(e i)| ^ 2` over the CM type, where `e i` is
`dualVector` and `i < φ(q₁)`. The powers of `ζ⁻¹` together with the orbits `ζ ^ k * τ(e i)` of the
`e i` are a tight frame in the lattice `𝔞₀` of length `q₁ (1 + ∑ ν i)`. -/
lemma isTightFrame_sumElim_inv_pow_orbit {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2) :
    IsTightFrame
      (Sum.elim (fun i : Fin (P.q₁ s) ↦ (P.ζ s)⁻¹ ^ i.val)
        fun x : Fin (P.q₁ s).totient × Fin (P.q₁ s) × P.galSubgroup s ↦
          orbit (P.dualVector s x.1) x.2)
      1 (P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i)) := by
  have h_orbit (i : Fin (P.q₁ s).totient) :
      IsTightFrame (orbit (P.dualVector s i)) 1 (P.q₁ s * ν i) :=
    isTightFrame_orbit (finiteImage_dualVector_mem i.val) (hν i)
  simpa only [Sum.elim_one_one, ← mul_sum, mul_one_add] using
    (isTightFrame_pow isPrimitiveRoot_zeta.inv).sumElim (.join_family h_orbit)

lemma exists_isTightFrame_factor_eq_add {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2)
    {t : ℤ} (ht : quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s = t) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℤ) = P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i : ℕ) + t ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by
  classical
  let I : Type := Fin (P.q₁ s) ⊕ Fin (P.q₁ s).totient × Fin (P.q₁ s) × P.galSubgroup s
  let v : I → P.E s := Sum.elim (fun i : Fin (P.q₁ s) ↦ (P.ζ s)⁻¹ ^ i.val)
    fun (i, x) ↦ orbit (P.dualVector s i) x
  have hv : IsTightFrame v 1 (P.q₁ s * (1 + ∑ i, ν i)) := isTightFrame_sumElim_inv_pow_orbit hν
  let pair : Fin (P.q₁ s).totient ⊕ Fin (P.q₁ s).totient ↪ I :=
    (Fin.castLEEmb (P.q₁ s).totient_le).sumMap (Function.Embedding.sectL _ (0, 1))
  have h_left (i : Fin (P.q₁ s).totient) : v (pair (.inl i)) = (P.ζ s)⁻¹ ^ i.val := rfl
  have h_right (i : Fin (P.q₁ s).totient) : v (pair (.inr i)) = P.dualVector s i := by
    simp [v, pair, orbit, I]
  obtain ⟨h, h_length, h_frame⟩ : ∃ h : ℕ, (h : ℤ) = (P.q₁ s * (1 + ∑ i, ν i) : ℕ) + t ∧
      IsTightFrame (Sum.elim (fun i : ↥(univ.map pair)ᶜ ↦ v i)
        fun j : Fin (P.q₁ s).totient ↦ v (pair (.inl j)) + v (pair (.inr j))) 1 h :=
    hv.replace_pairs pair fun σ τ ↦ by
      simp only [h_left, h_right, sum_dualVector_mul_conj, sum_mul_conj_dualVector, ← ht]
      split_ifs <;> simp
  have hf : (P.q₁ s).totient - 1 < (P.q₁ s).totient :=
    Nat.sub_one_lt (Nat.totient_pos.2 (NeZero.pos _)).ne'
  let i₀ : I := .inr (⟨(P.q₁ s).totient - 1, hf⟩, ⟨1, one_lt_q₁⟩, 1)
  have hi₀_mem : i₀ ∈ (univ.map pair)ᶜ := by simp [pair, i₀, I, Fin.ext_iff]
  have hi₀ : v i₀ = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by simp [v, i₀, orbit]
  exact ⟨h, ↥(univ.map pair)ᶜ ⊕ Fin (P.q₁ s).totient, inferInstance, _, h_frame,
    by rw [h_length, Nat.cast_mul (P.q₁ s)], .inl ⟨i₀, hi₀_mem⟩, hi₀⟩

/-- Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order
`q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The
vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the
powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice
`𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that
`∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is
`dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, |τ(e i)| ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and
which contains the vector `ζ e (φ(q₁) - 1)`. -/
lemma exists_isTightFrame_coprime (P : Parameters ℚ) (s : ℕ) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℂ) = P.dualResolutionFactor s ∧
      h.Coprime (P.q₁ s) ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by
  choose ν hν using show ∀ i : Fin (P.q₁ s).totient,
      ∃ ν : ℕ, (ν : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 from
    fun i ↦ exists_natCast_eq_sum_norm_sq (finiteImage_dualVector_mem i.val)
  obtain ⟨t, ht⟩ : ∃ t : ℤ,
      quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s = t :=
    exists_pow_add_conj_pow_eq_intCast _
  obtain ⟨h, I, _, v, hv, h_length, h_mem⟩ := exists_isTightFrame_factor_eq_add hν ht
  refine ⟨h, I, inferInstance, v, hv, ?_, ?_, h_mem⟩
  · rw [dualResolutionFactor, ht, ← sum_congr rfl fun i _ ↦ hν i]
    exact_mod_cast h_length
  · -- Modulo `q₁` the length `h` is `t`.
    rw [← Nat.isCoprime_iff_coprime, h_length, IsCoprime.mul_add_left_left_iff]
    exact isCoprime_of_pow_add_conj_pow_eq (Nat.clog_pos one_lt_two one_lt_q₁).ne' ht

/-- Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. For every
`m ≥ q₁ h + R (q₁ + h)`, the powers `ζ ^ i`, `i < q₁`, and the members of `v` form a tight frame of
length `m` with suitable multiplicities, all at least `R`. -/
lemma exists_isTightFrame_of_coprime {h : ℕ} {I : Type} [Fintype I] {v : I → P.E s}
    (hv : IsTightFrame v 1 h) (h_coprime : h.Coprime (P.q₁ s)) {m R : ℕ}
    (h_large : P.q₁ s * h + R * (P.q₁ s + h) ≤ m) :
    ∃ c : Fin (P.q₁ s) ⊕ I → ℕ,
      IsTightFrame (Sum.elim (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) v) c m ∧
      ∀ j : Fin (P.q₁ s) ⊕ I, R ≤ c j :=
  exists_isTightFrame_of_coprime_frames (isTightFrame_pow isPrimitiveRoot_zeta) hv
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) h_coprime.symm h_large

end RatParameters

end Parameters

namespace Data

open Parameters Real

section GeneralData

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

lemma hasLogUpper_pow_ceilLogQ₁ :
    D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
  have h_exponent : ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d : ℝ) ≤ D.logB / 100 :=
    D.le_of_hasLogBound
  have hd : (P.d : ℝ) ≤ exp P.d := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [hasLogUpper_iff, abs_of_nonneg (by positivity)]
  calc (P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp ≤ exp P.d ^ P.ceilLogQ₁ D.towerExp := by gcongr
    _ = exp (P.ceilLogQ₁ D.towerExp * P.d) := (exp_nat_mul _ _).symm
    _ ≤ exp ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d) := by grw [ceilLogQ₁_le]
    _ ≤ exp (D.logB / 100) := exp_le_exp.2 h_exponent

/-- For admissible data `D` over any totally real `kBase` with exponent `s = D.towerExp`,
`P.relDifferentGen s` has absolute value at least 1 under `Φ τ` at every infinite place `τ`. -/
lemma one_le_norm_phi_relDifferentGen (τ : D.Φ) :
    1 ≤ ‖Φ τ (P.relDifferentGen D.towerExp : D.E)‖ := by
  have hδ_pos : 0 < ((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re :=
    P.δ_totPos (P.placeRow D.towerExp τ).embedding
  have h_sqrt_pos : 0 < √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re :=
    Real.sqrt_pos.2 hδ_pos
  have h_log_le : Real.log √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re ≤
      P.constantBound := by
    have h_half : |Real.log √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re| ≤
        |Real.log ((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re| := by
      rw [Real.log_sqrt hδ_pos.le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (Real.log ((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re)]
    have h_sum : |Real.log ((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re| ≤
        ∑ ς : InfinitePlace kBase, |Real.log (ς.embedding (P.δ : kBase)).re| :=
      Finset.single_le_sum (f := fun ς : InfinitePlace kBase ↦
        |Real.log (ς.embedding (P.δ : kBase)).re|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have h_sum_le : ∑ ς : InfinitePlace kBase, |Real.log (ς.embedding (P.δ : kBase)).re| ≤
        P.constantBound := by
      have h_gain : 0 ≤ gainScalarConst kBase := gainScalarConst_nonneg kBase
      have h_sq : 0 ≤ ∑ ς : InfinitePlace kBase, Real.sqrt (ς.embedding (P.δ : kBase)).re :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have h_d_mul : 0 ≤ ((∑ ς : InfinitePlace kBase, Real.sqrt (ς.embedding (P.δ : kBase)).re) /
          (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ kBase : ℝ) ^ 2 := by positivity
      have h_prim : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
          |Real.log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [Parameters.constantBound]
      linarith [P.vacuumBoundConst.cast_nonneg (α := ℝ), P.q₀.cast_nonneg (α := ℝ),
        P.d.cast_nonneg (α := ℝ), abs_nonneg P.colmezConst,
        (Module.finrank ℚ kBase).cast_nonneg (α := ℝ),
        (NumberField.discr kBase).natAbs.cast_nonneg (α := ℝ),
        (minkowskiNormBound kBase).cast_nonneg (α := ℝ)]
    exact (le_abs_self _).trans (h_half.trans (h_sum.trans h_sum_le))
  have h_sqrt_le : √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re ≤
      τ (P.deltaE D.towerExp : D.E) := by
    have h_lower : D.x ^ 10 ≤ τ (P.deltaE D.towerExp : D.E) := by
      simpa [← Real.exp_nat_mul] using D.hasLogLower_iff.1 (D.hasLogBound_deltaE τ false)
    have h_exp : exp P.constantBound ≤ D.x ^ 10 := by
      rw [show D.x ^ 10 = exp (10 * D.logX) by rw [← Real.exp_nat_mul]; rfl]
      have := D.scale_inequalities
      have := le_constantBound (P := P)
      exact Real.exp_le_exp.2 (by linarith)
    calc √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re
        = exp (Real.log √((P.placeRow D.towerExp τ).embedding (P.δ : kBase)).re) :=
          (Real.exp_log h_sqrt_pos).symm
      _ ≤ exp P.constantBound := Real.exp_le_exp.2 h_log_le
      _ ≤ D.x ^ 10 := h_exp
      _ ≤ τ (P.deltaE D.towerExp : D.E) := h_lower
  rw [infinitePlace_apply_deltaE τ] at h_sqrt_le
  rw [← InfinitePlace.apply, mk_Φ]
  exact (le_mul_iff_one_le_left h_sqrt_pos).1 h_sqrt_le

end GeneralData

variable {P : Parameters ℚ} (D : Data P)

/-- Special to `ℚ`: a natural number `h` equal to `P.dualResolutionFactor D.towerExp`
satisfies `(h : ℝ) ≤ D.b`. -/
lemma le_b_of_eq_dualResolutionFactor {h : ℕ}
    (h_length : (h : ℂ) = P.dualResolutionFactor D.towerExp) : (h : ℝ) ≤ D.b := by
  have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) :=
    D.hasLogUpper_pow_ceilLogQ₁
  rw [dualResolutionFactor] at h_length
  set j : ℕ := P.ceilLogQ₁ D.towerExp
  have h_dual_le (τ : D.Φ) (i : ℕ) :
      ‖Φ τ (P.dualVector D.towerExp i)‖ ≤ P.d ^ j * (D.q₁ * 2 ^ P.q₀) := by
    calc ‖Φ τ (P.dualVector D.towerExp i)‖
        ≤ ‖Φ τ (P.betaFInE D.towerExp : D.E)‖ ^ j * (D.q₁ * 2 ^ P.q₀) :=
          norm_phi_dualVector_le (D.one_le_norm_phi_relDifferentGen τ) i
      _ ≤ P.d ^ j * (D.q₁ * 2 ^ P.q₀) := by
          rw [phi_betaFInE_eq_quadGen τ]
          grw [norm_quadGen_le]
  have h_sum : ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2 ≤
      D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2) := by
    grw [h_dual_le]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [Nat.totient_le]
  calc (h : ℝ) = ‖(h : ℂ)‖ := (Complex.norm_natCast h).symm
    _ ≤ D.q₁ * (1 + ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2) +
          (‖quadGen P.d‖ ^ j + ‖quadGen P.d‖ ^ j) := by
        grw [h_length, norm_add_le, norm_add_le, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          Complex.norm_natCast, Complex.norm_of_nonneg (by positivity)]
    _ ≤ D.q₁ * (1 + D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2)) + (P.d ^ j + P.d ^ j) := by
        grw [h_sum, norm_quadGen_le]
    _ ≤ D.b := D.le_of_hasLogBound

/-- Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field
`E = D.E = K(ζ)`. There are `h` prime to `q₁` with `1 ≤ h ≤ b` and a tight frame `v` of length `h`
with multiplicities 1. That is, the `v i` lie in the lattice `𝔞₀ = E ∩ α Ô`, and
`∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y` among the powers of `ζ` and the `v i` makes
`periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in the CM type. -/
theorem exists_short_isTightFrame_coprime :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → D.E),
      h.Coprime D.q₁ ∧
      1 ≤ h ∧
      (h : ℝ) ≤ D.b ∧
      IsTightFrame v 1 h ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ y : D.E,
        ((∃ i : Fin D.q₁, P.ζ D.towerExp ^ i.val = y) ∨ ∃ i : I, v i = y) ∧
        P.HasUnitLinearForm D.towerExp p y := by
  obtain ⟨h, I, _, v, hv, h_length, h_coprime, i₀, hi₀⟩ := P.exists_isTightFrame_coprime D.towerExp
  have hq₁ : 1 < D.q₁ := one_lt_q₁
  have h_pos : 1 ≤ h := by
    refine Nat.pos_of_ne_zero fun h_zero ↦ hq₁.ne' ?_
    simpa [h_zero] using h_coprime
  have h_short : (h : ℝ) ≤ D.b := D.le_b_of_eq_dualResolutionFactor h_length
  refine ⟨h, I, inferInstance, v, h_coprime, h_pos, h_short, hv, fun p _ _ ↦ ?_⟩
  -- The vector with unit coefficients is `ζ ^ 0` or the member `v i₀ = ζ e (φ(q₁) - 1)`.
  obtain ⟨y, hy_eq, hy_unit⟩ : ∃ y : D.E,
      (y = 1 ∨ y = P.ζ D.towerExp * P.dualVector D.towerExp (D.q₁.totient - 1)) ∧
        P.HasUnitLinearForm D.towerExp p y :=
    P.exists_hasUnitLinearForm D.towerExp p
  refine ⟨y, ?_, hy_unit⟩
  rcases hy_eq with rfl | rfl
  · exact .inl ⟨⟨0, zero_lt_one.trans hq₁⟩, pow_zero _⟩
  · exact .inr ⟨i₀, hi₀⟩

/-- Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the
exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. The
principal level `M = D.M` is the product of the two distinct primes `D.levelPrime 0` and
`D.levelPrime 1` of the data, which lie in `[b ^ 10, b ^ 11]`. There is a tight frame `v` of length
`M` with multiplicities `c i ≥ 6 f b`. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y = v i` makes `periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in
the CM type. -/
theorem exists_isTightFrame :
    ∃ (I : Type) (_ : Fintype I) (v : I → D.E) (c : I → ℕ),
      IsTightFrame v c D.M ∧
      (∀ i : I, 6 * D.f * D.b ≤ c i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : I, P.HasUnitLinearForm D.towerExp p (v i) := by
  obtain ⟨h, I, _, v, h_coprime, -, h_short, hv, h_unit⟩ := D.exists_short_isTightFrame_coprime
  -- The threshold of `exists_isTightFrame_of_coprime` for `R = ⌈6 f b⌉` is at most `D.M`.
  have h_large : D.q₁ * h + ⌈6 * D.f * D.b⌉₊ * (D.q₁ + h) ≤ D.M := by
    -- The comparison of logarithmic sizes finds `h ≤ b = exp logB` as an instance.
    have h_log : D.HasLogUpper h D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  let u : Fin D.q₁ ⊕ I → D.E := Sum.elim (fun i : Fin D.q₁ ↦ P.ζ D.towerExp ^ i.val) v
  obtain ⟨c, hu, hc⟩ : ∃ c : Fin D.q₁ ⊕ I → ℕ,
      IsTightFrame u c D.M ∧ ∀ j : Fin D.q₁ ⊕ I, ⌈6 * D.f * D.b⌉₊ ≤ c j :=
    exists_isTightFrame_of_coprime hv h_coprime h_large
  refine ⟨Fin D.q₁ ⊕ I, inferInstance, u, c, hu, fun j ↦ Nat.ceil_le.1 (hc j), fun p _ _ ↦ ?_⟩
  obtain ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, hy⟩ := h_unit p
  · exact ⟨.inl i, hy⟩
  · exact ⟨.inr i, hy⟩

end Data

end New
