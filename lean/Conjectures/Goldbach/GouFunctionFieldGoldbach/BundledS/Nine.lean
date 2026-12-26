import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeilStepanov
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Progressions
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.FactorSieve

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Characters
section
-- From Goldbach/TgfqtShort/Characters by @lovelytoady 354e3d8172.

/-
A coarse estimate valid in every extension field.

Fourier inversion on the units reduces the estimate to logarithmic derivatives
of polynomials. After the modulus splits, a Stepanov estimate for the induced
character over further extensions suffices to bound all reciprocal roots.
-/

noncomputable section
namespace GammaProg.RH

section

/- Adapted from Goldbach-Proofs, PostgrhPolyaVinogradovBurgessShortChars/WeilStepanov.lean,
   Git blob cb2308de666326401eae9036a6e6dfe31ac4a43a, Apache-2.0.
   The roots now range over the whole finite field, and the exponent can be
   any divisor of the order of its unit group. -/

namespace Stepanov

open Polynomial Finset GammaProg.StepanovAux
open scoped Classical

theorem poly_pow_card_comp {q k : ℕ} [Fact q.Prime] {K : Type} [Field K]
    [Fintype K] [CharP K q] (hcard : Fintype.card K = q ^ (2*k))
    (A : Finset K) (e'' : K → ℕ) :
    let Q := q ^ (2 * k)
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    f ^ Q = f.comp (X ^ Q) := by
  intro Q f
  have hsub : ∀ α : K, (X - C α : K[X]) ^ Q = X ^ Q - C (α ^ Q) := by
    intro α
    have hadd : (X : K[X]) ^ Q = (X - C α + C α) ^ Q := by simp
    rw [add_pow_char_pow] at hadd
    rw [C_pow]
    linear_combination -hadd
  have hf_comp : f.comp ((X : K[X]) ^ Q) =
      ∏ a ∈ A, ((X : K[X]) ^ Q - C a) ^ e'' a := by
    dsimp [f]
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [pow_comp, sub_comp]
  rw [hf_comp]
  dsimp [f]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul, mul_comm (e'' a) Q, pow_mul, hsub, ← show Fintype.card K = Q from hcard, FiniteField.pow_card]

theorem radical_irreducible {K : Type} [Field K] [Fintype K] (d' : ℕ)
    (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ Fintype.card K - 1)
    (A : Finset K) (e'' : K → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1) :
    let L := FractionRing K[X]
    let F₁ := FractionRing L[X]
    let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
    let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C a)) ^ e'' a
    let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
    let φ₁ : K[X] →+* L := algebraMap K[X] L
    let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
    let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
    Irreducible ((X : F₁[X]) ^ d' - C (φ₃ (φ₂ c₀))) := by
  intro L F₁ f f_Z c₀ φ₁ φ₂ φ₃
  have hf_monic : f.Monic := by
    refine monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hφ₁_inj : Function.Injective φ₁ := IsFractionRing.injective K[X] L
  have hφ₁_f : φ₁ f ≠ 0 := fun h => hf_ne0 (hφ₁_inj (h.trans (map_zero φ₁).symm))
  let α : K → L := fun a => φ₁ (C a)
  have hα_inj : Function.Injective α := fun a b hab =>
    C_injective (hφ₁_inj hab)
  let c₀L : L[X] := φ₂ c₀
  have hc₀L_eq : c₀L = C (φ₁ (f ^ (d' - 1))) * ∏ a ∈ A, (X - C (α a)) ^ e'' a := by
    dsimp [c₀L, c₀, φ₂, f_Z]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [Polynomial.map_pow, Polynomial.map_sub, α]
  have hc₀L_ne0 : c₀L ≠ 0 := by
    rw [hc₀L_eq]
    refine mul_ne_zero ?_ ?_
    · rw [C_ne_zero, map_pow]
      exact pow_ne_zero _ hφ₁_f
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  have hφ₃_inj : Function.Injective φ₃ := IsFractionRing.injective L[X] F₁
  have hc₀F_ne0 : φ₃ c₀L ≠ 0 := fun h => hc₀L_ne0 (hφ₃_inj (h.trans (map_zero φ₃).symm))
  have hrootMult_c₀ : ∀ a ∈ A, c₀L.rootMultiplicity (α a) = e'' a := by
    intro a ha
    rw [hc₀L_eq, rootMultiplicity_C_mul (by rw [map_pow]; exact pow_ne_zero _ hφ₁_f)]
    rw [← Finset.mul_prod_erase A _ ha]
    have h1_ne : (X - C (α a)) ^ e'' a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    have h2_ne : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (X_sub_C_ne_zero _)
    rw [rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne), rootMultiplicity_X_sub_C_pow]
    have hzero : (∏ b ∈ A.erase a, (X - C (α b)) ^ e'' b).rootMultiplicity (α a) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      rw [IsRoot.def, eval_prod] at hroot
      have hne0 : (∏ b ∈ A.erase a, eval (α a) ((X - C (α b)) ^ e'' b)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro b hb
        have hne : b ≠ a := (Finset.mem_erase.mp hb).1
        rw [eval_pow, eval_sub, eval_X, eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (hα_inj h.symm))
      exact hne0 hroot
    rw [hzero, add_zero]
  obtain ⟨gZ, hgZ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_gZ : orderOf gZ = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgZ, Nat.card_eq_fintype_card,
      Fintype.card_units]
  let m₁ := (Fintype.card K - 1) / d'
  have hm₁_mul : m₁ * d' = Fintype.card K - 1 := Nat.div_mul_cancel hd'_dvd
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hm₁_mul; have := Fintype.one_lt_card (α:=K); omega
  let ζ₀ : Kˣ := gZ ^ m₁
  have hord_ζ₀ : orderOf ζ₀ = d' := by
    dsimp [ζ₀]
    rw [orderOf_pow, hord_gZ, ← hm₁_mul, Nat.gcd_eq_right (dvd_mul_right m₁ d'),
      Nat.mul_div_cancel_left _ hm₁_pos]
  let embedKF₁ : K →+* F₁ := φ₃.comp (C.comp (φ₁.comp C))
  have hembed_inj : Function.Injective embedKF₁ :=
    hφ₃_inj.comp (C_injective.comp (hφ₁_inj.comp C_injective))
  let ζF : F₁ := embedKF₁ (algebraMap K K (ζ₀ : K))
  have hζF_ne0 : ζF ≠ 0 := by
    dsimp [ζF]
    intro h0
    have h1 : algebraMap K K (ζ₀ : K) = 0 :=
      hembed_inj (h0.trans (map_zero embedKF₁).symm)
    have hz : ((ζ₀ : Kˣ) : K) = 0 :=
      (algebraMap K K).injective (h1.trans (map_zero (algebraMap K K)).symm)
    exact Units.ne_zero ζ₀ hz
  have hζF_inj : Function.Injective (fun s : Fin d' => ζF ^ (s : ℕ)) := by
    intro s₁ s₂ hs
    have hpowZ : embedKF₁ (algebraMap K K ((ζ₀ ^ (s₁ : ℕ) : Kˣ) : K)) =
        embedKF₁ (algebraMap K K ((ζ₀ ^ (s₂ : ℕ) : Kˣ) : K)) := by
      simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using hs
    have hvalZ : (ζ₀ ^ (s₁ : ℕ) : Kˣ) = (ζ₀ ^ (s₂ : ℕ) : Kˣ) := Units.ext <|
      (algebraMap K K).injective (hembed_inj hpowZ)
    exact Fin.ext ((pow_injOn_Iio_orderOf (x := ζ₀)) (by simp [hord_ζ₀])
      (by simp [hord_ζ₀]) hvalZ)
  have hζF_pow : ζF ^ d' = 1 := by
    have h1 : ζ₀ ^ d' = 1 := by rw [← hord_ζ₀]; exact pow_orderOf_eq_one ζ₀
    have : ((ζ₀ ^ d' : Kˣ) : K) = 1 := by rw [h1, Units.val_one]
    simpa [ζF, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (embedKF₁ ∘ algebraMap K K) this
  by_contra hred
  obtain ⟨m, hm_ge2, hm_dvd_d', y, hy_pow_m⟩ :=
    kummer_div_factor_root_in_base hd'2 hc₀F_ne0 hζF_ne0 hζF_inj hζF_pow hred
  obtain ⟨⟨u_L, v_L⟩, hv_L⟩ := IsLocalization.surj (nonZeroDivisors L[X]) y
  have hv_ne0 : v_L.1 ≠ 0 := nonZeroDivisors.ne_zero v_L.2
  have huv_eq : u_L ^ m = c₀L * v_L.1 ^ m := by
    apply hφ₃_inj
    have h1 : y * φ₃ v_L.1 = φ₃ u_L := hv_L
    calc
      φ₃ (u_L ^ m) = (φ₃ u_L) ^ m := map_pow _ _ _
      _ = (y * φ₃ v_L.1) ^ m := by rw [← h1]
      _ = y ^ m * (φ₃ v_L.1) ^ m := mul_pow _ _ _
      _ = φ₃ c₀L * φ₃ (v_L.1 ^ m) := by rw [hy_pow_m, map_pow]
      _ = φ₃ (c₀L * v_L.1 ^ m) := (map_mul _ _ _).symm
  have hu_ne0 : u_L ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at huv_eq
    exact mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0) huv_eq.symm
  have hrm_pow : ∀ (p : L[X]) (_hp : p ≠ 0) (n : ℕ) (a : L),
      (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
    intro p hp n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
      ring
  have hm_dvd_e : ∀ a ∈ A, m ∣ e'' a := by
    intro a ha
    have hmult := congrArg (fun p : L[X] => p.rootMultiplicity (α a)) huv_eq
    rw [hrm_pow u_L hu_ne0 m,
      rootMultiplicity_mul (mul_ne_zero hc₀L_ne0 (pow_ne_zero m hv_ne0)),
      hrm_pow v_L.1 hv_ne0 m, hrootMult_c₀ a ha] at hmult
    have hdiff : m * u_L.rootMultiplicity (α a) = e'' a + m * v_L.1.rootMultiplicity (α a) := hmult
    have h1 : m ∣ m * u_L.rootMultiplicity (α a) := dvd_mul_right _ _
    rw [hdiff] at h1
    exact (Nat.dvd_add_left (dvd_mul_right m _)).mp h1
  have hm_dvd_gcd : m ∣ Nat.gcd d' (A.gcd e'') :=
    Nat.dvd_gcd hm_dvd_d' (Finset.dvd_gcd hm_dvd_e)
  rw [hgcd] at hm_dvd_gcd
  have : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hm_dvd_gcd
  omega

end Stepanov

end

namespace Stepanov

open Polynomial Finset GammaProg.StepanovAux
open scoped Classical

theorem auxiliary_nonzero {K : Type} [Field K] [Fintype K]
    {q k : ℕ} [CharP K q] (hq : Nat.Prime q) [Fact q.Prime] (hcard : Fintype.card K = q ^ (2*k))
    (d' J D_g N : ℕ) (hd'2 : 2 ≤ d') (hd'_dvd : d' ∣ q ^ (2*k) - 1)
    (A : Finset K) (e'' : K → ℕ) (hgcd : Nat.gcd d' (A.gcd e'') = 1)
    (hNd' : N * d' = q ^ (2 * k) - 1)
    (hdeg_lt : d' * (D_g + (d' - 1) * (∏ a ∈ A, (X - C a) ^ e'' a).natDegree) <
      q ^ (2 * k))
    (g : Fin d' → Fin J → K[X])
    (hg_ne0 : ∃ i j, g i j ≠ 0) (hg_deg : ∀ i j, (g i j).natDegree < D_g) :
    stepanovPhi d' J (q ^ (2 * k)) N
      (∏ a ∈ A, (X - C a) ^ e'' a) g ≠ 0 := by
  let Q := q ^ (2 * k)
  let f : K[X] := ∏ a ∈ A, (X - C a) ^ e'' a
  let E := f.natDegree
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun a _ => (monic_X_sub_C _).pow _
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  let B : Fin d' → (K[X])[X] := fun i => ∑ j : Fin J, C (g i j) * X ^ (j : ℕ)
  let C_poly : Fin d' → (K[X])[X] := fun i => B i * C (f ^ (d' - 1 - (i : ℕ)))
  let f_Z : (K[X])[X] := ∏ a ∈ A, (X - C (C a)) ^ e'' a
  let c₀ : (K[X])[X] := C (f ^ (d' - 1)) * f_Z
  let M' : Matrix (Fin d') (Fin d') (K[X])[X] := Matrix.of fun r j =>
    if h : (j : ℕ) ≤ (r : ℕ) then C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩
    else c₀ * C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
  have hB_deg : ∀ i : Fin d', degX (B i) ≤ D_g - 1 := by
    intro i
    refine (degX_sum_le Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (degX_mul_le _ _).trans ?_
    rw [degX_C, degX_X_pow, add_zero]
    have := hg_deg i j
    omega
  have hC_deg : ∀ i : Fin d', degX (C_poly i) + (i : ℕ) * E ≤ D_g + (d' - 1) * E := by
    intro i
    dsimp [C_poly]
    have h1 := degX_mul_le (B i) (C (f ^ (d' - 1 - (i : ℕ))))
    rw [degX_C] at h1
    have h2 : (f ^ (d' - 1 - (i : ℕ))).natDegree ≤ (d' - 1 - (i : ℕ)) * E := natDegree_pow_le
    have h3 := hB_deg i
    have hi : (i : ℕ) ≤ d' - 1 := by omega
    have hD_g : 0 < D_g := by obtain ⟨i₀, j₀, _⟩ := hg_ne0; have := hg_deg i₀ j₀; omega
    calc
      degX (B i * C (f ^ (d' - 1 - (i : ℕ)))) + (i : ℕ) * E
        ≤ (D_g - 1 + (d' - 1 - (i : ℕ)) * E) + (i : ℕ) * E := by gcongr; exact h1.trans (Nat.add_le_add h3 h2)
      _ = (D_g - 1) + ((d' - 1 - (i : ℕ)) + (i : ℕ)) * E := by ring
      _ = (D_g - 1) + (d' - 1) * E := by rw [Nat.sub_add_cancel hi]
      _ ≤ D_g + (d' - 1) * E := by omega
  have hdegX_fZ : degX f_Z = 0 := by
    dsimp [f_Z]
    have hle := degX_prod_le A fun a => (X - C (C a) : (K[X])[X]) ^ e'' a
    have hterm : ∀ a ∈ A, degX ((X - C (C a) : (K[X])[X]) ^ e'' a) = 0 := by
      intro a _
      induction e'' a with
      | zero => rw [pow_zero, ← C_1, degX_C, natDegree_one]
      | succ n ih =>
        rw [pow_succ]
        have := degX_mul_le ((X - C (C a) : (K[X])[X]) ^ n)
          (X - C (C a))
        rw [ih, degX_X_sub_C] at this
        omega
    have hsum0 : ∑ a ∈ A, degX ((X - C (C a) : (K[X])[X]) ^ e'' a) = 0 :=
      Finset.sum_eq_zero fun a ha => hterm a ha
    omega
  have hc₀_deg : degX c₀ ≤ (d' - 1) * E := by
    dsimp [c₀]
    have h1 := degX_mul_le (C (f ^ (d' - 1))) f_Z
    rw [degX_C, hdegX_fZ, add_zero] at h1
    exact h1.trans natDegree_pow_le
  have hM'_deg : ∀ r j : Fin d', degX (M' r j) + (r : ℕ) * E ≤ D_g + (d' - 1) * E + (j : ℕ) * E := by
    intro r j
    dsimp [M']
    split_ifs with hjr
    · let idx : Fin d' := ⟨(r : ℕ) - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have hidx : (idx : ℕ) + (j : ℕ) = (r : ℕ) := by dsimp [idx]; omega
      calc
        degX (C_poly idx) + (r : ℕ) * E
          = degX (C_poly idx) + (idx : ℕ) * E + (j : ℕ) * E := by rw [← hidx]; ring
        _ ≤ D_g + (d' - 1) * E + (j : ℕ) * E := Nat.add_le_add_right hi _
    · let idx : Fin d' := ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩
      have hi := hC_deg idx
      have h1 := degX_mul_le c₀ (C_poly idx)
      have hC_sub : degX (C_poly idx) ≤ D_g + (d' - 1) * E - (idx : ℕ) * E := by omega
      have hmul : degX c₀ + degX (C_poly idx) + (r : ℕ) * E ≤
          ((d' - 1) * E) + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E := by gcongr
      have hfin : (d' - 1) * E + (D_g + (d' - 1) * E - (idx : ℕ) * E) + (r : ℕ) * E ≤
          D_g + (d' - 1) * E + (j : ℕ) * E := by
        have hidx_eq : (idx : ℕ) + (j : ℕ) = (r : ℕ) + d' := by dsimp [idx]; omega
        have hle_i : (idx : ℕ) * E ≤ (d' - 1) * E := Nat.mul_le_mul_right E (by omega)
        have hsum1 : (d' - 1) * E + (r : ℕ) * E + E = (idx : ℕ) * E + (j : ℕ) * E := by
          calc
            (d' - 1) * E + (r : ℕ) * E + E = ((d' - 1) + 1 + (r : ℕ)) * E := by ring
            _ = ((r : ℕ) + d') * E := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d'), add_comm]
            _ = ((idx : ℕ) + (j : ℕ)) * E := by rw [← hidx_eq]
            _ = (idx : ℕ) * E + (j : ℕ) * E := by ring
        omega
      exact (Nat.add_le_add_right h1 _).trans (hmul.trans hfin)
  have hdet_deg : degX M'.det < Q := by
    rw [Matrix.det_apply]
    refine (degX_sum_le Finset.univ _).trans_lt ?_
    rw [Finset.sup_lt_iff (pow_pos hq.pos (2 * k))]
    intro σ _
    refine (degX_smul_int _ _).trans_lt ?_
    have hprod_le : degX (∏ r : Fin d', M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by
      have h1 := degX_prod_le (Finset.univ : Finset (Fin d')) fun r => M' (σ r) r
      have h2 : ∑ r : Fin d', (degX (M' (σ r) r) + (σ r : ℕ) * E) ≤
          ∑ r : Fin d', (D_g + (d' - 1) * E + (r : ℕ) * E) :=
        Finset.sum_le_sum fun r _ => hM'_deg (σ r) r
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      have hperm : ∑ r : Fin d', ((σ r : ℕ) * E) = ∑ r : Fin d', ((r : ℕ) * E) :=
        Equiv.sum_comp σ (fun r : Fin d' => (r : ℕ) * E)
      rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      have hsum_deg : ∑ r : Fin d', degX (M' (σ r) r) ≤ d' * (D_g + (d' - 1) * E) := by omega
      exact h1.trans hsum_deg
    exact hprod_le.trans_lt hdeg_lt
  intro hPhi0
  have hev_c₀ : evQ Q c₀ = (f * f ^ N) ^ d' := by
    dsimp [c₀]
    rw [map_mul]
    have h1 : evQ Q (C (f ^ (d' - 1))) = f ^ (d' - 1) := by simp [evQ]
    have h2 : evQ Q f_Z = f ^ Q := by
      have hcomp : evQ Q f_Z = f.comp (X ^ Q) := by
        dsimp [f_Z, f]
        rw [map_prod, Polynomial.prod_comp]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [map_pow, map_sub, pow_comp, sub_comp]
        simp [evQ, coe_eval₂RingHom]
      rw [hcomp]
      exact (poly_pow_card_comp hcard A e'').symm
    rw [h1, h2, ← pow_add]
    have hexp : (d' - 1) + Q = (1 + N) * d' := by
      have hQ1 : 1 ≤ Q := Nat.one_le_pow (2 * k) q hq.pos
      have hmul : (1 + N) * d' = d' + N * d' := by ring
      omega
    rw [hexp, mul_comm (1 + N) d', pow_mul, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm d' N, pow_mul]
  let w : K[X] := f * f ^ N
  have hw_pow : w ^ d' = evQ Q c₀ := hev_c₀.symm
  have hlin : ∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) = 0 := by
    have hterm : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) =
        f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
      intro i
      dsimp [C_poly, B, w]
      rw [map_mul, map_sum]
      have hC : evQ Q (C (f ^ (d' - 1 - (i : ℕ)))) = f ^ (d' - 1 - (i : ℕ)) := by
        simp [evQ, coe_eval₂RingHom]
      have hterm_j : ∀ j : Fin J, evQ Q (C (g i j) * X ^ (j : ℕ)) = g i j * X ^ ((j : ℕ) * Q) := by
        intro j
        rw [map_mul, map_pow]
        simp [evQ, coe_eval₂RingHom, ← pow_mul, mul_comm Q (j : ℕ)]
      simp_rw [hterm_j, hC]
      rw [mul_pow, ← pow_mul f N (i : ℕ), mul_comm N (i : ℕ)]
      have hi_le : (i : ℕ) ≤ d' - 1 := by omega
      calc
        (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ (d' - 1 - (i : ℕ)) *
            (f ^ (i : ℕ) * f ^ ((i : ℕ) * N))
          = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              ((f ^ (d' - 1 - (i : ℕ)) * f ^ (i : ℕ)) * f ^ ((i : ℕ) * N)) := by ring
        _ = (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) *
              (f ^ (d' - 1) * f ^ ((i : ℕ) * N)) := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
        _ = f ^ (d' - 1) * ((∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) := by
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hPhi_rew : (∑ i : Fin d', (∑ j : Fin J, g i j * X ^ ((j : ℕ) * Q)) * f ^ ((i : ℕ) * N)) =
        stepanovPhi d' J Q N f g := by
      unfold stepanovPhi
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hPhi_rew, hPhi0, mul_zero]
  let v : Fin d' → K[X] := fun r => w ^ (r : ℕ)
  have hM'_ev_v : ((evQ Q).mapMatrix M'.transpose).mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Pi.zero_apply, v]
    have hmul_j : (∑ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ)) * w ^ (j : ℕ) = 0 := by
      rw [hlin, zero_mul]
    rw [Finset.sum_mul] at hmul_j
    let termFn : Fin d' → K[X] := fun i =>
      if (i : ℕ) + (j : ℕ) < d' then evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ))
      else evQ Q c₀ * evQ Q (C_poly i) * w ^ ((i : ℕ) + (j : ℕ) - d')
    have hterm_eq : ∀ i : Fin d', evQ Q (C_poly i) * w ^ (i : ℕ) * w ^ (j : ℕ) = termFn i := by
      intro i
      dsimp [termFn]
      split_ifs with hlt
      · rw [mul_assoc, ← pow_add]
      · have hexp : (i : ℕ) + (j : ℕ) = d' + ((i : ℕ) + (j : ℕ) - d') := by omega
        conv_lhs => rw [mul_assoc, ← pow_add, hexp, pow_add, hw_pow]
        ring
    simp_rw [hterm_eq] at hmul_j
    have hsum_rot : ∑ r : Fin d', evQ Q (M' r j) * w ^ (r : ℕ) = ∑ i : Fin d', termFn i := by
      refine Fintype.sum_equiv (finRot d' j).symm _ _ fun r => ?_
      dsimp only [finRot, Equiv.coe_fn_symm_mk, M', Matrix.of_apply, termFn]
      by_cases h1 : (j : ℕ) ≤ (r : ℕ)
      · have heq : (r : ℕ) - (j : ℕ) + (j : ℕ) = (r : ℕ) := Nat.sub_add_cancel h1
        simp only [h1, dite_true, Fin.val_mk, heq, r.2, ite_true]
      · have h2 : ¬ (r : ℕ) + d' - (j : ℕ) + (j : ℕ) < d' := by omega
        have heq : (r : ℕ) + d' - (j : ℕ) + (j : ℕ) - d' = (r : ℕ) := by omega
        simp only [h1, dite_false, Fin.val_mk]
        simp only [h2, ite_false, heq, map_mul, mul_assoc]
    rw [hsum_rot, hmul_j]
  have hdet_ev0 : evQ Q M'.det = 0 := by
    have hdetT : ((evQ Q).mapMatrix M'.transpose).det = 0 := by
      have hadj := Matrix.adjugate_mul ((evQ Q).mapMatrix M'.transpose)
      have hmul := congrArg (fun M => (M.mulVec v) ⟨0, by omega⟩) hadj
      rw [← Matrix.mulVec_mulVec, hM'_ev_v, Matrix.mulVec_zero, Pi.zero_apply] at hmul
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, v, pow_zero,
        mul_one] using hmul.symm
    have hmap_det : ((evQ Q).mapMatrix M'.transpose).det = evQ Q M'.det := by
      rw [← RingHom.map_det, Matrix.det_transpose]
    exact hmap_det.symm.trans hdetT
  have hH0 : M'.det = 0 := evQ_eq_zero_imp (pow_pos hq.pos (2 * k)) hdet_deg hdet_ev0
  let L := FractionRing K[X]
  let F₁ := FractionRing L[X]
  let φ₁ : K[X] →+* L := algebraMap K[X] L
  let φ₂ : (K[X])[X] →+* L[X] := Polynomial.mapRingHom φ₁
  let φ₃ : L[X] →+* F₁ := algebraMap L[X] F₁
  let φ : (K[X])[X] →+* F₁ := φ₃.comp φ₂
  have hdet_F₁ : (φ.mapMatrix M').det = 0 := by
    rw [← RingHom.map_det, hH0, map_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_F₁
  obtain ⟨u, hu_ne0, hu_mul⟩ := hdet_F₁
  have hC_ne0 : ∃ i : Fin d', φ (C_poly i) ≠ 0 := by
    obtain ⟨i₀, j₀, hg_ne⟩ := hg_ne0
    have hφ_inj : Function.Injective φ := (IsFractionRing.injective L[X] F₁).comp
      (Polynomial.map_injective φ₁ (IsFractionRing.injective K[X] L))
    refine ⟨i₀, fun h0 => ?_⟩
    have hC0 : C_poly i₀ = 0 := hφ_inj (h0.trans (map_zero φ).symm)
    have hB0 : B i₀ = 0 := by
      dsimp [C_poly] at hC0
      have hfpow : (C (f ^ (d' - 1 - (i₀ : ℕ))) : (K[X])[X]) ≠ 0 := by
        rw [C_ne_zero]; exact pow_ne_zero _ hf_ne0
      exact (mul_eq_zero.mp hC0).resolve_right hfpow
    have hcoeff := congrArg (fun p : (K[X])[X] => p.coeff (j₀ : ℕ)) hB0
    dsimp [B] at hcoeff
    rw [coeff_finset_sum', Finset.sum_eq_single j₀] at hcoeff
    · simp only [coeff_C_mul_X_pow, ite_true] at hcoeff
      exact hg_ne hcoeff
    · intro j _ hjj₀
      have hne : (j₀ : ℕ) ≠ (j : ℕ) := fun h => hjj₀ (Fin.ext h.symm)
      rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hM_eq : φ.mapMatrix M' = Matrix.of fun r j : Fin d' =>
      if h : (j : ℕ) ≤ (r : ℕ) then φ (C_poly ⟨(r : ℕ) - (j : ℕ), by omega⟩)
      else φ c₀ * φ (C_poly ⟨(r : ℕ) + d' - (j : ℕ), by omega⟩) := by
    ext r j
    dsimp [M']
    by_cases h1 : (j : ℕ) ≤ (r : ℕ)
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_true]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h1, dite_false, map_mul]
  rw [hM_eq] at hu_mul
  obtain ⟨Q_C, Q_U, hQC_ne0, hQU_ne0, hQC_deg, hQU_deg, hdvd_PW⟩ :=
    circulant_matrix_det_zero_dvd hd'2 (φ c₀) (fun i => φ (C_poly i)) hC_ne0 u hu_ne0 hu_mul
  have hPW_irr : Irreducible ((X : F₁[X]) ^ d' - C (φ c₀)) :=
    radical_irreducible d' hd'2 (hcard.symm ▸ hd'_dvd) A e'' hgcd
  have hPW_prime : Prime ((X : F₁[X]) ^ d' - C (φ c₀)) := hPW_irr.prime
  rcases hPW_prime.dvd_or_dvd hdvd_PW with hdiv1 | hdiv2
  · have hle := natDegree_le_of_dvd hdiv1 hQC_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega
  · have hle := natDegree_le_of_dvd hdiv2 hQU_ne0
    rw [natDegree_X_pow_sub_C] at hle
    omega

theorem finite_coset_bound {K : Type} [Field K] [Fintype K]
    {q k : ℕ} [CharP K q] (hq : Nat.Prime q) (hk : 1 ≤ k) [Fact q.Prime]
    (hcard : Fintype.card K = q ^ (2*k)) (d' : ℕ) (hd'2 : 2 ≤ d')
    (hd'_dvd : d' ∣ q ^ (2*k) - 1) (A : Finset K) (e'' : K → ℕ)
    (he''_le : ∀ a ∈ A, e'' a ≤ d')
    (hgcd : Nat.gcd (d') (A.gcd e'') = 1)
    (hk_big : 100 * (A.card * d' + 2) ^ 2 * (d') ^ 2 ≤ q ^ k)
    (c : K) :
    ((Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - a) ^ e'' a) ^
        ((q ^ (2 * k) - 1) / d') = c).card : ℝ) ≤
      (q ^ (2 * k) : ℝ) / (d' : ℝ) +
        (8 * (A.card * d' + 2) ^ 2 * d' + A.card * d' + 2 : ℕ) *
          (q : ℝ) ^ k := by
  let Q := q ^ (2 * k)
  let R := q ^ k
  let N := (Q - 1) / d'
  let f : K[X] := ∏ a ∈ A, (X - C (a)) ^ e'' a
  let E := f.natDegree
  have hE_le : E ≤ A.card * d' := by
    dsimp [E, f]
    refine (natDegree_prod_le _ _).trans ?_
    calc
      ∑ a ∈ A, ((X - C (a) : K[X]) ^ e'' a).natDegree
        ≤ ∑ a ∈ A, e'' a := Finset.sum_le_sum fun a _ =>
            (natDegree_pow_le).trans (by simp)
      _ ≤ ∑ _a ∈ A, d' := Finset.sum_le_sum fun a ha => he''_le a ha
      _ = A.card * d' := by simp
  have hQ_eq : Q = R * R := by dsimp [Q, R]; rw [two_mul, pow_add]
  have hR_big : 100 * (E + 2) ^ 2 * d' ^ 2 ≤ R := by
    have hE' : E + 2 ≤ A.card * d' + 2 := by omega
    calc
      100 * (E + 2) ^ 2 * d' ^ 2 ≤ 100 * (A.card * d' + 2) ^ 2 * d' ^ 2 := by gcongr
      _ ≤ R := hk_big
  let M := R
  let K₁ := 8 * (E + 2) ^ 2 * d'
  let J := M / d' + K₁
  let D_g := Q / (4 * d' * (E + 2))
  have hd_dvd_Q : d' ∣ Q - 1 := hd'_dvd
  have hNd' : N * d' = Q - 1 := Nat.div_mul_cancel hd_dvd_Q
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow k q hq.pos
  have hparams := stepanov_param_ineqs (E := E) (d' := d') (R := R) hd'2 hR_big
  have hD_g_pos : 0 < D_g := by dsimp [D_g]; rw [hQ_eq]; exact hparams.1
  have hJ_pos : 0 < J := hparams.2.1
  have hdim_lt : M * (D_g + M * E + J) < d' * J * D_g := by
    dsimp [D_g, M, J, K₁]; rw [hQ_eq]; exact hparams.2.2.1
  obtain ⟨g, hg_ne0, hg_deg, hg_zero⟩ :=
    exists_nonzero_stepanov_coeff hd'2 hM_ge1 hD_g_pos hJ_pos f c hdim_lt
  have hdeg_lt : d' * (D_g + (d' - 1) * E) < Q := by
    dsimp [D_g]; rw [hQ_eq]; exact hparams.2.2.2
  have hPhi_ne0 : stepanovPhi d' J Q N f g ≠ 0 :=
    auxiliary_nonzero hq hcard d' J D_g N hd'2 hd'_dvd A e'' hgcd hNd' hdeg_lt g hg_ne0 hg_deg
  have hQ_pow : ∃ m : ℕ, 1 ≤ m ∧ Q = q ^ m := ⟨2 * k, by omega, rfl⟩
  have hMN : M ≤ N := by
    have hd'_lt_R : d' ≤ R - 1 := by
      have ha : 1 ≤ (E+2)^2 := Nat.one_le_pow _ _ (by omega)
      have hd : d' ≤ d'^2 := Nat.le_self_pow (by decide) d'
      have hb : 100 * d' ≤ 100 * (E+2)^2 * d'^2 := by
        calc
          100 * d' ≤ 100 * 1 * d'^2 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hd
          _ ≤ _ := by gcongr
      omega
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [hQ_eq]
    have hRd : R * d' ≤ R * (R - 1) := Nat.mul_le_mul_left R hd'_lt_R
    have hR1 : R * (R - 1) = R * R - R := Nat.mul_sub_one R R
    dsimp [M]
    omega
  let S_c := Finset.univ.filter fun x : K => f.eval x ≠ 0 ∧ (f.eval x) ^ N = c
  have hS_eq : S_c = Finset.univ.filter fun x : K =>
      (∏ a ∈ A, (x - a) ^ e'' a) ≠ 0 ∧
      (∏ a ∈ A, (x - a) ^ e'' a) ^ ((q ^ (2 * k) - 1) / d') = c := by
    ext x
    simp [S_c, f, N, Q, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  rw [← hS_eq]
  let Φ := stepanovPhi d' J Q N f g
  have hroot_mult : ∀ x ∈ S_c, M ≤ Φ.rootMultiplicity x := by
    intro x hx
    have hfx_ne0 : f.eval x ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hfc : (f.eval x) ^ N = c := (Finset.mem_filter.mp hx).2.2
    have hxQ : x ^ Q = x := by
      have hc : Fintype.card K = Q := hcard
      rw [← hc]
      exact FiniteField.pow_card x
    have hderiv0 : ∀ b < M, (hasseDeriv b Φ).eval x = 0 := by
      intro b hb
      have hMQ : M < Q := by
        have h2R : 2 ≤ R := hq.two_le.trans (Nat.le_self_pow (by omega) q)
        have hlt : R * 1 < R * R := Nat.mul_lt_mul_of_pos_left (by omega) hM_ge1
        dsimp [M]; rw [hQ_eq]; omega
      have hid := stepanovP_eval_eq q hQ_pow (hb.trans hMQ) (hb.le.trans hMN) f c g hxQ hfc
      rw [hg_zero b hb, eval_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero b hfx_ne0)
    have hdvd_M : (X - C x) ^ M ∣ Φ := dvd_pow_of_hasseDeriv_eq_zero hderiv0
    exact (le_rootMultiplicity_iff hPhi_ne0).mpr hdvd_M
  have hsum_mult : M * S_c.card ≤ Φ.roots.card := by
    have hcount_le : ∀ (m : Multiset K) (T : Finset K), ∑ x ∈ T, m.count x ≤ m.card := by
      intro m T
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        rw [Multiset.card_cons]
        have hsplit : ∑ x ∈ T, (a ::ₘ m).count x =
            (if a ∈ T then 1 else 0) + ∑ x ∈ T, m.count x := by
          have hterm : ∀ x ∈ T, (a ::ₘ m).count x =
              (if x = a then 1 else 0) + m.count x := by
            intro x _
            by_cases hxa : x = a
            · subst hxa; simp [Multiset.count_cons_self]; omega
            · simp [Multiset.count_cons_of_ne hxa, hxa]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [hsplit]
        split_ifs <;> omega
    calc
      M * S_c.card = ∑ _x ∈ S_c, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S_c, Φ.rootMultiplicity x := Finset.sum_le_sum fun x hx => hroot_mult x hx
      _ = ∑ x ∈ S_c, Φ.roots.count x := by simp [Polynomial.count_roots]
      _ ≤ Φ.roots.card := hcount_le Φ.roots S_c
  have hPhi_deg : Φ.natDegree ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by
    unfold Φ stepanovPhi
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    have hg1 : (g i j).natDegree ≤ D_g := (hg_deg i j).le
    have hf1 : (f ^ ((i : ℕ) * N)).natDegree ≤ (d' - 1) * N * E := by
      refine natDegree_pow_le.trans ?_
      have hi : (i : ℕ) ≤ d' - 1 := by omega
      exact Nat.mul_le_mul_right E (Nat.mul_le_mul_right N hi)
    have hx1 : ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree ≤ (J - 1) * Q := by
      refine (natDegree_X_pow_le _).trans ?_
      have hj : (j : ℕ) ≤ J - 1 := by omega
      exact Nat.mul_le_mul_right Q hj
    calc
      (g i j * f ^ ((i : ℕ) * N) * X ^ ((j : ℕ) * Q)).natDegree
        ≤ (g i j * f ^ ((i : ℕ) * N)).natDegree + ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
            natDegree_mul_le
      _ ≤ (g i j).natDegree + (f ^ ((i : ℕ) * N)).natDegree +
            ((X : K[X]) ^ ((j : ℕ) * Q)).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ D_g + (d' - 1) * N * E + (J - 1) * Q := by gcongr
  have hM_mul_le : R * S_c.card ≤ D_g + (d' - 1) * N * E + (J - 1) * Q :=
    hsum_mult.trans ((Polynomial.card_roots' Φ).trans hPhi_deg)
  simpa [Q, R, Nat.cast_pow] using
    stepanov_final_real_bound hQ_eq hd'2 hM_ge1 hE_le rfl rfl (Nat.div_le_self Q _) hNd' hM_mul_le

end Stepanov

section
open Polynomial Finset GammaBezoutAux
open scoped Classical ComplexConjugate

/- Character sums and coefficients of their logarithmic derivatives. -/

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : Polynomial K}

theorem tw_mul_row (χ : MulChar (AdjoinRoot g) ℂ) {n k : ℕ} (hk : k ≤ n)
    {d : Polynomial K} (hd : d ∈ mon k) :
    (∑ f ∈ sel (mon n) (fun f => d ∣ f), χ (AdjoinRoot.mk g f)) =
      χ (AdjoinRoot.mk g d) * charCoeff χ (n-k) := by
  obtain ⟨hm, hdeg⟩ := mem_mon_iff.mp hd
  rw [charCoeff, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun b _ => d*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hbd⟩ := mem_mon_iff.mp hb
    rw [mem_sel, mem_mon_iff]
    refine ⟨⟨hm.mul hb, ?_⟩, dvd_mul_right d b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero, hdeg, hbd, Nat.add_sub_of_le hk]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro f hf
    rw [mem_sel, mem_mon_iff] at hf
    obtain ⟨⟨hf, hn⟩, b, rfl⟩ := hf
    have hb := hm.of_mul_monic_left hf
    rw [natDegree_mul hm.ne_zero hb.ne_zero, hdeg] at hn
    exact ⟨b, mem_mon_iff.mpr ⟨hb, by omega⟩, rfl⟩
  · intro b _
    rw [map_mul, map_mul]

theorem tw_divisor_row (χ : MulChar (AdjoinRoot g) ℂ) {n k : ℕ} (hk : k ≤ n) :
    (∑ f ∈ mon n, (((sel (mon k) (fun d => d ∣ f)).sum Λ : ℝ) : ℂ) * χ (AdjoinRoot.mk g f)) =
      psi χ k * charCoeff χ (n-k) := by
  simp only [sel, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter,
    apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm, psi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, mul_assoc, ← tw_mul_row χ hk hd]
  rfl

theorem tw_log_derivative (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, psi χ k * charCoeff χ (n-k)) = n * charCoeff χ n := by
  have he (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :=
    (tw_divisor_row χ (Finset.mem_Icc.mp hk).2).symm
  rw [Finset.sum_congr rfl he, Finset.sum_comm, charCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hdeg : (∑ k ∈ Finset.Icc 1 n, (sel (mon k) (fun d => d ∣ f)).sum Λ) = n := by
    obtain ⟨hm, hn⟩ := mem_mon_iff.mp hf
    rw [← hn]
    exact sum_lambda_monic_divisors hm
  rw [hdeg, Complex.ofReal_natCast]

end

section

section FixedNorm

variable {G : Type} [Group G] [Fintype G] {E : Type} [Field E] [Fintype E]
  [MulSemiringAction G E] [FaithfulSMul G E]

theorem fixed_norm_surjective {x : E} (hx : ∀ g : G, g • x = x) :
    ∃ y : E, ∏ g : G, g • y = x := by
  let F := FixedPoints.subfield G E
  have hx' : x ∈ F := hx
  let _ : Module.Finite F E := .of_finite
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective F E ⟨x, hx'⟩
  refine ⟨y, ?_⟩
  calc
    _ = ∏ σ : Gal(E/F), σ y :=
      Fintype.prod_equiv (IsGaloisGroup.mulEquivAlgEquiv G F E).toEquiv _ _ (fun _ => rfl)
    _ = x := by rw [← Algebra.norm_eq_prod_automorphisms, hy]; rfl

end FixedNorm

variable (K : Type) [Field K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E]

def spike (a z : E) : E[X] :=
  1 + C (z-1) * (1 - (X - C a)^(Fintype.card E - 1))

theorem spike_eval (a z b : E) : (spike a z).eval b = if b = a then z else 1 := by
  have ht : Fintype.card E - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  by_cases h : b = a
  · simp [spike, h, zero_pow ht]
  · simp [spike, h, FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h)]

def spikeOrbit (a z : E) : E[X] := ∏ σ : Gal(E/K), spike (σ a) (σ z)

omit [Module.Finite K E] in
theorem spike_map (a z : E) (σ : Gal(E/K)) :
    (spike a z).map σ.toRingEquiv.toRingHom = spike (σ a) (σ z) := by
  simp [spike, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

theorem spikeOrbit_lift (a z : E) :
    ∃ f : K[X], f.map (algebraMap K E) = spikeOrbit K a z := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro i
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  have he : (spikeOrbit K a z).map τ.toRingEquiv.toRingHom = spikeOrbit K a z := by
    rw [spikeOrbit, Polynomial.map_prod]
    refine Fintype.prod_bijective _ (Group.mulLeft_bijective τ) _ _ fun σ => ?_
    rw [spike_map, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have hh := congrArg (fun P : E[X] => P.coeff i) he
  rw [Polynomial.coeff_map] at hh
  exact hh

def spikeNorm (a z : E) : K[X] := (spikeOrbit_lift K a z).choose

theorem spikeNorm_eval (a z b : E) :
    aeval b (spikeNorm K a z) = ∏ σ : Gal(E/K), if b = σ a then σ z else 1 := by
  rw [aeval_def, ← Polynomial.eval_map, spikeNorm, (spikeOrbit_lift K a z).choose_spec, spikeOrbit, eval_prod]
  simp only [spike_eval]

theorem spikeNorm_mul (a z w b : E) :
    aeval b (spikeNorm K a (z*w)) = aeval b (spikeNorm K a z * spikeNorm K a w) := by
  rw [map_mul, spikeNorm_eval, spikeNorm_eval, spikeNorm_eval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  split <;> simp

theorem spikeNorm_diag (a z : E) :
    aeval a (spikeNorm K a z) =
      ∏ τ : MulAction.stabilizer Gal(E/K) a, (τ.val z) := by
  rw [spikeNorm_eval, ← Finset.prod_filter]
  refine Finset.prod_subtype _ (p := fun σ => σ ∈ MulAction.stabilizer Gal(E/K) a) ?_
    (fun σ : Gal(E/K) => σ z)
  intro σ
  rw [mem_filter, MulAction.mem_stabilizer_iff, and_iff_right (mem_univ _)]
  exact eq_comm

theorem spikeNorm_surjective (a x : E) (h : ∀ σ : Gal(E/K), σ a = a → σ x = x) :
    ∃ z : E, aeval a (spikeNorm K a z) = x := by
  let H := MulAction.stabilizer Gal(E/K) a
  have he : ∀ σ : H, σ • x = x := fun σ => h σ.val σ.property
  obtain ⟨z, hz⟩ := fixed_norm_surjective he
  exact ⟨z, (spikeNorm_diag K a z).trans hz⟩

end

/- Decompose the character after extending the ground field. -/

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

def piece (χ : MulChar (AdjoinRoot g) ℂ) (a z : E) : ℂ :=
  χ (AdjoinRoot.mk g (spikeNorm K a z))

theorem piece_one (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits) (a : E) :
    piece χ a 1 = 1 := by
  have ht : AdjoinRoot.mk g (spikeNorm K a 1) = AdjoinRoot.mk g 1 := by
    apply mk_eq_by_roots hg hs he
    intro x _
    simp [spikeNorm_eval]
  rw [piece, ht, map_one, map_one]

theorem piece_mul (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (a z w : E) : piece χ a (z*w) = piece χ a z * piece χ a w := by
  have ht := mk_eq_by_roots hg hs he (fun b _ => spikeNorm_mul K a z w b)
  rw [piece, ht, map_mul, map_mul]
  rfl

omit [Fintype K] in
theorem piece_zero (χ : MulChar (AdjoinRoot g) ℂ) {a : E} (ha : a ∈ splitRoots E g) :
    piece χ a 0 = 0 := by
  apply MulChar.map_nonunit
  intro hu
  apply eval_ne_of_unit hu ha
  rw [spikeNorm_eval]
  exact Finset.prod_eq_zero (mem_univ 1) (by simp)

theorem piece_ne_zero (χ : MulChar (AdjoinRoot g) ℂ)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (a : E) {z : E} (hz : z ≠ 0) : piece χ a z ≠ 0 := by
  intro h
  have ht := piece_mul χ hg hs he a z z⁻¹
  rw [mul_inv_cancel₀ hz, piece_one χ hg hs he, h, zero_mul] at ht
  exact one_ne_zero ht

theorem piece_decomp (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic)
    (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits) (x : E) :
    χ (AdjoinRoot.mk g (orbitPoly K x)) = ∏ a ∈ splitRoots E g, piece χ a (a-x) := by
  unfold piece
  rw [← map_prod, ← map_prod]
  refine congrArg χ (mk_eq_by_roots hg hs he fun y hy => ?_)
  rw [map_prod, aeval_def, ← Polynomial.eval_map, orbitPoly_map, eval_prod]
  simp only [spikeNorm_eval]
  rw [Finset.prod_comm (s:=splitRoots E g) (t:=univ)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have heq (a : E) : (y = σ a) ↔ a = σ⁻¹ y := by
    constructor
    · rintro rfl
      rw [← AlgEquiv.mul_apply, inv_mul_cancel]
      rfl
    · rintro rfl
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]
      rfl
  simp_rw [heq]
  rw [Finset.prod_ite_eq', ite_eq_left (sigma_splitRoots hy σ⁻¹), map_sub,
    ← AlgEquiv.mul_apply, mul_inv_cancel, eval_sub, eval_X, eval_C]
  rfl

end

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

omit [Fintype K] in
theorem inverse_value (a : E) (f : K[X]) :
    ∃ z : E, aeval a (spikeNorm K a z) = (aeval a f)⁻¹ := by
  apply spikeNorm_surjective
  intro σ hσ
  rw [map_inv₀, ← sigma_eval, hσ]

omit [Fintype K] in
theorem spike_off {a b : E} (f : K[X]) {z : E}
    (hz : aeval a (spikeNorm K a z) = (aeval a f)⁻¹)
    (hb : aeval b f = 1) : aeval b (spikeNorm K a z) = 1 := by
  by_cases h : ∃ σ : Gal(E/K), σ a = b
  · obtain ⟨σ, rfl⟩ := h
    rw [sigma_eval, hz, map_inv₀, ← sigma_eval, hb, inv_one]
  · rw [spikeNorm_eval]
    exact Finset.prod_eq_one fun σ _ => ite_eq_right fun he => h ⟨σ, he.symm⟩

theorem support_induction (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic)
    (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    (ht : ∀ a ∈ splitRoots E g, ∀ z : E, z ≠ 0 → piece χ a z = 1)
    (S : Finset E) (hS : S ⊆ splitRoots E g) (f : K[X])
    (hf : χ (AdjoinRoot.mk g f) ≠ 0)
    (houtside : ∀ x ∈ splitRoots E g, x ∉ S → aeval x f = 1) :
    χ (AdjoinRoot.mk g f) = 1 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hu : AdjoinRoot.mk g f = AdjoinRoot.mk g 1 := by
      refine mk_eq_by_roots hg hs he (fun x hx => ?_)
      rw [houtside x hx (notMem_empty x), map_one]
    rw [hu, map_one, map_one]
  | @insert a S ha ih =>
    have hsa := hS (mem_insert_self a S)
    have hunit : IsUnit (AdjoinRoot.mk g f) := by
      by_contra hc
      exact hf (MulChar.map_nonunit χ hc)
    have hf0 := eval_ne_of_unit hunit hsa
    obtain ⟨z, hz⟩ := inverse_value a f
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, spikeNorm_eval, Finset.prod_eq_zero (mem_univ 1) (by simp)] at hz
      exact (inv_ne_zero hf0) hz.symm
    have hc : χ (AdjoinRoot.mk g (f * spikeNorm K a z)) = χ (AdjoinRoot.mk g f) := by
      rw [map_mul, map_mul, show χ (AdjoinRoot.mk g (spikeNorm K a z)) = 1 from ht a hsa z hz0,
        mul_one]
    rw [← hc]
    refine ih (fun b hb => hS (mem_insert_of_mem hb)) _ (hc ▸ hf) ?_
    intro b hb hbs
    rw [map_mul]
    by_cases h : b = a
    · rw [h, hz, mul_inv_cancel₀ hf0]
    have hb1 := houtside b hb (by simp [h, hbs])
    rw [hb1, spike_off f hz hb1, one_mul]

theorem piece_nontrivial (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ a ∈ splitRoots E g, ∃ z : E, z ≠ 0 ∧ piece χ a z ≠ 1 := by
  by_contra! h
  apply hχ
  ext u
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot g)
  have hu : χ (AdjoinRoot.mk g f) ≠ 0 := by
    rw [hf]
    exact (u.isUnit.map χ).ne_zero
  rw [MulChar.one_apply u.isUnit, ← hf]
  exact support_induction χ hg hs he h _ (Finset.Subset.refl _) f hu
    fun x hx hh => (hh hx).elim

end

section

section Order
variable {ι : Type} {A : Finset ι} {y : ι → ℂ}

theorem common_order {B : ℕ} (hB : 0 < B)
    (hpow : ∀ i ∈ A, y i ^ B = 1) (hne : ∃ i ∈ A, y i ≠ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧ (∀ i ∈ A, y i ^ d = 1) ∧
      ∀ N : ℕ, (∀ i ∈ A, y i ^ N = 1) → d ∣ N := by
  let P := fun d : ℕ => 0 < d ∧ ∀ i ∈ A, y i ^ d = 1
  have ex : ∃ d, P d := ⟨B, hB, hpow⟩
  let d := Nat.find ex
  have hd : P d := Nat.find_spec ex
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := Nat.le_antisymm (by omega) hd.1
    obtain ⟨i, hi, hy⟩ := hne
    have hi' := hd.2 i hi
    rw [hd1, pow_one] at hi'
    exact hy hi'
  refine ⟨d, hd2, Nat.find_min' ex ⟨hB, hpow⟩, hd.2, ?_⟩
  intro N hN
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra h
  apply Nat.find_min ex (Nat.mod_lt N hd.1)
  refine ⟨Nat.pos_of_ne_zero h, ?_⟩
  intro i hi
  have hh := hN i hi
  nth_rw 1 [← Nat.mod_add_div N d] at hh
  rwa [pow_add, pow_mul, hd.2 i hi, one_pow, mul_one] at hh

theorem phase_vector {B N : ℕ} (hB : 0 < B)
    (hpow : ∀ i ∈ A, y i ^ B = 1) (hN : ∀ i ∈ A, y i ^ N = 1)
    (hne : ∃ i ∈ A, y i ≠ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ B ∧ d ∣ N ∧ ∃ (ζ : ℂ) (e : ι → ℕ),
      IsPrimitiveRoot ζ d ∧ Nat.gcd d (A.gcd e) = 1 ∧
      ∀ a ∈ A, 1 ≤ e a ∧ e a ≤ d ∧ y a = ζ ^ e a := by
  obtain ⟨d, hd, hb, hy, hmin⟩ := common_order hB hpow hne
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ d
  have hc (a : ι) : ∃ j : ℕ, a ∈ A → 1 ≤ j ∧ j ≤ d ∧ y a = ζ^j := by
    by_cases ha : a ∈ A
    · obtain ⟨j, hj, hj'⟩ := hζ.eq_pow_of_pow_eq_one (hy a ha)
      by_cases hz : j = 0
      · rw [hz, pow_zero] at hj'
        exact ⟨d, fun _ => ⟨by omega, le_rfl, hj'.symm.trans hζ.pow_eq_one.symm⟩⟩
      · exact ⟨j, fun _ => ⟨by omega, hj.le, hj'.symm⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose e he using hc
  refine ⟨d, hd, hb, hmin _ hN, ζ, e, hζ, ?_, he⟩
  let t := Nat.gcd d (A.gcd e)
  have htd : t ∣ d := Nat.gcd_dvd_left _ _
  have ht := Nat.pos_of_dvd_of_pos htd (show 0 < d by omega)
  have hdiv : d ∣ d / t := by
    apply hmin
    intro a ha
    have hta : t ∣ e a := (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd ha)
    obtain ⟨l, hl⟩ := hta
    have hid : e a * (d / t) = d*l := by
      rw [hl, mul_right_comm, Nat.mul_div_cancel' htd]
    rw [(he a ha).2.2, ← pow_mul, hid, pow_mul, hζ.pow_eq_one, one_pow]
  have htd' : t = 1 := by
    have hed := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) htd) ht) hdiv
    have hdt := (Nat.le_div_iff_mul_le ht).mp hed
    have hle : t ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hdt) (by omega : 0 < d)
    omega
  exact htd'

end Order

end

section

variable {K : Type} [Field K] [Fintype K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

omit [Fintype K] [Algebra K E] [Module.Finite K E] in
theorem cyclic_base (E : Type) [Field E] [Fintype E] :
    ∃ u : E, IsPrimitiveRoot u (Fintype.card E - 1) ∧
      ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α:=Eˣ)
  refine ⟨u, IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_), ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units]
  · intro z hz
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hu (Units.mk0 z hz)))
    exact ⟨k, by rw [← Units.val_pow_eq_pow_val, hk]; rfl⟩

theorem piece_pow (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) (a z : E) (n : ℕ) :
    piece χ a (z^n) = piece χ a z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, piece_one χ hg hs he]
  | succ n ih => rw [pow_succ, piece_mul χ hg hs he, ih, pow_succ]

theorem piece_uniform (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) (a : E) {z : E} (hz : z ≠ 0)
    [Fintype (AdjoinRoot g)] :
    piece χ a z ^ (Fintype.card (AdjoinRoot g)ˣ) = 1 := by
  have hu : IsUnit (AdjoinRoot.mk g (spikeNorm K a z)) := by
    by_contra h
    exact piece_ne_zero χ hg hs he a hz (MulChar.map_nonunit χ h)
  obtain ⟨u, hu⟩ := hu
  rw [piece, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]

theorem piece_phases [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    {u : E} (hu : IsPrimitiveRoot u (Fintype.card E - 1))
    (hgen : ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ Fintype.card (AdjoinRoot g)ˣ ∧ d ∣ Fintype.card E - 1 ∧
      ∃ (ζ : ℂ) (e : E → ℕ), IsPrimitiveRoot ζ d ∧ Nat.gcd d ((splitRoots E g).gcd e) = 1 ∧
        ∀ a ∈ splitRoots E g, 1 ≤ e a ∧ e a ≤ d ∧ piece χ a u = ζ ^ e a := by
  have hu0 := hu.ne_zero (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
  refine phase_vector (y:=fun a => piece χ a u) Fintype.card_pos
    (fun i _ => piece_uniform χ hg hs he i hu0) ?_ ?_
  · intro a _
    rw [← piece_pow χ hg hs he, hu.pow_eq_one, piece_one χ hg hs he]
  · obtain ⟨a, ha, z, hz, hc⟩ := piece_nontrivial hg hs he hχ
    obtain ⟨j, rfl⟩ := hgen z hz
    refine ⟨a, ha, ?_⟩
    intro h
    rw [piece_pow χ hg hs he, h, one_pow] at hc
    exact hc rfl

def evalFactors (A : Finset E) (e : E → ℕ) (x : E) := ∏ a ∈ A, (x-a) ^ e a

def evaluateChars (χ : MulChar (AdjoinRoot g) ℂ) (x : E) :=
  ∏ a ∈ splitRoots E g, piece χ a (x-a)

omit [Fintype E] in
theorem evalFactors_nonzero {A : Finset E} {e : E → ℕ} (he : ∀ a ∈ A, 1 ≤ e a) (x : E) :
    evalFactors A e x ≠ 0 ↔ x ∉ A := by
  constructor
  · exact fun hn hx => hn (Finset.prod_eq_zero hx (by rw [sub_self, zero_pow
      (show e x ≠ 0 from Nat.one_le_iff_ne_zero.mp (he x hx))]))
  · intro hx
    exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (sub_ne_zero.mpr
      (fun h => hx (h ▸ ha)))

theorem phases_at (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) {u : E}
    (hgen : ∀ z : E, z ≠ 0 → ∃ j : ℕ, u^j = z)
    {ζ : ℂ} {e : E → ℕ} (hv : ∀ a ∈ splitRoots E g, piece χ a u = ζ ^ e a)
    {x : E} (hx : x ∉ splitRoots E g) :
    ∃ t : ℕ, evalFactors (splitRoots E g) e x = u^t ∧ evaluateChars χ x = ζ^t := by
  have hp (a : E) : ∃ i : ℕ, a ∈ splitRoots E g → u^i = x-a := by
    by_cases ha : a ∈ splitRoots E g
    · obtain ⟨i, hi⟩ := hgen (x-a) (sub_ne_zero.mpr (fun h => hx (h ▸ ha)))
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose j hj using hp
  refine ⟨∑ a ∈ splitRoots E g, j a * e a, ?_, ?_⟩
  · rw [evalFactors, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun a ha => by rw [pow_mul, hj a ha]
  · rw [evaluateChars, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← hj a ha, piece_pow χ hg hs he, hv a ha, mul_comm, pow_mul]

omit [Fintype K] in
theorem evaluateChars_zero (χ : MulChar (AdjoinRoot g) ℂ) {x : E} (hx : x ∈ splitRoots E g) :
    evaluateChars χ x = 0 := by
  exact Finset.prod_eq_zero hx (by rw [sub_self, piece_zero χ hx])

theorem orbit_norm_sum (χ : MulChar (AdjoinRoot g) ℂ) (hg : g.Monic) (hs : Squarefree g)
    (he : (g.map (algebraMap K E)).Splits) :
    ‖∑ x : E, χ (AdjoinRoot.mk g (orbitPoly K x))‖ = ‖∑ x : E, evaluateChars χ x‖ := by
  let c := ∏ a ∈ splitRoots E g, piece χ a (-1)
  have hc : c^2 = 1 := by
    unfold c
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun a _ => by
      rw [← piece_pow χ hg hs he, neg_one_sq, piece_one χ hg hs he]
  have h (x : E) :
      χ (AdjoinRoot.mk g (orbitPoly K x)) = c * evaluateChars χ x := by
    rw [piece_decomp χ hg hs he, evaluateChars, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [← piece_mul χ hg hs he, neg_one_mul, neg_sub]
  simp_rw [h]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_eq_one_of_pow_eq_one hc (by decide), one_mul]

end

section

section

variable {E : Type} [Field E] [Fintype E] {d : ℕ}

omit [Fintype E] in
theorem power_class {w : E} {ζ : ℂ} (hw : IsPrimitiveRoot w d)
    (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (t : ℕ) :
    ∃ i < d, w^t = w^i ∧ ζ^t = ζ^i := by
  have hw' := IsPrimitiveRoot.iff_orderOf.mp hw
  have hζ' := IsPrimitiveRoot.iff_orderOf.mp hζ
  refine ⟨t % d, Nat.mod_lt t hd, ?_, ?_⟩
  · rw [← hw', pow_mod_orderOf]
  · rw [← hζ', pow_mod_orderOf]

def powerCoset (F : E → E) (N : ℕ) (c : E) : Finset E :=
  Finset.univ.filter fun x => F x ≠ 0 ∧ (F x)^N = c

theorem coset_indicator {F : E → E} {N : ℕ} {w : E} (hw : IsPrimitiveRoot w d)
    {x : E} (hx : F x ≠ 0) {j : ℕ} (hj : j < d) (hc : F x ^ N = w ^ j)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then f i else 0) = f j := by
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr hj)]
  · exact ite_eq_left (mem_filter.mpr ⟨mem_univ _, hx, hc⟩)
  · intro i hi hne
    apply ite_eq_right
    intro hm
    have h := (mem_filter.mp hm).2.2
    exact hne (hw.pow_inj (mem_range.mp hi) hj (h.symm.trans hc))

theorem coset_grouping {F : E → E} {N : ℕ} {w : E} (hw : IsPrimitiveRoot w d)
    (A : Finset E) (hf : ∀ x, F x ≠ 0 ↔ x ∉ A)
    (Y : E → ℂ) (hzero : ∀ x ∈ A, Y x = 0) (ζ : ℂ)
    (ht : ∀ x ∉ A, ∃ i < d, F x ^ N = w^i ∧ Y x = ζ^i) :
    let counts := fun i : ℕ => (powerCoset F N (w^i)).card
    (∑ i ∈ range d, counts i) + A.card = Fintype.card E ∧
      ∑ x : E, Y x = ∑ i ∈ range d, (counts i : ℂ) * ζ^i := by
  intro counts
  have htotal (x : E) :
      (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then 1 else 0) + (if x ∈ A then 1 else 0) =
        (1:ℕ) := by
    by_cases hx : x ∈ A
    · simp [powerCoset, hf, hx]
    · obtain ⟨i, hi, hc, _⟩ := ht x hx
      rw [coset_indicator hw ((hf x).mpr hx) hi hc (fun _ => (1:ℕ)), ite_eq_right hx, add_zero]
  have hex (x : E) :
      (∑ i ∈ range d, if x ∈ powerCoset F N (w^i) then ζ^i else 0) = Y x := by
    by_cases hx : x ∈ A
    · simp [powerCoset, hf, hx, hzero x hx]
    · obtain ⟨i, hi, hc, he⟩ := ht x hx
      rw [coset_indicator hw ((hf x).mpr hx) hi hc (fun i => ζ^i), he]
  constructor
  · have hb := Finset.sum_congr (s₁ := univ) rfl (fun x _ => htotal x)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hb
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, counts] using hb
  · simp_rw [← hex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]

end

theorem coset_sum_bound {d m Q : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (hd : 2 ≤ d)
    (counts : ℕ → ℕ) (htotal : (∑ i ∈ range d, counts i) + m = Q)
    {H : ℝ} (hu : ∀ i ∈ range d, (counts i : ℝ) ≤ (Q:ℝ)/d + H) :
    ‖∑ i ∈ range d, (counts i : ℂ) * ζ^i‖ ≤ d * H + m := by
  let B := (Q:ℝ)/d + H
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have he : (∑ i ∈ range d, (counts i : ℂ) * ζ^i) =
      ∑ i ∈ range d, ((counts i : ℂ) - B) * ζ^i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hζ.geom_sum_eq_zero hd, mul_zero, sub_zero]
  have ht : (∑ i ∈ range d, (counts i:ℝ)) + m = Q := by exact_mod_cast htotal
  rw [he]
  calc
    _ ≤ ∑ i ∈ range d, ‖((counts i : ℂ) - B) * ζ^i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range d, (B - counts i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_mul, norm_pow, hn, one_pow, mul_one, norm_sub_rev,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hu i hi))]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      unfold B
      rw [mul_add, mul_div_cancel₀ _ hd0]
      linarith only [ht]

def stepLimit (m B : ℕ) : ℕ := 100 * (m*B+2)^2 * B^2

def stepError (m B : ℕ) : ℕ := 8 * (m*B+2)^2 * B + m*B + 2

def stepCost (m B : ℕ) : ℝ := B * (stepError m B : ℝ) + m

theorem stepCost_nonneg (m B : ℕ) : 0 ≤ stepCost m B := by
  unfold stepCost
  positivity

theorem bound_directed {E : Type} [Field E] [Fintype E] {p k : ℕ} [CharP E p]
    (hp : p.Prime) (hk : 1 ≤ k) (hc : Fintype.card E = p^(2*k))
    (A : Finset E) {B d : ℕ} (hbd : stepLimit A.card B ≤ p^k)
    (hd : 2 ≤ d) (hB : d ≤ B) (hdN : d ∣ Fintype.card E - 1)
    {u : E} (hu : IsPrimitiveRoot u (Fintype.card E - 1))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    {e : E → ℕ} (hgcd : Nat.gcd d (A.gcd e) = 1) (he : ∀ a ∈ A, 1 ≤ e a ∧ e a ≤ d)
    (Y : E → ℂ) (hzero : ∀ x ∈ A, Y x = 0)
    (ht : ∀ x ∉ A, ∃ t : ℕ, evalFactors A e x = u^t ∧ Y x = ζ^t) :
    ‖∑ x : E, Y x‖ ≤ stepCost A.card B * (p:ℝ)^k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let N := (Fintype.card E - 1) / d
  let w := u ^ N
  have hw : IsPrimitiveRoot w d :=
    hu.pow (Nat.sub_pos_of_lt Fintype.one_lt_card) (Nat.div_mul_cancel hdN).symm
  have hclass (x : E) (hx : x ∉ A) :
      ∃ i < d, evalFactors A e x ^ N = w^i ∧ Y x = ζ^i := by
    obtain ⟨t, htx, hty⟩ := ht x hx
    rw [htx, hty, ← pow_mul, Nat.mul_comm, pow_mul]
    exact power_class hw hζ (by omega) t
  have hh := coset_grouping (N:=N) hw A (evalFactors_nonzero (e:=e)
    (fun a ha => (he a ha).1)) Y hzero ζ hclass
  dsimp only at hh
  rw [hh.2]
  let T := stepError A.card B
  have hcap (i : ℕ) (_ : i ∈ range d) :
      ((powerCoset (evalFactors A e) N (w^i)).card : ℝ) ≤
      (Fintype.card E : ℝ)/d + (T : ℝ) * (p:ℝ)^k := by
    have hD : stepLimit A.card d ≤ stepLimit A.card B := by unfold stepLimit; gcongr
    have hT : stepError A.card d ≤ T := by unfold T stepError; gcongr
    have ha := Stepanov.finite_coset_bound hp hk hc d hd (by rwa [← hc])
      A e (fun a ha => (he a ha).2) hgcd (hD.trans hbd) (w^i)
    unfold powerCoset evalFactors N
    rw [hc, Nat.cast_pow]
    apply ha.trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by positivity))
  refine (coset_sum_bound hζ hd _ hh.1 hcap).trans ?_
  unfold stepCost
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by positivity))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hp.pos : 1 ≤ (p:ℝ))))

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {E : Type} [Field E] [Fintype E]
  [Algebra K E] [Module.Finite K E] {g : K[X]}

theorem psi_orbit (χ : MulChar (AdjoinRoot g) ℂ) {s : ℕ} (hr : Module.finrank K E = s) :
    psi χ s = ∑ x : E, χ (AdjoinRoot.mk g (orbitPoly K x)) := by
  subst s
  rw [← Finset.sum_fiberwise_of_maps_to' (s:=univ (α:=E)) (g:=orbitPoly K)
    (t:=mon (Module.finrank K E)) (fun x _ => orbit_mem K x) (fun f => χ (AdjoinRoot.mk g f))]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← orbitFiber_eq K E _ hf, Complex.ofReal_natCast]
  rfl

theorem psi_split_bound [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    (hg : g.Monic) (hs : Squarefree g) (he : (g.map (algebraMap K E)).Splits)
    {s : ℕ} (hr : Module.finrank K E = s)
    {p k : ℕ} [CharP E p] (hp : p.Prime) (hk : 1 ≤ k) (hc : Fintype.card E = p^(2*k))
    (hbd : stepLimit g.natDegree (Fintype.card (AdjoinRoot g)ˣ) ≤ p^k) :
    ‖psi χ s‖ ≤ stepCost g.natDegree (Fintype.card (AdjoinRoot g)ˣ) * (p:ℝ)^k := by
  rw [psi_orbit χ hr, orbit_norm_sum χ hg hs he]
  obtain ⟨u, hu, hgen⟩ := cyclic_base E
  obtain ⟨d, hd, hb, hdN, ζ, e, hζ, hgcd, hval⟩ := piece_phases hχ hg hs he hu hgen
  have hA := splitRoots_card hs he
  rw [← hA] at hbd ⊢
  exact bound_directed hp hk hc (splitRoots E g) hbd hd hb hdN hu hζ hgcd
    (fun a ha => ⟨(hval a ha).1, (hval a ha).2.1⟩) _
    (fun _ => evaluateChars_zero χ)
    (fun _ => phases_at χ hg hs he hgen (fun a ha => (hval a ha).2.2))

theorem psi_on_multiples [Fintype (AdjoinRoot g)] {χ : MulChar (AdjoinRoot g) ℂ}
    (hχ : χ ≠ 1) (hg : g.Monic) (hs : Squarefree g) {r : ℕ}
    (hr : 0 < r) (hrg : Module.finrank K g.SplittingField ∣ 2*r)
    (hrb : stepLimit g.natDegree (Fintype.card (AdjoinRoot g)ˣ) ≤ r) :
    ‖psi χ (2*r)‖ ≤ stepCost g.natDegree (Fintype.card (AdjoinRoot g)ˣ) *
      Real.sqrt (Fintype.card K)^(2*r) := by
  obtain ⟨p, hchar, b, hp, hq⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (2*r) := ⟨by omega⟩
  let L := FiniteField.Extension K p (2*r)
  let _ := Fintype.ofFinite L
  let _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hL : Module.finrank K L = 2*r := FiniteField.finrank_extension K p _
  have hsplit : (g.map (algebraMap K L)).Splits := by
    obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
      (show Module.finrank K g.SplittingField ∣ Module.finrank K L from by rwa [hL])
    exact (SplittingField.splits g).of_algHom i
  let k := (b : ℕ)*r
  have hk : 1 ≤ k := Nat.mul_pos b.2 hr
  have hc : Fintype.card L = p^(2*k) := by
    rw [Module.card_eq_pow_finrank (K:=K), hL, hq, ← pow_mul]
    congr 1
    unfold k
    ring
  have hk' : r ≤ k := Nat.le_mul_of_pos_left _ b.2
  have hb := hrb.trans (hk'.trans (Nat.lt_pow_self hp.one_lt).le)
  have hh := psi_split_bound hχ hg hs hsplit hL hp hk hc hb
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), hq, Nat.cast_pow, ← pow_mul]
  exact hh

theorem psi_ray {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (hg : g.Monic)
    (hs : Squarefree g) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℕ, 1 ≤ s → ‖psi χ (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s) := by
  let _ := quotientFintype hg
  let B := Fintype.card (AdjoinRoot g)ˣ
  let t := Module.finrank K g.SplittingField
  let H := stepLimit g.natDegree B
  have ht : 0 < t := Module.finrank_pos
  let L := (H+1) * t
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos _) ht
  refine ⟨2*L, by omega, stepCost g.natDegree B, stepCost_nonneg _ _, ?_⟩
  intro s hs'
  rw [mul_assoc 2 L s]
  apply psi_on_multiples hχ hg hs (Nat.mul_pos hL hs')
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left t _) s) _
  · exact (Nat.le_succ H).trans ((Nat.le_mul_of_pos_right _ ht).trans
      (Nat.le_mul_of_pos_right _ hs'))

end

/- Use the estimate along a ray to bound every power sum. -/

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

def twistPoly (χ : MulChar (AdjoinRoot g) ℂ) : ℂ[X] :=
  ∑ k ∈ range g.natDegree, C (charCoeff χ k) * X^k

theorem twist_coeff (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (k : ℕ) :
    (twistPoly χ).coeff k = charCoeff χ k := by
  simp only [twistPoly, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, mem_range]
  split
  · rfl
  · exact (coeff_vanish hg hχ (by omega)).symm

theorem psi_powers (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree - 1, ∃ α : Fin r → ℂ,
      ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n := by
  have h0 : (twistPoly χ).coeff 0 = 1 := (twist_coeff hg hχ 0).trans (coeff_zero χ)
  obtain ⟨r, hr, α, hα⟩ := factor_polynomial h0
  have hb : r ≤ g.natDegree - 1 := by
    rw [hr, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [twist_coeff hg hχ, coeff_vanish hg hχ (by omega)]
  refine ⟨r, hb, α, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n =>
      have hm := newton_identity hα n
      simp only [twist_coeff hg hχ] at hm
      rw [← tw_log_derivative, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Nat.sub_self, coeff_zero, mul_one, mul_one] at hm
      have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
          psi χ k * charCoeff χ (n+1-k) = powers α k * charCoeff χ (n+1-k) := by
        rw [mem_Icc] at hk
        rw [ih k (by omega) hk.1]
      rw [Finset.sum_congr rfl ht] at hm
      exact (add_left_cancel hm).symm

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

theorem psi_of_ray (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℕ, 1 ≤ s → ‖psi χ (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖psi χ n‖ ≤ ((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n := by
  obtain ⟨r, hr, α, hα⟩ := psi_powers hg hχ
  have hh (s : ℕ) (hs : 1 ≤ s) : ‖powers α (d*s)‖ ≤ C * Real.sqrt (Fintype.card K)^(d*s) :=
    (hα _ (Nat.mul_pos hd hs)) ▸ h s hs
  have he := ray_poles hd hC (by positivity) hh
  rw [hα _ hn]
  exact (bound_powers he _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))

end

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a b : K[X]}

theorem weil_psi (hg : g.Monic) (hs : Squarefree g) {χ : MulChar (AdjoinRoot g) ℂ}
    (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖psi χ n‖ ≤ ((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n := by
  obtain ⟨d, hd, C, hC, h⟩ := psi_ray hχ hg hs
  exact psi_of_ray hg hχ hd hC h n hn

theorem weil_pair (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (hb : IsCoprime b g) {n : ℕ} (hn : 1 ≤ n) :
    |ap n g a - ap n g b| ≤ 2 * (((g.natDegree-1:ℕ):ℝ) * Real.sqrt (Fintype.card K)^n) :=
  pair_of_psi hg ha hb n (by positivity) (fun _ hχ => weil_psi hg hs hχ hn)

end

end

end GammaProg.RH

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Nine
section
/- Data -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical

namespace GammaProg
open RH

variable {K : Type} [Field K]

def mu (F : K[X]) : ℝ :=
  if Squarefree F then (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0

variable [Fintype K] [DecidableEq K]

def G (d : ℕ) (Y : K[X]) := ∑ J ∈ (mon d).filter (fun J => J ∣ Y), mu (Y / J)

def unitsAt (g : K[X]) := (mon g.natDegree).filter (fun Y => IsCoprime Y g)

def phi (g : K[X]) := (unitsAt g).card

def total (n d : ℕ) (g : K[X]) :=
  ∑ Y ∈ (mon n).filter (fun Y => IsCoprime Y g), G d Y

def mean (n d : ℕ) (g : K[X]) := total n d g / (phi g : ℝ)

def prog (n d : ℕ) (g a : K[X]) :=
  ∑ Y ∈ (mon n).filter (fun Y => g ∣ Y - a), G d Y

def budget (q : ℝ) (n m d : ℕ) := 2 * ((m.choose d : ℝ) * (n+m-2).choose (2*m-2) +
  Real.sqrt q * (m-1).choose d * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))

lemma mon_eq (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    @mon K _ _ _ = fun n : ℕ => (univ : Finset (Fin n → K)).image
      (fun a => (X : K[X])^n + ∑ i : Fin n, C (a i) * X ^ i.val) := by
  funext n
  rw [mon,low,image_image]
  rfl

variable {g a : K[X]} {n m d : ℕ}

def unitEquiv (hg : g.Monic) : ↥(unitsAt g) ≃ (AdjoinRoot g)ˣ :=
  Equiv.ofBijective (fun x =>
    (mk_unit_iff.mpr (mem_filter.mp x.property).2).unit) (by
      constructor
      · intro a b he
        exact Subtype.ext (mk_monic_inj hg (mem_filter.mp a.property).1
          (mem_filter.mp b.property).1 (congrArg Units.val he))
      · intro u
        obtain ⟨x,hx⟩ := (mk_monic_equiv hg).surjective (u : AdjoinRoot g)
        change AdjoinRoot.mk g x.val = ↑u at hx
        have hu := mk_unit_iff.mp (hx ▸ u.isUnit : IsUnit (AdjoinRoot.mk g x.val))
        exact ⟨⟨x.val,mem_filter.mpr ⟨x.property,hu⟩⟩,Units.ext hx⟩)

lemma phi_eq_card (hg : g.Monic) [Fintype (AdjoinRoot g)]
    [Fintype (MulChar (AdjoinRoot g) ℂ)] :
    phi g = Fintype.card (MulChar (AdjoinRoot g) ℂ) := by
  rw [← Nat.card_eq_fintype_card,MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    ← Nat.card_congr (unitEquiv hg),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

lemma phi_pos (hg : g.Monic) : 0 < phi g := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  rw [phi_eq_card hg]
  exact Fintype.card_pos

lemma sum_prog (hg : g.Monic) (n d : ℕ) :
    (∑ a ∈ unitsAt g, prog n d g a) = total n d g := by
  unfold prog total
  simp_rw [sum_filter (s := mon n)]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : IsCoprime y g
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (mk_monic_equiv hg).surjective (AdjoinRoot.mk g y)
    change AdjoinRoot.mk g a.val = AdjoinRoot.mk g y at ha
    have hu := mk_unit_iff.mp (ha ▸ mk_unit_iff.mpr h : IsUnit (AdjoinRoot.mk g a.val))
    rw [sum_eq_single_of_mem a.val (show a.val ∈ unitsAt g from mem_filter.mpr ⟨a.property,hu⟩),
      ite_eq_left (AdjoinRoot.mk_eq_mk.mp ha.symm)]
    intro b hb hne
    exact ite_eq_right fun hd => hne (mk_monic_inj hg (mem_filter.mp hb).1 a.property
      ((AdjoinRoot.mk_eq_mk.mpr hd).symm.trans ha.symm))
  rw [ite_eq_right h]
  refine sum_eq_zero fun b hb => ite_eq_right fun hd => h (mk_unit_iff.mp ?_)
  rw [AdjoinRoot.mk_eq_mk.mpr hd]
  exact mk_unit_iff.mpr (mem_filter.mp hb).2
end GammaProg
end
end

/- Reduction -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n d : ℕ} {B : ℝ}

lemma centered_range (hg : g.Monic) (ha : IsCoprime a g)
    (h : ∀ a : K[X], IsCoprime a g → |prog n d g a| ≤ B) :
    |prog n d g a - mean n d g| ≤ 2*B := by
  have hp : 0 < (phi g : ℝ) := Nat.cast_pos.mpr (phi_pos hg)
  have ht : |mean n d g| ≤ B := by
    rw [mean,abs_div,abs_of_pos hp,div_le_iff₀ hp,← sum_prog hg,mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold phi
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun b hb => h _ (mem_filter.mp hb).2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h a ha) ht)

def tw (χ : MulChar (AdjoinRoot g) ℂ) (n d : ℕ) :=
  ∑ y ∈ mon n, (G d y : ℂ)*χ (AdjoinRoot.mk g y)

def phase (χ : MulChar (AdjoinRoot g) ℂ) (a : K[X]) :=
  χ (Ring.inverse (AdjoinRoot.mk g a))

-- Orthogonality in the form used by the logarithmic derivative estimate in Progressions.
lemma invert [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]
    (hg : g.Monic) (ha : IsCoprime a g) (n d : ℕ) :
    (∑ χ : MulChar (AdjoinRoot g) ℂ, phase χ a * tw χ n d) =
      (phi g : ℂ) * (prog n d g a : ℂ) := by
  unfold phase tw prog
  rw [phi_eq_card hg]
  simp only [Finset.mul_sum,Finset.sum_filter,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm _ (G d y : ℂ),← Finset.mul_sum,
    orthogonal (mk_unit_iff.mpr ha),AdjoinRoot.mk_eq_mk]
  split <;> simp [mul_comm]

lemma trivial_char (ha : IsCoprime a g) (n d : ℕ) :
    phase (1 : MulChar (AdjoinRoot g) ℂ) a * tw (g := g) 1 n d = (total n d g : ℂ) := by
  have h : IsUnit (Ring.inverse (AdjoinRoot.mk g a)) :=
    isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
  rw [phase,MulChar.one_apply h,one_mul,tw,total,sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hc : IsCoprime y g
  · rw [ite_eq_left hc,MulChar.one_apply (mk_unit_iff.mpr hc),mul_one]
  rw [ite_eq_right hc,MulChar.map_nonunit _ (mt mk_unit_iff.mp hc),mul_zero,Complex.ofReal_zero]

lemma center_tw [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]
    (hg : g.Monic) (ha : IsCoprime a g) (n d : ℕ) :
    (∑ χ ∈ (univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1, phase χ a * tw χ n d) =
       (phi g : ℂ) * ((prog n d g a - mean n d g : ℝ) : ℂ) := by
  have hp : (phi g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (phi_pos hg).ne'
  rw [sum_erase_eq_sub (mem_univ _),invert hg ha,trivial_char ha,
    mean,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    mul_sub,mul_div_cancel₀ _ hp]

theorem reduction (hg : g.Monic) (ha : IsCoprime a g) (hB : 0 ≤ B)
    (hb : ∀ χ : MulChar (AdjoinRoot g) ℂ, χ ≠ 1 → ‖tw χ n d‖ ≤ B) :
    |prog n d g a - mean n d g| ≤ B := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  let U := (univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (phi_pos hg) : 0 < (phi g : ℝ))
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_natCast,← norm_mul,
    ← center_tw hg ha]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ ∈ U, B := by
      refine sum_le_sum fun χ hχ => ?_
      rw [norm_mul]
      exact (mul_le_mul (character_norm χ _) (hb χ (mem_erase.mp hχ).1)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,phi_eq_card hg,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ U)) hB
end GammaProg
end
end

/- Rows -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux UniqueFactorizationMonoid
open scoped Classical
namespace GammaProg
open RH

variable {K : Type} [Field K] [Fintype K] [decK : DecidableEq K] {g : K[X]} {n d : ℕ}

def coeffSum (χ : MulChar (AdjoinRoot g) ℂ) (W : K[X] → ℂ) (n : ℕ) :=
  ∑ y ∈ mon n, W y * χ (AdjoinRoot.mk g y)

def mob (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :=
  coeffSum χ (fun y => mu y) n

lemma one_row (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    coeffSum χ (fun _ => 1) n = charCoeff χ n := by simp [coeffSum,charCoeff]

-- Weighted form of the monic multiple enumeration in Characters.
lemma product_row (χ : MulChar (AdjoinRoot g) ℂ) (U V : K[X] → ℂ) (hd : d ≤ n) :
    (∑ y ∈ mon n, ∑ t ∈ (mon d).filter (fun t => t ∣ y),
       U t * V (y/t) * χ (AdjoinRoot.mk g y)) =
        coeffSum χ U d * coeffSum χ V (n-d) := by
  simp_rw [sum_filter]
  rw [sum_comm,coeffSum,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter,coeffSum,mul_sum]
  symm
  refine sum_bij (fun b _ => t*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · intro b _
    rw [mul_div_cancel_left₀ _ hm.ne_zero,map_mul,map_mul,mul_mul_mul_comm]

lemma tw_eq (χ : MulChar (AdjoinRoot g) ℂ) (hd : d ≤ n) :
    tw χ n d = charCoeff χ d * mob χ (n-d) := by
  rw [mob,← one_row,← product_row _ _ _ hd]
  simp only [tw,G,Complex.ofReal_sum,sum_mul,one_mul]

omit [Fintype K] [DecidableEq K] in
lemma mu_eq (y : K[X]) : (mu y : ℂ) = (moebius y : ℤ) := by
  by_cases h : Squarefree y
  · rw [mu,ite_eq_left h,h.moebius_eq]
    push_cast
    simp [normalizedFactors]
  simp [mu,h]

lemma cancel_mu {y : K[X]} (hy : y.Monic) :
    (∑ d ∈ range (y.natDegree+1), ∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) =
      if y = 1 then 1 else 0 := by
  have hdis : Set.PairwiseDisjoint ↑(range (y.natDegree+1))
      (fun d => (mon d).filter (fun t => t ∣ y)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro f hi hj
    exact hij ((mem_mon_iff.mp (mem_filter.mp hi).1).2.symm.trans
      (mem_mon_iff.mp (mem_filter.mp hj).1).2)
  rw [← sum_biUnion hdis,mon_eq]
  simp only [mu_eq,← Int.cast_sum]
  rw [show decK = Classical.decEq K from Subsingleton.elim _ _,FactorSieve.sum_moebius_divs hy]
  split <;> simp

lemma convolution (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    (∑ d ∈ range (n+1), mob χ d * charCoeff χ (n-d)) = if n = 0 then 1 else 0 := by
  have h (d : ℕ) (hd : d ∈ range (n+1)) :
      mob χ d * charCoeff χ (n-d) =
      ∑ y ∈ mon n, (∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) *
        χ (AdjoinRoot.mk g y) := by
    rw [mob,← one_row,← product_row _ _ _ (Nat.le_of_lt_succ (mem_range.mp hd))]
    simp only [mul_one,sum_mul]
  rw [sum_congr rfl h,sum_comm]
  have h2 (y : K[X]) (hy : y ∈ mon n) :
      (∑ d ∈ range (n+1), (∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) *
        χ (AdjoinRoot.mk g y)) = if y = 1 then 1 else 0 := by
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
    rw [← sum_mul,← he,cancel_mu hm]
    split
    · next h1 => rw [h1,map_one,map_one,one_mul]
    rw [zero_mul]
  rw [sum_congr rfl h2,sum_ite_eq']
  simp [mem_mon_iff,eq_comm]
end GammaProg
end
end

/- Euler -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

lemma inverse_twist (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    PowerSeries.mk (mob χ) * (twistPoly χ : PowerSeries ℂ) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk,Polynomial.coeff_coe,twist_coeff hg hχ,convolution]

lemma factor_step (f : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    PowerSeries.coeff (n+1) (f * (eulerFactor z : PowerSeries ℂ)) =
      PowerSeries.coeff (n+1) f - PowerSeries.coeff n f * z := by
  rw [eulerFactor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X,mul_sub,mul_one,← mul_assoc,map_sub,
    PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C]

variable {I : Type} {R : ℝ}

lemma factors_zero (α : I → ℂ) (s : Finset I) :
    (∏ i ∈ s, eulerFactor (α i)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval_prod]
  simp [eulerFactor]

lemma factor_bound (α : I → ℂ) (hr : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R)
    (s : Finset I) (k : ℕ) :
    ‖(∏ i ∈ s, eulerFactor (α i)).coeff k‖ ≤ (s.card.choose k : ℝ)*R^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty,Polynomial.coeff_one]
    cases k <;> simp
  | @insert i s hi ih =>
    cases k with
    | zero => simp [factors_zero]
    | succ k =>
      rw [prod_insert hi,mul_comm,euler_prod_succ,card_insert_of_notMem hi,Nat.choose_succ_succ,
        Nat.cast_add,add_mul,add_comm (_ : ℝ)]
      refine (norm_sub_le _ _).trans (add_le_add (ih (k+1)) ?_)
      rw [norm_mul,pow_succ]
      exact (mul_le_mul (ih k) (hα i) (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)

lemma reciprocal_bound (α : I → ℂ) (hr : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R)
    (s : Finset I) (f : PowerSeries ℂ)
    (hf : f * ((∏ i ∈ s, eulerFactor (α i) : ℂ[X]) : PowerSeries ℂ) = 1) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ (Nat.multichoose s.card k : ℝ)*R^k := by
  induction s using Finset.induction_on generalizing f k with
  | empty =>
    simp only [prod_empty,Polynomial.coe_one,mul_one] at hf
    subst f
    cases k <;> simp
  | @insert i s hi ih =>
    rw [prod_insert hi,Polynomial.coe_mul,← mul_assoc] at hf
    have step := ih _ hf
    rw [card_insert_of_notMem hi]
    induction k with
    | zero =>
      have h := step 0
      simpa [eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc] using h
    | succ k ihk =>
      have eq := sub_eq_iff_eq_add.mp (factor_step f (α i) k).symm
      rw [eq,Nat.multichoose_succ_succ,Nat.cast_add,add_mul]
      refine (norm_add_le _ _).trans (add_le_add (step _) ?_)
      rw [norm_mul,pow_succ,← mul_assoc]
      exact mul_le_mul ihk (hα i) (norm_nonneg _) (by positivity)

-- Retain the factorization in psi_powers by @lovelytoady, 354e3d8172.
theorem both_factors (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree - 1, ∃ α : Fin r → ℂ,
      twistPoly χ = (∏ i, eulerFactor (α i)) ∧ ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n := by
  have h0 : (twistPoly χ).coeff 0 = 1 := (twist_coeff hg hχ 0).trans (coeff_zero χ)
  obtain ⟨r, hr, α, hα⟩ := factor_polynomial h0
  have hb : r ≤ g.natDegree - 1 := by
    rw [hr, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [twist_coeff hg hχ, coeff_vanish hg hχ (by omega)]
  refine ⟨r, hb, α, hα, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n =>
      have hm := newton_identity hα n
      simp only [twist_coeff hg hχ] at hm
      rw [← tw_log_derivative, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Nat.sub_self, RH.coeff_zero, mul_one, mul_one] at hm
      have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
          psi χ k * charCoeff χ (n+1-k) = powers α k * charCoeff χ (n+1-k) := by
        rw [mem_Icc] at hk
        rw [ih k (by omega) hk.1]
      rw [Finset.sum_congr rfl ht] at hm
      exact (add_left_cancel hm).symm

lemma multi_le {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    Nat.multichoose a i ≤ Nat.multichoose b i := by
  rw [Nat.multichoose_eq,Nat.multichoose_eq]
  exact Nat.choose_le_choose _ (by omega)

theorem sharp_coeffs (hg : g.Monic) (hs : Squarefree g)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (d k : ℕ) :
    ‖charCoeff χ d‖ ≤ ((g.natDegree-1).choose d : ℝ)*Real.sqrt (Fintype.card K)^d ∧
    ‖mob χ k‖ ≤ (Nat.multichoose (g.natDegree-1) k : ℝ)*Real.sqrt (Fintype.card K)^k := by
  obtain ⟨r,hr,α,he,ha⟩ := both_factors hg hχ
  have hq : 0 < Real.sqrt (Fintype.card K) := by positivity
  have hadd (i : ℕ) (hi : 1 ≤ i) : ‖powers α (1*i)‖ ≤
      ((g.natDegree-1:ℕ):ℝ)*Real.sqrt (Fintype.card K)^(1*i) := by
    rw [one_mul,← ha i hi]
    exact weil_psi hg hs hχ hi
  have hα := ray_poles le_rfl (Nat.cast_nonneg _) hq hadd
  have hcard : (univ : Finset (Fin r)).card ≤ g.natDegree-1 := by simpa
  constructor
  · rw [← twist_coeff hg hχ,he]
    exact (factor_bound α hq.le hα univ d).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ hcard)) (by positivity))
  have hinv := inverse_twist hg hχ
  rw [he] at hinv
  have h := reciprocal_bound α hq.le hα univ _ hinv k
  rw [PowerSeries.coeff_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multi_le hcard _)) (by positivity))

def charBudget (q : ℝ) (n m d : ℕ) :=
  ((m-1).choose d : ℝ) * Nat.multichoose (m-1) (n-d) * Real.sqrt q ^ n

theorem via_chars {a : K[X]} {n d : ℕ} (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (hd : d ≤ n) :
    |prog n d g a - mean n d g| ≤ charBudget (Fintype.card K) n g.natDegree d := by
  refine reduction hg ha (by unfold charBudget; positivity) fun χ hχ => ?_
  obtain ⟨h1,h2⟩ := sharp_coeffs hg hs hχ d (n-d)
  rw [tw_eq χ hd,norm_mul,charBudget]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hd]
end GammaProg
end
end

/- Fibers -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a Y : K[X]} {n m d : ℕ}

lemma divisor_count (hy : Y.Monic) (d : ℕ) :
    ((mon d).filter (fun J => J ∣ Y)).card ≤ Y.natDegree.choose d := by
  let f := algebraMap K Y.SplittingField
  have h : (Y.map f).Splits := SplittingField.splits Y
  let r := fun J : K[X] => (J.map f).roots
  have ne := (hy.map f).ne_zero
  have hc : ((r Y).powersetCard d).toFinset.card ≤ Y.natDegree.choose d := by
    refine (Multiset.toFinset_card_le _).trans ?_
    rw [Multiset.card_powersetCard]
    unfold r
    rw [← h.natDegree_eq_card_roots,natDegree_map]
  refine le_trans (card_le_card_of_injOn r ?_ ?_) hc
  · intro J hJ
    obtain ⟨hm,he⟩ := mem_mon_iff.mp (mem_filter.mp hJ).1
    have hv := map_dvd f (mem_filter.mp hJ).2
    refine Multiset.mem_toFinset.mpr (Multiset.mem_powersetCard.mpr
      ⟨roots.le_of_dvd ne hv,?_⟩)
    unfold r
    rw [← (h.of_dvd ne hv).natDegree_eq_card_roots,natDegree_map,he]
  intro i hi j hj he
  have hp (t : K[X]) (ht : t ∈ (mon d).filter (fun J => J ∣ Y)) :
      t.map f = ((r t).map fun x => X-C x).prod :=
    (h.of_dvd ne (map_dvd f (mem_filter.mp ht).2)).eq_prod_roots_of_monic
      ((mem_mon_iff.mp (mem_filter.mp ht).1).1.map f)
  apply Polynomial.map_injective f f.injective
  rw [hp i hi,hp j hj,he]

omit [Fintype K] [DecidableEq K] in
lemma mu_le_one (Y : K[X]) : |mu Y| ≤ 1 := by
  unfold mu
  split <;> simp

lemma G_le (hy : Y ∈ mon n) (d : ℕ) : |G d Y| ≤ n.choose d := by
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
  unfold G
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => mu_le_one _)).trans ?_
  rw [nsmul_eq_mul,mul_one,← he]
  exact Nat.cast_le.mpr (divisor_count hm d)

lemma card_fiber (hg : g.Monic) (hm : g.natDegree ≤ n) (a : K[X]) :
    ((mon n).filter (fun Y => g ∣ Y-a)).card = Fintype.card K^(n-g.natDegree) := by
  simpa only [progression,sel] using progression_card hg hm a

lemma prog_trivial (hg : g.Monic) (hm : g.natDegree ≤ n) (a : K[X]) (d : ℕ) :
    |prog n d g a| ≤ (Fintype.card K : ℝ)^(n-g.natDegree) * n.choose d := by
  unfold prog
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (n.choose d : ℝ)
    (fun y hy => G_le (mem_filter.mp hy).1 d)).trans ?_
  rw [nsmul_eq_mul,card_fiber hg hm,Nat.cast_pow]

theorem via_trivial (hg : g.Monic) (ha : IsCoprime a g)
    (hm : g.natDegree ≤ n) (d : ℕ) :
    |prog n d g a - mean n d g| ≤ 2 * ((Fintype.card K : ℝ)^(n-g.natDegree) * n.choose d) :=
  centered_range hg ha (fun b _ => prog_trivial hg hm b d)
end GammaProg
end
end

/- Products -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {n m d k : ℕ}

lemma fiber_le (hg : g.Monic) (a : K[X]) (k : ℕ) :
    ((mon k).filter (fun y => g ∣ y-a)).card ≤ Fintype.card K^(k-g.natDegree) := by
  rcases le_or_gt g.natDegree k with h|h
  · exact (card_fiber hg h a).le
  rw [Nat.sub_eq_zero_of_le h.le,pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  have hb (x : K[X]) (hx : x ∈ mon k) : X^g.natDegree+x ∈ mon g.natDegree := by
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hx
    have hd : x.degree < (X^g.natDegree : K[X]).degree := by
      rw [degree_eq_natDegree hm.ne_zero,he,degree_X_pow]
      exact_mod_cast h
    exact mem_mon_iff.mpr ⟨(monic_X_pow _).add_of_left hd,by
      rw [natDegree_add_eq_left_of_degree_lt hd,natDegree_X_pow]⟩
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine add_left_cancel (mk_monic_inj hg (hb x hx) (hb y hy) ?_)
  rw [map_add,map_add,AdjoinRoot.mk_eq_mk.mpr hx',AdjoinRoot.mk_eq_mk.mpr hy']

lemma product_fiber (hg : g.Monic) (ha : IsCoprime a g) (b : K[X]) (k : ℕ) :
    ((mon k).filter (fun y => g ∣ b*y-a)).card ≤ Fintype.card K^(k-g.natDegree) := by
  rcases ((mon k).filter (fun y => g ∣ b*y-a)).eq_empty_or_nonempty with h|h
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨x,hx⟩ := h
  have he := AdjoinRoot.mk_eq_mk.mpr (mem_filter.mp hx).2
  rw [map_mul] at he
  have hu : IsUnit (AdjoinRoot.mk g b) :=
    isUnit_of_dvd_unit ⟨_,he.symm⟩ (mk_unit_iff.mpr ha)
  refine (card_le_card ?_).trans (fiber_le hg x k)
  intro y hy
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  have he' := AdjoinRoot.mk_eq_mk.mpr hd
  rw [map_mul] at he'
  exact mem_filter.mpr ⟨hy,AdjoinRoot.mk_eq_mk.mp (hu.mul_left_cancel (he'.trans he.symm))⟩

def pairs (d k : ℕ) (g a : K[X]) :=
  ∑ t ∈ mon d, ∑ b ∈ mon k, if g ∣ t*b-a then (1 : ℝ) else 0

lemma pairs_flip (d k : ℕ) (g a : K[X]) : pairs d k g a = pairs k d g a := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm j i]

lemma pairs_left (hg : g.Monic) (ha : IsCoprime a g) (d k : ℕ) :
    pairs d k g a ≤ (Fintype.card K : ℝ)^(d+(k-g.natDegree)) := by
  rw [pow_add,← Nat.cast_pow,← card_mon (F := K),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast product_fiber hg ha t k

lemma prog_pair (hd : d ≤ n) (g a : K[X]) :
    prog n d g a = ∑ t ∈ mon d, ∑ b ∈ mon (n-d), if g ∣ t*b-a then mu b else 0 := by
  unfold prog G
  rw [sum_filter]
  have h (y : K[X]) :
      (if g ∣ y-a then ∑ t ∈ (mon d).filter (fun t => t ∣ y), mu (y/t) else 0) =
      ∑ t ∈ mon d, if t ∣ y then (if g ∣ y-a then mu (y/t) else 0) else 0 := by
    by_cases h : g ∣ y-a <;> simp [h,sum_filter]
  rw [sum_congr rfl (fun y _ => h y),sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => t*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · intro b _
    rw [mul_div_cancel_left₀ _ hm.ne_zero]

lemma prog_count (hd : d ≤ n) (g a : K[X]) :
    |prog n d g a| ≤ pairs d (n-d) g a := by
  rw [prog_pair hd]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  split
  · exact mu_le_one b
  simp

theorem via_pairs (hg : g.Monic) (ha : IsCoprime a g) (hd : d ≤ n) :
    |prog n d g a - mean n d g| ≤
      2 * (Fintype.card K : ℝ)^(max (n-g.natDegree) (min d (n-d))) := by
  apply centered_range hg ha
  intro b hb
  refine (prog_count hd g b).trans ?_
  rcases le_total d (n-d) with h|h
  · rw [show max (n-g.natDegree) (min d (n-d)) = d+(n-d-g.natDegree) by omega]
    exact pairs_left hg hb _ _
  rw [show max (n-g.natDegree) (min d (n-d)) = n-d+(d-g.natDegree) by omega,pairs_flip]
  exact pairs_left hg hb _ _
end GammaProg
end
end

/- Thresholds -/
section
noncomputable section
open Finset
open scoped Classical
namespace GammaProg.Small
variable {t s u : ℕ} {S : ℝ}

def B (t s : ℕ) := (2*t+s).choose (s+1)

lemma merge (a b i j : ℕ) : a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)

lemma B_step (t s a b : ℕ) :
    B t s * (2*a+b).choose b ≤ B (t+a) (s+b) := by
  unfold B
  rw [show 2*(t+a)+(s+b)=2*t+s+(2*a+b) by omega,show s+b+1=s+1+b by omega]
  exact merge _ _ _ _

lemma B_mono_t (h : t ≤ u) (s : ℕ) : B t s ≤ B u s :=
  Nat.choose_le_choose _ (by omega)

lemma B_mono_s (h : 1 ≤ t) (hs : s ≤ u) : B t s ≤ B t u := by
  unfold B
  rw [Nat.choose_symm_of_eq_add (show 2*t+s = (s+1)+(2*t-1) by omega),
    Nat.choose_symm_of_eq_add (show 2*t+u = (u+1)+(2*t-1) by omega)]
  exact Nat.choose_le_choose _ (by omega)

lemma B_ratio (ht : 1 ≤ t) (s : ℕ) :
    (B t (s+1) : ℝ)*(s+2) = (B t s : ℝ)*(2*t+s+1) := by
  unfold B
  rw [← add_assoc (2*t) s 1]
  exact_mod_cast Nat.add_one_mul_choose_eq (2*t+s) (s+1) |>.symm.trans (Nat.mul_comm _ _)

lemma up (hS : 1 ≤ S) (ht : 1 ≤ t) (s : ℕ)
    (h : S*(s+2) ≤ 2*(t:ℝ)+s+1) :
    S^s ≤ S*B t s := by
  induction s with
  | zero =>
    rw [pow_zero]
    have hp : 0 < B t 0 := Nat.choose_pos (by omega)
    exact one_le_mul_of_one_le_of_one_le hS (Nat.one_le_cast.mpr hp)
  | succ s ih =>
    push_cast at h
    have hi := ih (by linarith)
    have hb : S * B t s ≤ (B t (s+1) : ℝ) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < s+2 by positivity)
      rw [B_ratio ht,mul_comm S,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < S)]
    exact hi.trans hb

lemma down (hS : 1 ≤ S) (ht : 1 ≤ t) (s u : ℕ) (hs : s ≤ u)
    (h : 2*(t:ℝ)+s+1 ≤ S*(s+2))
    (hu : S^u ≤ S*B t u) : S^s ≤ S*B t s := by
  induction u,hs using Nat.le_induction with
  | base => exact hu
  | succ u hs ih =>
    have hsu : (s:ℝ) ≤ u := by exact_mod_cast hs
    have hb : (B t (u+1) : ℝ) ≤ S * B t u := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < u+2 by positivity)
      rw [B_ratio ht,mul_comm S,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < S)] at hu
    exact ih (hu.trans hb)
end Small
end GammaProg
end
end

/- Wider -/
section
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Small
variable {t s d : ℕ} {S : ℝ}

lemma wide_start (t : ℕ) (ht : 1 ≤ t) : 3^t ≤ B t ((t+1)/2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 12
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-12) (by omega) (by omega)
    have hx : 3^12 ≤ ((2*12+6).choose 6) := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      decide
    have hu := B_step (t-12) ((t-12+1)/2) 12 6
    rw [show (t-12+1)/2+6=(t+1)/2 by omega,show t-12+12=t by omega] at hu
    refine le_trans ?_ hu
    conv_lhs => rw [← Nat.sub_add_cancel (show 12 ≤ t by omega),pow_add]
    exact Nat.mul_le_mul hi hx

lemma choose_shift (n k a b : ℕ) (h : k ≤ n) :
    n.choose k * (n+1).ascFactorial (a+b) =
      (n+(a+b)).choose (k+a) * ((k+1).ascFactorial a * (n-k+1).ascFactorial b) := by
  apply mul_right_cancel₀ (Nat.mul_ne_zero (Nat.factorial_ne_zero k)
    (Nat.factorial_ne_zero (n-k)))
  calc
    _ = n.choose k * k ! * (n-k)! * (n+1).ascFactorial (a+b) := by ring
    _ = (n+(a+b))! := by
      rw [Nat.choose_mul_factorial_mul_factorial h,Nat.factorial_mul_ascFactorial]
    _ = (n+(a+b)).choose (k+a) * (k ! * (k+1).ascFactorial a) *
      ((n-k)! * (n-k+1).ascFactorial b) := by
      rw [Nat.factorial_mul_ascFactorial,Nat.factorial_mul_ascFactorial,
        show n-k+b=n+(a+b)-(k+a) by omega,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by ring

lemma wide_step_nat (t : ℕ) (ht : 8 ≤ t) :
    27 * ((3*t).ascFactorial 3 * (2*t).ascFactorial 2) ≤ (5*t-1).ascFactorial 5 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 5*(8+u)-1=5*u+39 by omega]
  norm_num [Nat.ascFactorial]
  ring_nf
  gcongr <;> omega

lemma wide_step (t : ℕ) (ht : 8 ≤ t) :
    B t (3*t-2) * 27 ≤ B (t+1) (3*(t+1)-2) := by
  have h := choose_shift (2*t+(3*t-2)) (3*t-2+1) 3 2 (by omega)
  rw [show 2*t+(3*t-2)+1 = 5*t-1 by omega,show 3*t-2+1+1 = 3*t by omega,
    show 2*t+(3*t-2)-(3*t-2+1)+1=2*t by omega,
    show 2*t+(3*t-2)+(3+2)=2*(t+1)+(3*(t+1)-2) by omega,
    show 3*t-2+1+3=3*(t+1)-2+1 by omega] at h
  have hp (n k : ℕ) (hn : 0 < n) : 0 < n.ascFactorial k := by
    cases n with
    | zero => omega
    | succ n => exact Nat.ascFactorial_pos n k
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (hp (3*t) 3 (by omega)) (hp (2*t) 2 (by omega)))
  rw [mul_assoc,B,B,← h]
  exact Nat.mul_le_mul_left _ (wide_step_nat t ht)

lemma wide_last (ht : 1 ≤ t) : 3^(3*t-3) ≤ B t (3*t-2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 8
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-1) (by omega) (by omega)
    have hw := wide_step (t-1) (by omega)
    rw [show t-1+1=t by omega] at hw
    rw [show 3*t-3=(3*(t-1)-3)+3 by omega,pow_add]
    exact (Nat.mul_le_mul_right 27 hi).trans hw

lemma wide_middle (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : s+2 ≤ 3*t) :
    S^s ≤ S*B t s := by
  rcases le_total (S*(s+2)) (2*(t:ℝ)+s+1) with h|h
  · exact up hS ht s h
  apply down hS ht s (3*t-2) (by omega) h
  have hu : S^(3*t-3) ≤ (B t (3*t-2):ℝ) := (pow_le_pow_left₀ (zero_le_one.trans hS) hq
    _).trans (by exact_mod_cast wide_last ht)
  exact (show S^(3*t-2) = S*S^(3*t-3) by
    rw [← pow_succ',show 3*t-3+1=3*t-2 by omega]).le.trans
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hS))

lemma wide_lower (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : t ≤ 2*s) :
    S^t ≤ (B t s:ℝ) := by
  refine (pow_le_pow_left₀ (zero_le_one.trans hS) hq t).trans ?_
  exact_mod_cast (wide_start t ht).trans (B_mono_s ht (by omega : (t+1)/2 ≤ s))
end Small
end GammaProg
end
end

/- Cover -/
section
noncomputable section
open Finset
open scoped Classical
namespace GammaProg.Small
variable {t s u d : ℕ} {S : ℝ}

lemma central (k : ℕ) : 3^k ≤ (2*k+2).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let n := 2*k+2
    have h : n.choose k ≤ n.choose (k+1) := Nat.choose_le_succ_of_lt_half_left
      (by unfold n; omega)
    have h' : n.choose k ≤ (n+1).choose k := Nat.choose_le_succ n k
    rw [show 2*(k+1)+2 = n+1+1 by unfold n; omega,Nat.choose_succ_succ',
      Nat.choose_succ_succ',pow_succ]
    change 3^k ≤ n.choose k at ih
    omega

def shorter (t s d : ℕ) := max s (min d (t+1+s-d))

lemma short_1 (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hd : d ≤ t)
    (hs : s+2 ≤ 3*t) (h : t ≤ 2*s ∨ t+1-d ≤ s) :
    S^(2*shorter t s d) ≤ (t.choose d : ℝ) * B t s * S^(s+1) := by
  have hs0 := zero_le_one.trans hS
  have hb : 1 ≤ (t.choose d : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hd)
  have hinc : (B t s : ℝ) ≤ (t.choose d : ℝ) * B t s :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hb
  by_cases he : shorter t s d = s
  · rw [he,two_mul,pow_add,pow_succ,← mul_assoc,mul_right_comm _ (S^s),mul_comm _ S]
    exact mul_le_mul_of_nonneg_right ((wide_middle hS hq ht hs).trans
      (mul_le_mul_of_nonneg_left hinc hs0)) (by positivity)
  by_cases hu : t ≤ 2*s
  · have he' : 2*shorter t s d ≤ t+(s+1) := by unfold shorter at *; omega
    refine (pow_le_pow_right₀ hS he').trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right ((wide_lower hS hq ht hu).trans hinc) (by positivity)
  have hl := h.resolve_left hu
  have hk : 1 ≤ s := by omega
  have h1 : S^(2*s) ≤ (B t s : ℝ) :=
    (wide_lower hS hq (by omega) (le_refl (2*s))).trans (Nat.cast_le.mpr (B_mono_t (by omega) _))
  have h2 : S^(t-d) ≤ (t.choose d : ℝ) := by
    have h3 : S ≤ 3 := hq
    refine (pow_le_pow_left₀ hs0 h3 (t-d)).trans ?_
    rw [← Nat.choose_symm hd]
    exact_mod_cast (central (t-d)).trans (Nat.choose_le_choose _ (by omega : 2*(t-d)+2 ≤ t))
  have he' : 2*shorter t s d ≤ t-d+2*s+(s+1) := by unfold shorter; omega
  refine (pow_le_pow_right₀ hS he').trans ?_
  rw [pow_add,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity))
    (by positivity)

lemma propagation {x y a b c e X Y : ℝ} (hs : 0 ≤ S) (hx : 0 ≤ x)
    (hb : 0 < b) (hc : 0 ≤ c) (he : 0 < e)
    (hxy : x ≤ y) (hl : X*b = x*a) (hr : Y*e = y*c)
    (h : S*a*e ≤ b*c) : S*X ≤ Y := by
  apply le_of_mul_le_mul_right _ (mul_pos hb he)
  calc
    _ = S*(X*b)*e := by ring
    _ = x*(S*a*e) := by rw [hl]; ring
    _ ≤ x*(b*c) := mul_le_mul_of_nonneg_left h hx
    _ ≤ y*(b*c) := mul_le_mul_of_nonneg_right hxy (by positivity)
    _ = Y*(b*e) := by rw [mul_left_comm,← hr]; ring

def A (t s : ℕ) := (2*t+s).choose s

lemma short_2 (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t)
    (hs : 2*s < t) (hu : s < t+1-d) :
    S^s * (t+1+s).choose d ≤ ((t+1).choose d : ℝ) * A t s := by
  induction s with
  | zero => simp [A]
  | succ s ih =>
    have hi := ih (by omega) (by omega)
    have hs0 := zero_le_one.trans hS
    let b : ℝ := ((t+1+s+1-d : ℕ) : ℝ)
    let e : ℝ := ((s+1 : ℕ) : ℝ)
    let a : ℝ := ((t+1+s+1 : ℕ) : ℝ)
    let c : ℝ := ((2*t+s+1 : ℕ) : ℝ)
    have hbc : 2*e+1 ≤ b := by unfold b e; exact_mod_cast (by omega : 2*(s+1)+1 ≤ t+1+s+1-d)
    have ha : 0 ≤ a := by unfold a; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have he : 0 < e := by unfold e; positivity
    have h : S*a*e ≤ b*c := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq ha) he.le).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right hbc hc))
      unfold a c e
      push_cast
      have hte : (s:ℝ)+1 ≤ t := by exact_mod_cast (by omega : s+1 ≤ t)
      nlinarith
    rw [pow_succ',mul_assoc]
    refine propagation hs0 (by positivity) (show 0 < b by linarith) hc he hi ?_ ?_ h
    · rw [mul_assoc,mul_assoc,← Nat.add_assoc]
      congr 1
      unfold a b
      exact_mod_cast (Nat.choose_mul_succ_eq (t+1+s) d).symm
    · rw [mul_assoc,mul_assoc]
      congr 1
      unfold A
      rw [← Nat.add_assoc]
      unfold e c
      exact_mod_cast (Nat.add_one_mul_choose_eq (2*t+s) s).symm.trans (Nat.mul_comm _ _)
end Small
end GammaProg
end
end

/- Long -/
section
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Small
variable {s t d : ℕ} {S : ℝ}

lemma paired {a b i j : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hS : 1 ≤ S) (h : S*(2*a+i+j) ≤ 2*b+i+j) :
    (S*(a+i))*(S*(a+j)) ≤ (b+i)*(b+j) := by
  have hs := zero_le_one.trans hS
  have hx := pow_le_pow_left₀ (by positivity) h 2
  have hy : 0 ≤ (S^2-1)*(i-j)^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith only [hx,hy]

lemma reflect_sq (f : ℕ → ℝ) (t : ℕ) :
    (∏ i ∈ range t, f i)^2 = ∏ i ∈ range t, f i * f (t-1-i) := by
  rw [prod_mul_distrib,prod_range_reflect,sq]

lemma ratio (hS : 1 ≤ S) (ht : 1 ≤ t)
    (h : S*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    S^t * (t.ascFactorial t : ℝ) ≤ (s+2).ascFactorial t := by
  let f := fun i : ℕ => S*((t:ℝ)+i)
  let r := fun i : ℕ => ((s:ℝ)+2+i)
  have hs0 := zero_le_one.trans hS
  have hf : S^t * (t.ascFactorial t : ℝ) = ∏ i ∈ range t, f i := by
    simp [f,Nat.ascFactorial_eq_prod_range,prod_mul_distrib]
  have hr : ((s+2).ascFactorial t : ℝ) = ∏ i ∈ range t, r i := by
    simp [r,Nat.ascFactorial_eq_prod_range]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [hf,hr,reflect_sq,reflect_sq]
  refine Finset.prod_le_prod₀ (fun i _ => by unfold f; positivity) fun i hi => ?_
  have he : (i:ℝ)+((t-1-i:ℕ):ℝ)+1 = t := by exact_mod_cast
    (show i+(t-1-i)+1=t by have := mem_range.mp hi; omega)
  exact paired (Nat.cast_nonneg t) (Nat.cast_nonneg i) (Nat.cast_nonneg _) hS
    (by change S*(2*(t:ℝ)+i+((t-1-i:ℕ):ℝ)) ≤ 2*(s+2)+i+((t-1-i:ℕ):ℝ); nlinarith)

lemma ratio_id (ht : 1 ≤ t) (s : ℕ) :
    (2*t+s).choose (t-1)*(s+2).ascFactorial t = B t s * t.ascFactorial t := by
  apply mul_right_cancel₀ (Nat.mul_ne_zero (Nat.factorial_ne_zero (t-1))
    (Nat.factorial_ne_zero (s+1)))
  calc
    _ = (2*t+s).choose (t-1) * (t-1)! * ((s+1)! * (s+2).ascFactorial t) := by ring
    _ = (2*t+s)! := by
      rw [show (s+1)! * (s+2).ascFactorial t = (s+1+t)! from Nat.factorial_mul_ascFactorial _ _,
        show s+1+t=2*t+s-(t-1) by omega,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = B t s * (s+1)! * ((t-1)! * t.ascFactorial t) := by
      unfold B
      rw [Nat.factorial_mul_ascFactorial' t t (by omega),show t+t-1=2*t+s-(s+1) by omega,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by ring

lemma long (hS : 1 ≤ S) (ht : 1 ≤ t) (h : S*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    S^t * ((2*t+s).choose (t-1) : ℝ) ≤ B t s := by
  have ha : 0 < (t.ascFactorial t : ℝ) := by
    cases t with
    | zero => omega
    | succ t => exact_mod_cast Nat.ascFactorial_pos t (t+1)
  apply le_of_mul_le_mul_right _ ha
  rw [mul_comm (S^t),mul_assoc,← Nat.cast_mul,← ratio_id ht,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (ratio hS ht h) (Nat.cast_nonneg _)
end Small
end GammaProg
end
end

/- Small -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma budget_split (hq : 0 ≤ q) (ht : 1 ≤ t) (s d : ℕ) :
    budget q (t+1+s) (t+1) d =
      2*(((t+1).choose d : ℝ)*A t s*Real.sqrt q^s +
        (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1)) := by
  have hr : Real.sqrt (q^s) = Real.sqrt q ^ s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hq]
  rw [budget,Nat.add_sub_cancel_left,Nat.add_sub_cancel,hr,
    show t+1+s+(t+1)-2=2*t+s by omega,show 2*(t+1)-2=2*t by omega,
    show 2*(t+1)-3=2*t-1 by omega,
    Nat.choose_symm_of_eq_add (show 2*t+s=(2*t-1)+(s+1) by omega),
    Nat.choose_symm_of_eq_add (show 2*t+s=2*t+s by rfl)]
  unfold A B
  ring

lemma multi_le_long (ht : 1 ≤ t) (s d : ℕ) :
    Nat.multichoose t (t+1+s-d) ≤ (2*t+s).choose (t-1) := by
  rw [Nat.multichoose_eq,
    Nat.choose_symm_of_eq_add (show t+(t+1+s-d)-1=(t+1+s-d)+(t-1) by omega)]
  exact Nat.choose_le_choose _ (by omega)

lemma long_budget (hq : 1 ≤ q) (ht : 1 ≤ t)
    (h : Real.sqrt q*(3*(t:ℝ)-1) ≤ 2*s+t+3) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ budget q (t+1+s) (t+1) d := by
  have hs := Real.one_le_sqrt.mpr hq
  have hl := long hs ht h
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (multi_le_long ht s d))
    (pow_nonneg (Real.sqrt_nonneg q) t)).trans hl
  rw [charBudget,Nat.add_sub_cancel,budget_split (zero_le_one.trans hq) ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
        (by positivity)
    _ ≤ _ := by
      have h0 : 0 ≤ ((t+1).choose d : ℝ)*A t s*Real.sqrt q^s := by positivity
      have h1 : 0 ≤ (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1) := by positivity
      linarith

lemma long_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hs : Squarefree g) (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_chars hg hs ha (show d ≤ t+1+s by omega)
  rw [he] at hw
  exact hw.trans (long_budget (Nat.one_le_cast.mpr Fintype.card_pos) ht h _)

lemma short_pair (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : s+2 ≤ 3*t) (hu : t ≤ 2*s ∨ t+1-d ≤ s) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hr := Real.sq_sqrt (zero_le_one.trans hq)
  have hh := short_1 (Real.one_le_sqrt.mpr hq)
    (show Real.sqrt q ≤ 3 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; unfold q; exact_mod_cast h⟩) ht hd hs hu
  rw [pow_mul,hr,shorter] at hh
  have h0 := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h0
  rw [budget_split (by positivity) ht]
  exact h0.trans (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left
    (by positivity))) (by norm_num))

lemma short_trivial (ht : 1 ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : 2*s < t) (hu : s < t+1-d) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hr := Real.sq_sqrt (zero_le_one.trans hq)
  have hh := short_2 (Real.one_le_sqrt.mpr hq)
    (show Real.sqrt q ≤ 3 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; unfold q; exact_mod_cast h⟩) ht hs hu
  have hw := mul_le_mul_of_nonneg_right hh (pow_nonneg (Real.sqrt_nonneg q) s)
  rw [mul_right_comm,← pow_two,← pow_mul,
    Nat.mul_comm,pow_mul,hr] at hw
  have h0 := via_trivial hg ha (show g.natDegree ≤ t+1+s by omega) d
  rw [he,Nat.add_sub_cancel_left] at h0
  rw [budget_split (by positivity) ht]
  exact h0.trans (mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right
    (by positivity))) (by norm_num))
end Small
end GammaProg
end
end

/- Edges -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q : ℝ}

lemma select (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    (t+1+s-d).choose (s+1) * (t+1+s).choose d ≤ t.choose d * B t s := by
  rw [mul_comm,Nat.choose_symm_of_eq_add (show t+1+s-d=(s+1)+(t-d) by omega),
    ← Nat.choose_mul hd,mul_comm,
    Nat.choose_symm_of_eq_add (show t+1+s=t+(s+1) by omega)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega : t+1+s ≤ 2*t+s))

lemma short_budget (hq : 0 ≤ q) (ht : 1 ≤ t) (hd : d ≤ t)
    (h : Real.sqrt q^s ≤ Real.sqrt q * (t+1+s-d).choose (s+1)) :
    2 * (q^s*(t+1+s).choose d) ≤ budget q (t+1+s) (t+1) d := by
  rw [budget_split hq ht]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  have he : q^s = Real.sqrt q^s * Real.sqrt q^s := by
    rw [← pow_two,← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt hq]
  rw [he,mul_right_comm]
  calc
    _ ≤ Real.sqrt q * (t+1+s-d).choose (s+1) * (t+1+s).choose d * Real.sqrt q^s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)
    _ = ((t+1+s-d).choose (s+1) * (t+1+s).choose d : ℕ) * Real.sqrt q^(s+1) := by
      rw [Nat.cast_mul,pow_succ]
      ring
    _ ≤ _ := by
      rw [← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (select ht hd s)) (by positivity)

theorem short_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)^s ≤ Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_trivial hg ha (show g.natDegree ≤ t+1+s by omega) d
  rw [he,Nat.add_sub_cancel_left] at hw
  exact hw.trans (short_budget (by positivity) ht hd h)

theorem endpoints (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m) (hg : g ∈ mon m)
    (ha : IsCoprime a g) (hs : n ≤ m+1) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  let s := n-(t+1)
  have he' : t+1+s = n := Nat.add_sub_of_le hn
  rw [← he']
  apply short_range (by omega) (by omega) hmon he ha
  have h1 : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr Fintype.card_pos)
  refine (pow_le_pow_right₀ h1 (show s ≤ 1 by unfold s; omega)).trans ?_
  rw [pow_one]
  exact le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))
end Small
end GammaProg
end
end

/- Cauchy -/
section
noncomputable section
open Polynomial Finset Filter Metric
open scoped Classical Topology
namespace GammaProg.Analytic

def expand (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

lemma expanded {f : ℂ → ℂ} (k : ℕ) :
    PowerSeries.coeff k (expand f) = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [expand,PowerSeries.coeff_mk]

lemma expand_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    expand (f*g) = expand f * expand g := by
  ext n
  rw [expanded,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [expanded]
  have a : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have b : ((n-i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have c : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h : (n.choose i : ℂ)*i.factorial*(n-i).factorial = n.factorial := by exact_mod_cast he
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0)*h

lemma poly_iter (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 = (derivative^[n] p).eval 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun z => p.eval z) =
      (fun z => p.derivative.eval z) by funext z; exact p.deriv,
      ih,Function.iterate_succ_apply]

lemma expand_poly (p : ℂ[X]) : expand (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  ext n
  rw [expanded,poly_iter,← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self,nsmul_eq_mul,Polynomial.coeff_coe,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

lemma expand_one {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] (fun _ => (1:ℂ))) : expand f = 1 := by
  ext n
  rw [expanded,(h.iteratedDeriv n).eq_of_nhds,iteratedDeriv_const,PowerSeries.coeff_one]
  split
  · subst n; simp
  simp

lemma expand_inv (p : ℂ[X]) (h : p.eval 0 ≠ 0) :
    expand (fun z => (p.eval z)⁻¹) * (p : PowerSeries ℂ) = 1 := by
  have hp : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    p.differentiable.analyticAt _
  rw [← expand_poly]
  refine (expand_mul (hp.inv h) hp).symm.trans ?_
  apply expand_one
  filter_upwards [hp.continuousAt.eventually_ne h] with z hz
  exact inv_mul_cancel₀ hz

theorem reciprocal_cauchy {p : ℂ[X]} {f : PowerSeries ℂ} {r M : ℝ}
    (hf : f * (p : PowerSeries ℂ) = 1) (hr : 0 < r)
    (hn : ∀ z : ℂ, ‖z‖ ≤ r → p.eval z ≠ 0)
    (hm : ∀ z : ℂ, ‖z‖ = r → ‖(p.eval z)⁻¹‖ ≤ M) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ M / r^k := by
  have h₀ := hn 0 (by simpa using hr.le)
  have hx := expand_inv p h₀
  have he : f = expand (fun z => (p.eval z)⁻¹) := by
    calc
      f = f * (expand (fun z => (p.eval z)⁻¹) * (p : PowerSeries ℂ)) := by rw [hx,mul_one]
      _ = _ := by rw [mul_left_comm,hf,mul_one]
  have hd : DiffContOnCl ℂ (fun z => (p.eval z)⁻¹) (ball (0:ℂ) r) := by
    refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro z hz
    exact (p.differentiable z).differentiableWithinAt.inv (hn z (by simpa using hz))
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hd
    (fun z hz => hm z (by simpa using hz))
  rw [he,expanded,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  rwa [div_mul_eq_mul_div,mul_comm M]
end Analytic
end GammaProg
end
end

/- Chord -/
section
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GammaProg.Analytic

lemma chord {r x : ℝ} (hr : 0 < r) (hr' : r < 1) (hx : |x| ≤ r) :
    -(2 * log (1-x)) ≤ log (1/(1-r^2)) + x/r * log ((1+r)/(1-r)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ : 0 < 1-r := sub_pos.mpr hr'
  have h₂ : 0 < 1+r := by positivity
  have hr₂ : 0 < 1-r^2 := by nlinarith
  have h : -1 ≤ x/r := by rw [le_div_iff₀ hr]; linarith
  have h' : x/r ≤ 1 := (div_le_one hr).mpr hu
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-r ∈ Set.Ioi (0:ℝ) from h₁) (show 1+r ∈ Set.Ioi (0:ℝ) from h₂)
    (show 0 ≤ (1+x/r)/2 by linarith) (show 0 ≤ (1-x/r)/2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at hh
  rw [show (1+x/r)/2*(1-r)+(1-x/r)/2*(1+r) = 1-x by field_simp; ring] at hh
  rw [one_div,log_inv,show 1-r^2=(1-r)*(1+r) by ring,log_mul h₁.ne' h₂.ne',
    log_div h₂.ne' h₁.ne']
  linarith

lemma single {z : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hz : ‖z‖ ≤ r) :
    2 * log ‖(1-z)⁻¹‖ ≤ log (1/(1-r^2)) + z.re/r * log ((1+r)/(1-r)) := by
  have h := (Complex.abs_re_le_norm z).trans hz
  have ha : 1-z.re ≤ ‖1-z‖ := by simpa using Complex.re_le_norm (1-z)
  have h₀ : 0 < 1-z.re := by linarith [(le_abs_self z.re).trans h]
  rw [norm_inv,log_inv]
  linarith [chord hr hr' h,Real.log_le_log h₀ ha]

variable {I : Type} [Fintype I]

lemma chord_sum {r : ℝ} {z : I → ℂ} (hr : 0 < r) (hr' : r < 1)
    (hz : ∀ i, ‖z i‖ ≤ r) :
    2 * log ‖(∏ i, (1-z i))⁻¹‖ ≤
      Fintype.card I * log (1/(1-r^2)) + (∑ i, z i).re/r * log ((1+r)/(1-r)) := by
  have hn (i : I) (_ : i ∈ univ) : ‖(1-z i)⁻¹‖ ≠ 0 := by
    have hi : z i ≠ 1 := fun he => by simpa [he] using (hz i).trans_lt hr'
    exact norm_ne_zero_iff.mpr (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hi)))
  rw [← prod_inv_distrib,norm_prod,log_prod hn,mul_sum]
  refine (sum_le_sum fun i _ => single hr hr' (hz i)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← sum_div,Complex.re_sum]

lemma log_consts :
    log (100/19) ≤ 2*log (23/10) ∧ 3*log 19 ≤ 2*log 83 := by
  have h1 := log_le_log (by norm_num : (0:ℝ) < 100/19)
    (by norm_num : (100:ℝ)/19 ≤ (23/10)^2)
  have h2 := log_le_log (by norm_num : 0 < (19:ℝ)^3) (by norm_num : (19:ℝ)^3 ≤ 83^2)
  rw [log_pow] at h1
  rw [log_pow,log_pow] at h2
  norm_num at h1 h2
  exact ⟨h1,h2⟩

lemma product_nine {z : I → ℂ} {t : ℕ} (ht : Fintype.card I ≤ t)
    (hz : ∀ i, ‖z i‖ ≤ 9/10) (hs : ‖∑ i, z i‖ ≤ (9/10)*3) :
    ‖(∏ i, (1-z i))⁻¹‖ ≤ 83*(23/10:ℝ)^t := by
  rcases (norm_nonneg ((∏ i, (1-z i))⁻¹)).eq_or_lt with h|h
  · rw [← h]; positivity
  apply (log_le_log_iff h (by positivity)).mp
  have hc := chord_sum (by norm_num : (0:ℝ) < 9/10) (by norm_num) hz
  rw [show 1/(1-(9/10:ℝ)^2) = 100/19 by norm_num,
    show (1+(9/10:ℝ))/(1-9/10) = 19 by norm_num] at hc
  have he : (∑ i, z i).re/(9/10) ≤ 3 := by
    linarith [(Complex.re_le_norm _).trans hs]
  have h1 := mul_le_mul (Nat.cast_le.mpr ht) log_consts.1
    (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := (mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num : (1:ℝ) ≤ 19))).trans
    log_consts.2
  rw [log_mul (by norm_num) (by positivity),log_pow]
  linarith
end Analytic
end GammaProg
end
end

/- Radius -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Analytic
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
variable {χ : MulChar (AdjoinRoot g) ℂ} {t r : ℕ}

lemma psi_one (χ : MulChar (AdjoinRoot g) ℂ) : psi χ 1 = charCoeff χ 1 := by
  have he := tw_log_derivative χ 1
  simpa [RH.coeff_zero] using he

lemma first_sum (hg : g.Monic) {α : Fin r → ℂ}
    (ha : ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n) :
    ‖∑ i, α i‖ ≤ (Fintype.card K : ℝ) := by
  have hh := ha 1 le_rfl
  simp only [powers,pow_one,sum_neg_distrib,psi_one] at hh
  rw [← norm_neg,← hh,charCoeff]
  let _ := quotientFintype hg
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => character_norm χ _)).trans ?_
  rw [card_mon,pow_one,nsmul_eq_mul,mul_one]

lemma certified_roots (hg : g.Monic) (hs : Squarefree g) (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree-1, ∃ α : Fin r → ℂ,
      twistPoly χ = (∏ i, eulerFactor (α i)) ∧
      (∀ i, ‖α i‖ ≤ Real.sqrt (Fintype.card K)) ∧
      ‖∑ i, α i‖ ≤ (Fintype.card K : ℝ) := by
  obtain ⟨r,hr,α,he,ha⟩ := both_factors hg hχ
  obtain ⟨d,hd,B,hB,h⟩ := psi_ray hχ hg hs
  have hh (i : ℕ) (hi : 1 ≤ i) : ‖powers α (d*i)‖ ≤ B*Real.sqrt (Fintype.card K)^(d*i) := by
    rw [← ha _ (Nat.mul_pos hd hi)]
    exact h i hi
  exact ⟨r,hr,α,he,ray_poles hd hB (by positivity) hh,first_sum hg ha⟩

lemma radial {S : ℝ} (hs : 0 < S) (hS : S ≤ 3) {α : Fin r → ℂ}
    (hr : r ≤ t) (hα : ∀ i, ‖α i‖ ≤ S) (ha : ‖∑ i, α i‖ ≤ S^2)
    {f : PowerSeries ℂ}
    (hf : f * ((∏ i, eulerFactor (α i) : ℂ[X]) : PowerSeries ℂ) = 1) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ 83 * (23/10:ℝ)^t * (10/9:ℝ)^k * S^k := by
  let ρ := (9/10)/S
  have hp : 0 < ρ := by unfold ρ; positivity
  have hz : ρ*S = 9/10 := div_mul_cancel₀ _ hs.ne'
  have hd (z : ℂ) (h : ‖z‖ ≤ ρ) (i : Fin r) : ‖α i*z‖ ≤ 9/10 := by
    rw [norm_mul,mul_comm]
    exact (mul_le_mul h (hα i) (norm_nonneg _) hp.le).trans_eq hz
  have ht : Fintype.card (Fin r) ≤ t := by simpa
  refine (reciprocal_cauchy (M := 83*(23/10:ℝ)^t) hf hp ?_ ?_ k).trans ?_
  · intro z h
    simp only [eval_prod,eulerFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    apply prod_ne_zero_iff.mpr
    intro i _
    have hx : ‖α i*z‖ < 1 := (hd z h i).trans_lt (by norm_num)
    exact sub_ne_zero.mpr (fun h' => by rw [← h',norm_one] at hx; exact (lt_irrefl _ hx))
  · intro z h
    simp only [eval_prod,eulerFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    refine product_nine (z := fun i => α i*z) ht (hd z h.le) ?_
    rw [← sum_mul,norm_mul,h,mul_comm]
    refine (mul_le_mul_of_nonneg_left ha hp.le).trans ?_
    rw [pow_two,← mul_assoc,hz]
    gcongr
  · rw [div_eq_mul_inv,← inv_pow,show ρ⁻¹=10/9*S by unfold ρ; rw [inv_div]; ring,
      mul_pow,← mul_assoc]

lemma mob_nine (hg : g.Monic) (hs : Squarefree g) (hχ : χ ≠ 1)
    (hq : Fintype.card K ≤ 9) (k : ℕ) :
    ‖mob χ k‖ ≤ 83 * (23/10:ℝ)^(g.natDegree-1) * (10/9:ℝ)^k *
      Real.sqrt (Fintype.card K)^k := by
  obtain ⟨r,hr,α,he,hα,ha⟩ := certified_roots hg hs hχ
  have hf := inverse_twist hg hχ
  rw [he] at hf
  have hv : Real.sqrt (Fintype.card K) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast hq⟩
  have hn : ‖∑ i, α i‖ ≤ Real.sqrt (Fintype.card K)^2 := by
    rwa [Real.sq_sqrt (by positivity)]
  simpa only [PowerSeries.coeff_mk] using radial (by positivity) hv hr hα hn hf k
end Analytic
end GammaProg
end
end

/- Bridge -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma six (ht : 1 ≤ t) (he : t ≤ 6) (hs : 3*t ≤ s+1) :
    3^t * (2*t+s).choose (t-1) ≤ 3 * B t s := by
  have hu : 3^t * t.ascFactorial t ≤ 3 * (3*t+1).ascFactorial t := by
    interval_cases t <;> decide
  have hh := hu.trans (Nat.mul_le_mul_left 3 (Nat.ascFactorial_le t (by omega : 3*t+1 ≤ s+2)))
  have hp : 0 < t.ascFactorial t := by
    cases t with
    | zero => omega
    | succ t => exact Nat.ascFactorial_pos t (t+1)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc 3 (B t s),← ratio_id ht]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left ((2*t+s).choose (t-1)) hh

lemma allowance (ht : 1 ≤ t) (hs : 3*t ≤ s+1) :
    3 * B t s ≤ 2 * A t s := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*t by omega)
  calc
    _ = B t s * (3*(2*t)) := by ring
    _ ≤ B t s * (2*(s+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (B t s * (s+1)) := by ring
    _ = _ := by
      unfold A B
      rw [Nat.choose_succ_right_eq,Nat.add_sub_cancel,mul_assoc]

lemma combine (hS : 0 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : 3*t ≤ s+1) (d : ℕ) :
    (t.choose d : ℝ) * (3 * B t s) * S^(s+1) ≤
    2*(((t+1).choose d : ℝ)*A t s*S^s + (t.choose d : ℝ)*B t s*S^(s+1)) := by
  have hc : (t.choose d : ℝ) ≤ (t+1).choose d :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have ha : (B t s : ℝ)*S ≤ 2 * A t s := by
    refine (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ?_
    rw [mul_comm]
    exact_mod_cast allowance ht hs
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul hc ha (by positivity) (by positivity))
    (pow_nonneg hS s)
  rw [pow_succ]
  linarith

lemma six_budget (hq : 0 ≤ q) (hr : Real.sqrt q ≤ 3) (ht : 1 ≤ t)
    (he : t ≤ 6) (hs : 3*t ≤ s+1) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ budget q (t+1+s) (t+1) d := by
  have hh : Real.sqrt q ^ t * Nat.multichoose t (t+1+s-d) ≤ 3 * (B t s : ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg q) hr _)
      (Nat.cast_le.mpr (multi_le_long ht s d)) (by positivity) (by positivity)).trans ?_
    exact_mod_cast six ht he hs
  rw [charBudget,Nat.add_sub_cancel,budget_split hq ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)) (by positivity)).trans (combine (Real.sqrt_nonneg _) hr ht hs d)
end Small
end GammaProg
end
end

/- Growth -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma margin (ht : 7 ≤ t) : 83 * 11^t ≤ 2 * B t (3*t-1) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 8
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-2) (by omega) (by omega)
    have hw := B_step (t-2) (3*(t-2)-1) 2 6
    rw [show t-2+2=t by omega,show 3*(t-2)-1+6=3*t-1 by omega] at hw
    calc
      _ = 83 * 11^(t-2) * 11^2 := by rw [mul_assoc,← pow_add,show t-2+2=t by omega]
      _ ≤ 2 * B (t-2) (3*(t-2)-1) * (2*2+6).choose 6 := Nat.mul_le_mul hi (by decide)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hw

def cost (t s : ℕ) : ℝ := 83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s) * 3^t

lemma cost_initial (ht : 7 ≤ t) : cost t (3*t-1) ≤ 2 * (B t (3*t-1) : ℝ) := by
  unfold cost
  rw [show t+1+(3*t-1)=4*t by omega,pow_mul]
  calc
    _ = 83 * ((23/10:ℝ) * (10/9:ℝ)^4 * 3)^t := by rw [mul_pow,mul_pow]; ring
    _ ≤ 83 * (11:ℝ)^t := by gcongr; norm_num
    _ ≤ _ := by exact_mod_cast margin ht

lemma cost_le (ht : 7 ≤ t) (hs : 3*t ≤ s+1) (hu : s ≤ 4*t) :
    cost t s ≤ 2 * (B t s : ℝ) := by
  induction s, (show 3*t-1 ≤ s by omega) using Nat.le_induction with
  | base => exact cost_initial ht
  | succ s h ih =>
    have hc := ih (by omega) (by omega)
    have hr : (10/9:ℝ)*(s+2) ≤ 2*t+s+1 := by
      have h1 : (7:ℝ) ≤ t := by exact_mod_cast ht
      have h2 : (s:ℝ)+1 ≤ 4*t := by exact_mod_cast hu
      linarith
    have he : cost t (s+1) = cost t s * (10/9:ℝ) := by
      unfold cost
      rw [← add_assoc (t+1) s,pow_succ]
      ring
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < s+2 by positivity)
    rw [he,mul_assoc,mul_assoc,B_ratio (by omega)]
    exact (mul_le_mul hc hr (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)

lemma cost_general (hS : 0 ≤ S) (hr : S ≤ 3) (ht : 7 ≤ t) (hs : 3*t ≤ s+1)
    (hu : s ≤ 4*t) (d : ℕ) :
    83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d) * S^t ≤ 2 * (B t s : ℝ) := by
  refine le_trans ?_ (cost_le ht hs hu)
  unfold cost
  gcongr
  · norm_num
  · omega
end Small
end GammaProg
end
end

/- Nine -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma middle_nine (ht : 7 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : 3*t ≤ s+1) (hu : s ≤ 4*t) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let S := Real.sqrt (Fintype.card K)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hr : S ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  rw [budget_split (by positivity) (by omega : 1 ≤ t)]
  refine reduction hg ha (by positivity) fun χ hχ => ?_
  have h1 := (sharp_coeffs hg hsq hχ d (t+1+s-d)).1
  have h2 := Analytic.mob_nine hg hsq hχ h (t+1+s-d)
  rw [he,Nat.add_sub_cancel] at h1 h2
  have hdn : d ≤ t+1+s := by omega
  rw [tw_eq χ hdn,norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d) * S^t) * S^(s+1) := by
      have hpow : S^d * S^(t+1+s-d) = S^t * S^(s+1) := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hdn,Nat.add_assoc,Nat.add_comm 1 s]
      dsimp only [S] at *
      linear_combination (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d)) * hpow
    _ ≤ (t.choose d : ℝ) * (2*B t s) * S^(s+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_general hS hr ht hs hu d)
        (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      unfold S
      have ht' : 0 ≤ ((t+1).choose d : ℝ)*A t s*Real.sqrt (Fintype.card K)^s := by positivity
      linarith

lemma split (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9) (s : ℕ) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  by_cases hs : s+2 ≤ 3*t
  · by_cases hu : t ≤ 2*s ∨ t+1-d ≤ s
    · exact short_pair ht hd hg he ha h hs hu
    exact short_trivial ht hg he ha h (by omega) (by omega)
  have hS : Real.sqrt (Fintype.card K) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  by_cases hu : 4*t ≤ s
  · apply long_range ht hd hg he hsq ha
    have hx : (4:ℝ)*t ≤ s := by exact_mod_cast hu
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  by_cases he' : t ≤ 6
  · have hw := via_chars hg hsq ha (show d ≤ t+1+s by omega)
    rw [he] at hw
    exact hw.trans (six_budget (by positivity) hS ht he' (by omega) _)
  exact middle_nine (by omega) hd hg he hsq ha h (by omega) (by omega)

theorem small_fields (h : Fintype.card K ≤ 9) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  simpa only [Nat.add_sub_of_le hn] using split (t := t) (d := d) (by omega) (by omega)
    hmon he hsq ha h (n-(t+1))
end Small
end GammaProg
end
end

end
