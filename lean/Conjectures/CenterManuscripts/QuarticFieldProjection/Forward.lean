import Mathlib
import Conjectures.CenterManuscripts.QuarticParameterPrimePowers
import Conjectures.CenterManuscripts.QuarticNormObstruction
import Conjectures.CenterManuscripts.QuarticFieldProjection.Polys
import Conjectures.CenterManuscripts.QuarticFieldProjection.RingJets

open Polynomial NumberField
open scoped BigOperators

namespace QFP

noncomputable section

def solPred (b : ℕ) (a c : ℤ) {K : Type} [Field K] (z x y : RatFunc K) : Prop :=
  let U : Polynomial (RatFunc K) := Polynomial.X
  Polynomial.resultant ((U - 2) ^ 4 - Polynomial.C (c + dInt b * y) * U)
    ((U - 2) ^ 2 * (1 + Polynomial.C (dInt b * z) * (U - 2)) - Polynomial.C (a + dInt b * x) * U) = 0

def ratPred {K : Type} [Field K] (x : RatFunc K) : Prop :=
  ∃ f g : Polynomial ℤ, g ≠ 0 ∧
    x = Polynomial.aeval (RatFunc.X : RatFunc K) f / Polynomial.aeval (RatFunc.X : RatFunc K) g

lemma aeval_int_ne_zero {K : Type} [Field K] [CharZero K] {f : ℤ[X]} (hf : f ≠ 0) :
    Polynomial.aeval (RatFunc.X : RatFunc K) f ≠ 0 := by
  rw [← ιOK_map_int_eq_aeval]
  intro h0
  have h1 : f.map (Int.castRingHom (𝓞 K)) = 0 :=
    ιOK_injective K (h0.trans (map_zero (ιOK K)).symm)
  exact hf (Polynomial.map_injective _ Int.cast_injective (h1.trans (Polynomial.map_zero _).symm))

lemma ratPred_aeval {K : Type} [Field K] (f : ℤ[X]) :
    ratPred (Polynomial.aeval (RatFunc.X : RatFunc K) f) :=
  ⟨f, 1, one_ne_zero, by simp⟩

lemma ratPred_int {K : Type} [Field K] (z : ℤ) : ratPred (z : RatFunc K) :=
  ⟨C z, 1, one_ne_zero, by simp⟩

lemma ratPred_ofNat {K : Type} [Field K] (n : ℕ) [n.AtLeastTwo] :
    ratPred (OfNat.ofNat n : RatFunc K) :=
  ⟨C (OfNat.ofNat n : ℤ), 1, one_ne_zero, by rw [map_one, div_one, aeval_C]; simp⟩

lemma ratPred_one {K : Type} [Field K] : ratPred (1 : RatFunc K) :=
  ⟨1, 1, one_ne_zero, by simp⟩

lemma ratPred_add {K : Type} [Field K] [CharZero K] {x y : RatFunc K}
    (hx : ratPred x) (hy : ratPred y) : ratPred (x + y) := by
  rcases hx with ⟨f1, g1, hg1, rfl⟩
  rcases hy with ⟨f2, g2, hg2, rfl⟩
  refine ⟨f1 * g2 + f2 * g1, g1 * g2, mul_ne_zero hg1 hg2, ?_⟩
  have h1 : Polynomial.aeval (RatFunc.X : RatFunc K) g1 ≠ 0 := aeval_int_ne_zero hg1
  have h2 : Polynomial.aeval (RatFunc.X : RatFunc K) g2 ≠ 0 := aeval_int_ne_zero hg2
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp [h1, h2]

lemma ratPred_sub {K : Type} [Field K] [CharZero K] {x y : RatFunc K}
    (hx : ratPred x) (hy : ratPred y) : ratPred (x - y) := by
  rcases hx with ⟨f1, g1, hg1, rfl⟩
  rcases hy with ⟨f2, g2, hg2, rfl⟩
  refine ⟨f1 * g2 - f2 * g1, g1 * g2, mul_ne_zero hg1 hg2, ?_⟩
  have h1 : Polynomial.aeval (RatFunc.X : RatFunc K) g1 ≠ 0 := aeval_int_ne_zero hg1
  have h2 : Polynomial.aeval (RatFunc.X : RatFunc K) g2 ≠ 0 := aeval_int_ne_zero hg2
  rw [map_sub, map_mul, map_mul, map_mul]
  field_simp [h1, h2]

lemma ratPred_mul {K : Type} [Field K] [CharZero K] {x y : RatFunc K}
    (hx : ratPred x) (hy : ratPred y) : ratPred (x * y) := by
  rcases hx with ⟨f1, g1, hg1, rfl⟩
  rcases hy with ⟨f2, g2, hg2, rfl⟩
  refine ⟨f1 * f2, g1 * g2, mul_ne_zero hg1 hg2, ?_⟩
  rw [map_mul, map_mul, div_mul_div_comm]

lemma ratPred_div {K : Type} [Field K] [CharZero K] {x y : RatFunc K}
    (hx : ratPred x) (hy : ratPred y) (hy0 : y ≠ 0) : ratPred (x / y) := by
  rcases hx with ⟨f1, g1, hg1, rfl⟩
  rcases hy with ⟨f2, g2, hg2, rfl⟩
  have hf2 : f2 ≠ 0 := by
    rintro rfl; simp at hy0
  refine ⟨f1 * g2, g1 * f2, mul_ne_zero hg1 hf2, ?_⟩
  rw [map_mul, map_mul, div_div_div_eq]

lemma ratPred_pow {K : Type} [Field K] [CharZero K] {x : RatFunc K}
    (hx : ratPred x) : ∀ n : ℕ, ratPred (x ^ n)
  | 0 => by rw [pow_zero]; exact ratPred_one
  | n + 1 => by rw [pow_succ]; exact ratPred_mul (ratPred_pow hx n) hx

lemma ratPred_zpow {K : Type} [Field K] [CharZero K] {x : RatFunc K}
    (hx : ratPred x) (hx0 : x ≠ 0) (t : ℤ) : ratPred (x ^ t) := by
  cases t with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact ratPred_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one_div]
    exact ratPred_div ratPred_one (ratPred_pow hx (n + 1)) (pow_ne_zero _ hx0)

lemma ratPred_finset_prod {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (f : ι → RatFunc K) (hf : ∀ i ∈ s, ratPred (f i)) : ratPred (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ratPred_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact ratPred_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma no_int_solution {K : Type} [Field K] [NumberField K]
    {b : ℕ} (hb : 0 < b) {a c : ℤ}
    (ha0 : 0 ≤ a) (hal : a < dInt b) (hc0 : 0 ≤ c) (hcl : c < dInt b)
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    (e : ℤ) {x y : RatFunc K}
    (hx : ∃ kx : K, IsIntegral ℤ kx ∧ algebraMap K (RatFunc K) kx = x)
    (hy : ∃ ky : K, IsIntegral ℤ ky ∧ algebraMap K (RatFunc K) ky = y) :
    ¬ solPred b a c (e : RatFunc K) x y := by
  intro hsol
  rcases hx with ⟨kx, hkx, rfl⟩
  rcases hy with ⟨ky, hky, rfl⟩
  let xOK : 𝓞 K := ⟨kx, hkx⟩
  let yOK : 𝓞 K := ⟨ky, hky⟩
  let jOK : 𝓞 K →+* RatFunc K := (algebraMap K (RatFunc K)).comp (algebraMap (𝓞 K) K)
  have hjOK : Function.Injective jOK :=
    (algebraMap K (RatFunc K)).injective.comp Subtype.val_injective
  let UOK : (𝓞 K)[X] := Polynomial.X
  let fOK : (𝓞 K)[X] := (UOK - 2) ^ 4 - Polynomial.C ((c : 𝓞 K) + (dInt b : 𝓞 K) * yOK) * UOK
  let gOK : (𝓞 K)[X] := (UOK - 2) ^ 2 * (1 + Polynomial.C ((dInt b : 𝓞 K) * (e : 𝓞 K)) * (UOK - 2)) -
    Polynomial.C ((a : 𝓞 K) + (dInt b : 𝓞 K) * xOK) * UOK
  have hresOK : fOK.resultant gOK = 0 := by
    apply hjOK
    rw [map_zero]
    have hfmap : fOK.map jOK =
        (Polynomial.X - 2) ^ 4 - Polynomial.C ((c : RatFunc K) + (dInt b : RatFunc K) *
          algebraMap K (RatFunc K) ky) * Polynomial.X := by
      dsimp [fOK, UOK]
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat]
      rw [jOK.map_add, jOK.map_mul, map_intCast jOK, map_intCast jOK]
      rfl
    have hgmap : gOK.map jOK =
        (Polynomial.X - 2) ^ 2 * (1 + Polynomial.C ((dInt b : RatFunc K) * (e : RatFunc K)) *
          (Polynomial.X - 2)) - Polynomial.C ((a : RatFunc K) + (dInt b : RatFunc K) *
          algebraMap K (RatFunc K) kx) * Polynomial.X := by
      dsimp [gOK, UOK]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C]
      rw [jOK.map_add, jOK.map_mul, jOK.map_mul, map_intCast jOK, map_intCast jOK,
        map_intCast jOK]
      rfl
    have hrm := Polynomial.resultant_map_map fOK gOK fOK.natDegree gOK.natDegree jOK
    have hdf : (fOK.map jOK).natDegree = fOK.natDegree := Polynomial.natDegree_map_eq_of_injective hjOK fOK
    have hdg : (gOK.map jOK).natDegree = gOK.natDegree := Polynomial.natDegree_map_eq_of_injective hjOK gOK
    rw [← hrm, ← hdf, ← hdg, hfmap, hgmap]
    exact hsol
  have h73OK : ¬ IsUnit (73 : 𝓞 K) := by
    intro hu
    have hd : (73 : 𝓞 K) ∣ (1 : 𝓞 K) := hu.dvd
    have hdZ : (73 : ℤ) ∣ 1 := int_dvd_of_OK_dvd (K := K) (by simpa using hd)
    omega
  obtain ⟨u, ⟨_, _, hu16, hu5⟩, _⟩ :=
    Conjectures.CenterManuscripts.QuarticParameterPrimePowers b hb a c ha0 hal hc0 hcl had hcd
      (𝓞 K) h73OK (e : 𝓞 K) xOK yOK hresOK
  exact OK_no_dvd16_mod_five hb hcase hu16 hu5

lemma factor_unit_BSub {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K) (b m : ℕ)
    (u : BSub p b m K) (hu16 : u ∣ 16) :
    ∃ (CK : 𝓞 K) (k : ℤ) (n : Fin (m + 1) → ℤ),
      CK ∣ 16 ∧
      u.val = algebraMap K (RatFunc K) (CK : K) *
        (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
        ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i) := by
  obtain ⟨v, hv⟩ := hu16
  obtain ⟨a, P, hP⟩ := BSub_denominators hp u.property
  obtain ⟨b', Q, hQ⟩ := BSub_denominators hp v.property
  have h16 : (ιOK K P) * (ιOK K Q) =
      16 * (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m)) ^ (a + b') := by
    have huv : u.val * v.val = 16 := (congrArg Subtype.val hv).symm
    rw [← hP, ← hQ, pow_add]
    linear_combination (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m)) ^ a *
      (Polynomial.aeval (RatFunc.X : RatFunc K) (FZ p b m)) ^ b' * huv
  have hPQ : P * Q = C (16 : 𝓞 K) * (FZ_OK p b m K) ^ (a + b') := by
    apply ιOK_injective K
    rw [map_mul, map_mul, map_pow, ιOK_C, show ((16 : 𝓞 K) : K) = 16 by rfl, map_ofNat,
      FZ_OK, ιOK_map_int_eq_aeval]
    exact h16
  have hFZ_mapK : (FZ_OK p b m K).map (algebraMap (𝓞 K) K) = (FZ p b m).map (Int.castRingHom K) := by
    rw [FZ_OK, Polynomial.map_map]; congr 1
  have hdvdK : P.map (algebraMap (𝓞 K) K) ∣ ((FZ p b m).map (Int.castRingHom K)) ^ (a + b') := by
    refine ⟨C (16 : K)⁻¹ * Q.map (algebraMap (𝓞 K) K), ?_⟩
    have hmap : P.map (algebraMap (𝓞 K) K) * Q.map (algebraMap (𝓞 K) K) =
        C (16 : K) * ((FZ p b m).map (Int.castRingHom K)) ^ (a + b') := by
      have h1 := congrArg (Polynomial.map (algebraMap (𝓞 K) K)) hPQ
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_ofNat, Polynomial.map_pow,
        hFZ_mapK] at h1
      exact h1
    calc ((FZ p b m).map (Int.castRingHom K)) ^ (a + b')
        = C (16 : K)⁻¹ * (C (16 : K) * ((FZ p b m).map (Int.castRingHom K)) ^ (a + b')) := by
            rw [← mul_assoc, ← C_mul]; norm_num
      _ = C (16 : K)⁻¹ * (P.map (algebraMap (𝓞 K) K) * Q.map (algebraMap (𝓞 K) K)) := by rw [hmap]
      _ = P.map (algebraMap (𝓞 K) K) * (C (16 : K)⁻¹ * Q.map (algebraMap (𝓞 K) K)) := by ring
  let q : Option (Fin (m + 1)) → K[X] := fun o =>
    match o with
    | none => (gZ p b m).map (Int.castRingHom K)
    | some i => (fZ p b m i).map (Int.castRingHom K)
  have hqPrime : ∀ o ∈ (Finset.univ : Finset (Option (Fin (m + 1)))), Prime (q o) := by
    intro o _
    cases o with
    | none => exact (gZ_mapK_irreducible hp hnd b m).prime
    | some i => exact (fZ_mapK_irreducible hp hnd b m i).prime
  have hFprod : ((FZ p b m).map (Int.castRingHom K)) ^ (a + b') =
      ∏ o : Option (Fin (m + 1)), (q o) ^ (a + b') := by
    rw [FZ, Polynomial.map_mul, Polynomial.map_prod, mul_pow, Fintype.prod_option, Finset.prod_pow]
  rw [hFprod] at hdvdK
  obtain ⟨c, r, hc0, hPeq⟩ := dvd_prod_primes Finset.univ q hqPrime (a + b') _ hdvdK
  have hmap_aeval : ∀ s : ℤ[X],
      algebraMap K[X] (RatFunc K) (s.map (Int.castRingHom K)) =
        Polynomial.aeval (RatFunc.X : RatFunc K) s := by
    intro s
    rw [← ιOK_map_int_eq_aeval]
    change algebraMap K[X] (RatFunc K) _ =
      algebraMap K[X] (RatFunc K) ((s.map (Int.castRingHom (𝓞 K))).map (algebraMap (𝓞 K) K))
    rw [Polynomial.map_map]; congr 2
  have hP_rf : ιOK K P = algebraMap K (RatFunc K) c *
      (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ (r none) *
      ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (r (some i)) := by
    have h1 := congrArg (algebraMap K[X] (RatFunc K)) hPeq
    rw [Fintype.prod_option] at h1
    change algebraMap K[X] (RatFunc K) (P.map (algebraMap (𝓞 K) K)) = _
    rw [h1, map_mul, map_mul, map_pow, map_prod, RatFunc.algebraMap_C]
    simp only [q, map_pow, hmap_aeval, mul_assoc]
    rfl
  set k : ℤ := (r none : ℤ) - (a : ℤ)
  set n : Fin (m + 1) → ℤ := fun i => (r (some i) : ℤ) - (a : ℤ)
  have hg0 : Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m) ≠ 0 := by
    intro h0
    have hF := aeval_FZ_ne_zero hp b m K
    rw [FZ, map_mul, h0, zero_mul] at hF
    exact hF rfl
  have hf0 : ∀ i : Fin (m + 1), Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i) ≠ 0 := by
    intro i h0
    have hF := aeval_FZ_ne_zero hp b m K
    rw [FZ, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at hF
    exact hF rfl
  have hu_eq : u.val = algebraMap K (RatFunc K) c *
      (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
      ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i) := by
    apply mul_right_cancel₀ (pow_ne_zero a (aeval_FZ_ne_zero hp b m K))
    rw [hP, hP_rf, FZ, map_mul, map_prod, mul_pow, ← Finset.prod_pow]
    have hg_pow : (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
        (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ a =
        (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ (r none) := by
      rw [← zpow_natCast _ a, ← zpow_add₀ hg0]; simp [k]
    have hf_pow : (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) *
        (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ a) =
        ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (r (some i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast _ a, ← zpow_add₀ (hf0 i)]; simp [n]
    calc algebraMap K (RatFunc K) c *
            (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ (r none) *
            ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (r (some i))
        = algebraMap K (RatFunc K) c *
            ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
              (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ a) *
            ((∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) *
              (∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ a)) := by
            rw [hg_pow, hf_pow]
      _ = (algebraMap K (RatFunc K) c *
            (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
            ∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) *
            ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ a *
              ∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ a) := by ring
  have zpow_mem_B : ∀ (x : BSub p b m K), IsUnit x → ∀ t : ℤ, x.val ^ t ∈ BSub p b m K := by
    intro x hx t
    obtain ⟨ux, hux⟩ := hx
    have hval : ((ux ^ t : (BSub p b m K)ˣ) : BSub p b m K).val = x.val ^ t := by
      have h1 : x.val = (ux : BSub p b m K).val := congrArg Subtype.val hux.symm
      rw [h1]
      have hx0 : (ux : BSub p b m K).val ≠ 0 := by
        intro h0
        have hu1 : (ux : BSub p b m K) * ((ux⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) = 1 := ux.mul_inv
        have hval1 := congrArg Subtype.val hu1
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at hval1
        exact zero_ne_one hval1
      induction t with
      | zero => simp
      | succ d ih => rw [zpow_add_one₀ hx0, zpow_add_one, Units.val_mul, Subalgebra.coe_mul, ih]
      | pred d ih =>
        rw [zpow_sub_one₀ hx0, zpow_sub_one, Units.val_mul, Subalgebra.coe_mul, ih]
        congr 1
        exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val ux.mul_inv)
    exact hval ▸ ((ux ^ t : (BSub p b m K)ˣ) : BSub p b m K).property
  have hc_mem : algebraMap K (RatFunc K) c ∈ BSub p b m K := by
    have heq : algebraMap K (RatFunc K) c =
        u.val * (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ (-k) *
        ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (-n i) := by
      rw [hu_eq, zpow_neg, mul_assoc (algebraMap K (RatFunc K) c)]
      have hfp : (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) *
          (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (-n i)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (hf0 i))]
      calc algebraMap K (RatFunc K) c
          = algebraMap K (RatFunc K) c *
              ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
                ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k)⁻¹) *
              ((∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) *
                (∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (-n i))) := by
              rw [mul_inv_cancel₀ (zpow_ne_zero _ hg0), hfp, mul_one, mul_one]
        _ = (algebraMap K (RatFunc K) c *
              ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
                ∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i))) *
              ((Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k)⁻¹ *
              ∏ i, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (-n i) := by ring
    rw [heq]
    exact (BSub p b m K).mul_mem
      ((BSub p b m K).mul_mem u.property (zpow_mem_B _ (BSub_gZ_isUnit hp b m K) (-k)))
      ((BSub p b m K).prod_mem fun i _ => zpow_mem_B _ (BSub_fZ_isUnit hp b m K i) (-n i))
  have hc16_mem : algebraMap K (RatFunc K) (16 / c) ∈ BSub p b m K := by
    have huv : u.val * v.val = 16 := (congrArg Subtype.val hv).symm
    have heq : algebraMap K (RatFunc K) (16 / c) =
        v.val * (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
        ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i) := by
      have hc_rf : algebraMap K (RatFunc K) c ≠ 0 := by
        intro h0; exact hc0 ((algebraMap K (RatFunc K)).injective (h0.trans (map_zero _).symm))
      apply mul_left_cancel₀ hc_rf
      rw [← map_mul, mul_div_cancel₀ _ hc0, map_ofNat]
      calc (16 : RatFunc K) = u.val * v.val := huv.symm
        _ = algebraMap K (RatFunc K) c * (v.val *
            (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
            ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) := by
            rw [hu_eq]; ring
    rw [heq]
    exact (BSub p b m K).mul_mem
      ((BSub p b m K).mul_mem v.property (zpow_mem_B _ (BSub_gZ_isUnit hp b m K) k))
      ((BSub p b m K).prod_mem fun i _ => zpow_mem_B _ (BSub_fZ_isUnit hp b m K i) (n i))
  have hc_int : IsIntegral ℤ c := BSub_inter_K hp c hc_mem
  have hc16_int : IsIntegral ℤ (16 / c) := BSub_inter_K hp (16 / c) hc16_mem
  let CK : 𝓞 K := ⟨c, hc_int⟩
  let C16 : 𝓞 K := ⟨16 / c, hc16_int⟩
  have hCdvd : CK ∣ 16 := by
    refine ⟨C16, Subtype.ext ?_⟩
    change (16 : K) = c * (16 / c)
    rw [mul_div_cancel₀ _ hc0]
  exact ⟨CK, k, n, hCdvd, hu_eq⟩

abbrev QOK (b : ℕ) (K : Type) [Field K] :=
  (𝓞 K) ⧸ Ideal.span ({(dInt b : 𝓞 K)} : Set (𝓞 K))

abbrev mkOK (b : ℕ) (K : Type) [Field K] : 𝓞 K →+* QOK b K :=
  Ideal.Quotient.mk (Ideal.span ({(dInt b : 𝓞 K)} : Set (𝓞 K)))

lemma mkOK_five_isUnit (b : ℕ) (K : Type) [Field K] : IsUnit (mkOK b K 5) := by
  have hcop : IsCoprime (5 : ℤ) (dInt b) :=
    (show IsCoprime (5 : ℤ) 73 from ⟨-29, 2, by norm_num⟩).pow_right
  obtain ⟨r, s, hrs⟩ := hcop
  apply isUnit_iff_exists_inv.mpr
  refine ⟨mkOK b K (r : 𝓞 K), ?_⟩
  rw [← map_mul, ← map_one (mkOK b K), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨-(s : 𝓞 K), ?_⟩
  have h1 : (5 : 𝓞 K) * (r : 𝓞 K) - 1 = (dInt b : 𝓞 K) * (-(s : 𝓞 K)) := by
    have hz : (5 : ℤ) * r - 1 = dInt b * (-s) := by linarith
    have hc := congrArg (Int.castRingHom (𝓞 K)) hz
    simpa using hc
  exact h1

lemma eval_zero_mod_d {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (b m : ℕ)
    (u : BSub p b m K) (hu5 : (dInt b : BSub p b m K) ∣ u - 5)
    (CK : 𝓞 K) (k : ℤ) (n : Fin (m + 1) → ℤ)
    (hu_eq : u.val = algebraMap K (RatFunc K) (CK : K) *
      (Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m)) ^ k *
      ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i)) :
    mkOK b K CK * (((mkOK_five_isUnit b K).unit ^ k : (QOK b K)ˣ) : QOK b K) = mkOK b K 5 := by
  let ev0OK : (𝓞 K)[X] →+* QOK b K := (mkOK b K).comp (Polynomial.evalRingHom 0)
  have hevF : IsUnit (ev0OK (FZ_OK p b m K)) := by
    have h0 : eval 0 (FZ_OK p b m K) = 5 := by
      rw [FZ_OK, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, FZ_eval_zero hp b m]
      simp
    change IsUnit (mkOK b K (eval 0 (FZ_OK p b m K)))
    rw [h0]
    exact mkOK_five_isUnit b K
  let ψ : (𝓞 K)[X] →+* BSub p b m K :=
    (ιOK K).codRestrict (BSub p b m K).toSubring ιOK_mem_BSub
  let _ := ψ.toAlgebra
  have _ : IsLocalization.Away (FZ_OK p b m K) (BSub p b m K) := BSub_isLocalization hp b m K
  let ev0B : BSub p b m K →+* QOK b K := IsLocalization.Away.lift (FZ_OK p b m K) hevF
  have hev_ι : ∀ q : (𝓞 K)[X], ev0B ⟨ιOK K q, ιOK_mem_BSub q⟩ = mkOK b K (eval 0 q) :=
    fun q => IsLocalization.Away.lift_eq (FZ_OK p b m K) hevF q
  have hev_aeval : ∀ q : ℤ[X],
      ev0B ⟨Polynomial.aeval (RatFunc.X : RatFunc K) q, aeval_int_mem_BSub q⟩ =
        mkOK b K ((eval 0 q : ℤ) : 𝓞 K) := by
    intro q
    have heq : (⟨Polynomial.aeval (RatFunc.X : RatFunc K) q, aeval_int_mem_BSub q⟩ : BSub p b m K) =
        ⟨ιOK K (q.map (Int.castRingHom (𝓞 K))), ιOK_mem_BSub _⟩ :=
      Subtype.ext (ιOK_map_int_eq_aeval q).symm
    rw [heq, hev_ι]
    congr 1
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
    rfl
  have hev_g : ev0B ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m), aeval_int_mem_BSub _⟩ =
      mkOK b K 5 := by
    rw [hev_aeval]
    have h0 : eval 0 (gZ p b m) = 5 := by simp [gZ, TZ, (degD_pos hp m).ne']
    rw [h0]; simp
  have hev_f : ∀ i : Fin (m + 1),
      ev0B ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i), aeval_int_mem_BSub _⟩ = 1 := by
    intro i
    rw [hev_aeval]
    have h0 : eval 0 (fZ p b m i) = 1 := by
      simp [fZ, TZ, (sExp_pos i.val).ne', (fShift_pos hp m i).ne']
    rw [h0]; simp
  have hev_u : ev0B u = mkOK b K 5 := by
    obtain ⟨w, hw⟩ := hu5
    have h1 := congrArg ev0B hw
    have hd0 : ev0B (dInt b : BSub p b m K) = 0 := by
      rw [map_intCast]
      have hmk : (dInt b : QOK b K) = mkOK b K (dInt b : 𝓞 K) := by rw [map_intCast]
      rw [hmk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [map_sub, map_ofNat, map_mul, hd0, zero_mul] at h1
    have h5 : (5 : QOK b K) = mkOK b K 5 := by rw [map_ofNat]
    rw [h5] at h1
    exact sub_eq_zero.mp h1
  obtain ⟨ug, hug⟩ := BSub_gZ_isUnit hp b m K
  choose uf huf using BSub_fZ_isUnit hp b m K
  let CB : BSub p b m K := ⟨ιOK K (C CK), ιOK_mem_BSub _⟩
  have hCB_val : CB.val = algebraMap K (RatFunc K) (CK : K) := ιOK_C CK
  have huB : u = CB * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K) *
      ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K) := by
    apply Subtype.ext
    have hmap : (CB * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K) *
        ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K)).val =
        CB.val * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K).val *
          ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K).val := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
      congr 1
      exact map_prod (BSub p b m K).val
        (fun i : Fin (m + 1) => ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K)) Finset.univ
    rw [hmap, hCB_val, hu_eq]
    have hval_u : ∀ (x : (BSub p b m K)ˣ) (t : ℤ),
        ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K).val = (x : BSub p b m K).val ^ t := by
      intro x t
      have hx0 : (x : BSub p b m K).val ≠ 0 := by
        intro h0
        have h1 := congrArg Subtype.val x.mul_inv
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      induction t with
      | zero => simp
      | succ d ih => rw [zpow_add_one, zpow_add_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
      | pred d ih =>
        rw [zpow_sub_one, zpow_sub_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
        congr 1
        exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val x.mul_inv)
    rw [hval_u ug k, hug]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hval_u (uf i) (n i), huf i]
  have h1 := congrArg ev0B huB
  rw [hev_u, map_mul, map_mul, map_prod] at h1
  have hmap_u : ∀ (x : (BSub p b m K)ˣ) (y : (QOK b K)ˣ),
      ev0B (x : BSub p b m K) = (y : QOK b K) → ∀ t : ℤ,
      ev0B ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K) = ((y ^ t : (QOK b K)ˣ) : QOK b K) := by
    intro x y hxy t
    have hinv_eq : ev0B ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) =
        ((y⁻¹ : (QOK b K)ˣ) : QOK b K) := by
      apply y.isUnit.mul_left_cancel
      rw [Units.mul_inv, ← hxy, ← map_mul, x.mul_inv, map_one]
    induction t with
    | zero => simp
    | succ d ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, hxy, zpow_add_one, Units.val_mul]
    | pred d ih => rw [zpow_sub_one, Units.val_mul, map_mul, ih, hinv_eq, zpow_sub_one, Units.val_mul]
  have hev_CB : ev0B CB = mkOK b K CK := by
    dsimp [CB]; rw [hev_ι, eval_C]
  rw [hev_CB, hmap_u ug (mkOK_five_isUnit b K).unit (by
    rw [hug, hev_g, (mkOK_five_isUnit b K).unit_spec]) k] at h1
  have hfp : (∏ i : Fin (m + 1), ev0B ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hmap_u (uf i) 1 (by rw [huf i, hev_f i]; rfl) (n i), one_zpow, Units.val_one]
  rw [hfp, mul_one] at h1
  exact h1.symm

lemma zpow_one_add_J_mod3 (p m : ℕ) (K : Type) [Field K] [CharZero K] (a : K[X]) (n : ℤ) :
    let u : (QRing p m K)ˣ := (mkQ_one_add_J_isUnit p m K a).unit
    ∃ w : K[X], ((u ^ n : (QRing p m K)ˣ) : QRing p m K) =
      mkQ p m K (1 + C (n : K) * a * JTK K p m +
        C ((n : K) * ((n : K) - 1) / 2) * a ^ 2 * (JTK K p m) ^ 2 +
        w * (JTK K p m) ^ 3) := by
  intro u
  have hu : (u : QRing p m K) = mkQ p m K (1 + a * JTK K p m) :=
    (mkQ_one_add_J_isUnit p m K a).unit_spec
  have hui : ((u⁻¹ : (QRing p m K)ˣ) : QRing p m K) =
      mkQ p m K (1 - a * JTK K p m + a ^ 2 * (JTK K p m) ^ 2 - a ^ 3 * (JTK K p m) ^ 3) := by
    apply u.isUnit.mul_left_cancel
    rw [Units.mul_inv, hu, ← map_mul, ← map_one (mkQ p m K), mkQ_eq_iff]
    exact ⟨a ^ 4, by ring⟩
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    rw [zpow_add_one, Units.val_mul, hw, hu, ← map_mul]
    set c1 : K := ((d : ℤ) : K)
    set c2 : K := c1 * (c1 - 1) / 2
    refine ⟨w + C c2 * a ^ 3, ?_⟩
    rw [mkQ_eq_iff]
    refine ⟨w * a, ?_⟩
    have hc1 : C (((((d : ℤ) + 1 : ℤ) : K))) = C c1 + 1 := by dsimp [c1]; push_cast; simp
    have hc2 : C ((((d : ℤ) + 1 : ℤ) : K) * ((((d : ℤ) + 1 : ℤ) : K) - 1) / 2) =
        C c2 + C c1 := by
      rw [← C_add]; congr 1; dsimp [c1, c2]; push_cast; ring
    have hc1' : C (((d : ℤ) : K)) = C c1 := rfl
    have hc2' : C (((d : ℤ) : K) * (((d : ℤ) : K) - 1) / 2) = C c2 := rfl
    rw [hc1, hc2, hc1', hc2']
    ring
  | pred d ih =>
    obtain ⟨w, hw⟩ := ih
    rw [zpow_sub_one, Units.val_mul, hw, hui, ← map_mul]
    set c1 : K := ((-(d : ℤ) : ℤ) : K)
    set c2 : K := c1 * (c1 - 1) / 2
    refine ⟨w - a ^ 3 - C c2 * a ^ 3 + C c1 * a ^ 3, ?_⟩
    rw [mkQ_eq_iff]
    have hc1 : C (((-(d : ℤ) - 1 : ℤ) : K)) = C c1 - 1 := by dsimp [c1]; push_cast; simp
    have hc2 : C (((-(d : ℤ) - 1 : ℤ) : K) * (((-(d : ℤ) - 1 : ℤ) : K) - 1) / 2) =
        C c2 - C c1 + 1 := by
      rw [← C_sub, ← C_1, ← C_add]; congr 1; dsimp [c1, c2]; push_cast; ring
    have hc1' : C (((-(d : ℤ) : ℤ) : K)) = C c1 := rfl
    have hc2' : C (((-(d : ℤ) : ℤ) : K) * (((-(d : ℤ) : ℤ) : K) - 1) / 2) = C c2 := rfl
    rw [hc1, hc2, hc1', hc2']
    refine ⟨(-C c1 * a ^ 4 + C c2 * a ^ 4 - w * a) +
        (w * a ^ 2 - C c2 * a ^ 5) * JTK K p m + (-w * a ^ 3) * (JTK K p m) ^ 2, ?_⟩
    ring

lemma zpow_gTK_mod2 (p m : ℕ) (K : Type) [Field K] [CharZero K] (k : ℤ) :
    let u : (QRing p m K)ˣ := (mkQ_gTK_isUnit p m K).unit
    ∃ w : K[X], ((u ^ k : (QRing p m K)ˣ) : QRing p m K) =
      mkQ p m K (C ((2 : K) ^ k) * (1 + C ((k : K) / 2) * JTK K p m + w * (JTK K p m) ^ 2)) := by
  intro u
  have hu : (u : QRing p m K) = mkQ p m K (gTK K p m) := (mkQ_gTK_isUnit p m K).unit_spec
  have h2isU : IsUnit (mkQ p m K (C (2 : K))) :=
    isUnit_iff_exists_inv.mpr ⟨mkQ p m K (C (2 : K)⁻¹), by rw [← map_mul, ← C_mul]; norm_num⟩
  set u2 : (QRing p m K)ˣ := h2isU.unit
  set u1 : (QRing p m K)ˣ := (mkQ_one_add_J_isUnit p m K (C (2 : K)⁻¹)).unit
  have hfac : u = u2 * u1 := by
    apply Units.ext
    rw [Units.val_mul, hu, h2isU.unit_spec, (mkQ_one_add_J_isUnit p m K (C (2 : K)⁻¹)).unit_spec,
      ← map_mul]
    congr 1
    rw [gTK_eq, JTK_eq]
    have h2 : C (2 : K) * C (2 : K)⁻¹ = (1 : K[X]) := by rw [← C_mul]; norm_num
    rw [mul_add, mul_one, ← mul_assoc, h2, one_mul, map_ofNat (C : K →+* K[X]) 2]
    ring
  have hu2k : ((u2 ^ k : (QRing p m K)ˣ) : QRing p m K) = mkQ p m K (C ((2 : K) ^ k)) := by
    have h2 : (u2 : QRing p m K) = mkQ p m K (C 2) := h2isU.unit_spec
    have h2i : ((u2⁻¹ : (QRing p m K)ˣ) : QRing p m K) = mkQ p m K (C (2 : K)⁻¹) := by
      apply u2.isUnit.mul_left_cancel
      rw [Units.mul_inv, h2, ← map_mul, ← C_mul]; norm_num
    induction k with
    | zero => simp
    | succ d ih =>
      rw [zpow_add_one, Units.val_mul, ih, h2, ← map_mul, ← C_mul, zpow_add_one₀ (by norm_num)]
    | pred d ih =>
      rw [zpow_sub_one, Units.val_mul, ih, h2i, ← map_mul, ← C_mul, zpow_sub_one₀ (by norm_num)]
  obtain ⟨w, hw⟩ := zpow_one_add_J_mod3 p m K (C (2 : K)⁻¹) k
  rw [hfac, mul_zpow u2 u1 k, Units.val_mul, hu2k, hw, ← map_mul]
  refine ⟨C ((k : K) * ((k : K) - 1) / 2) * C (2 : K)⁻¹ ^ 2 + w * JTK K p m, ?_⟩
  congr 1
  rw [show C ((k : K) / 2) = C (k : K) * C (2 : K)⁻¹ by rw [div_eq_mul_inv, C_mul]]
  ring

lemma prod_fTK_mod3 (p m : ℕ) (K : Type) [Field K] [CharZero K] (n : Fin (m + 1) → ℤ) :
    ∃ M w : K[X], M.coeff 0 = 0 ∧ M.natDegree ≤ 2 * 4 ^ m ∧
      (∏ i : Fin (m + 1), (((mkQ_fTK_isUnit p m K i).unit ^ (n i) : (QRing p m K)ˣ) : QRing p m K)) =
      mkQ p m K (1 + (∑ i : Fin (m + 1), C (2 * (n i : K)) * X ^ (sExp i.val)) * JTK K p m +
        M * (JTK K p m) ^ 2 + w * (JTK K p m) ^ 3) := by
  have hstep : ∀ S : Finset (Fin (m + 1)),
      ∃ M w : K[X], M.coeff 0 = 0 ∧ M.natDegree ≤ 2 * 4 ^ m ∧
        (∏ i ∈ S, (((mkQ_fTK_isUnit p m K i).unit ^ (n i) : (QRing p m K)ˣ) : QRing p m K)) =
        mkQ p m K (1 + (∑ i ∈ S, C (2 * (n i : K)) * X ^ (sExp i.val)) * JTK K p m +
          M * (JTK K p m) ^ 2 + w * (JTK K p m) ^ 3) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨M', w', hM'0, hM'deg, hS⟩ := ih
      have hui : (mkQ_fTK_isUnit p m K i).unit =
          (mkQ_one_add_J_isUnit p m K (C 2 * X ^ (sExp i.val))).unit := by
        apply Units.ext
        rw [(mkQ_fTK_isUnit p m K i).unit_spec, (mkQ_one_add_J_isUnit p m K _).unit_spec, mkQ_fTK_eq]
      obtain ⟨wi, hwi⟩ := zpow_one_add_J_mod3 p m K (C 2 * X ^ (sExp i.val)) (n i)
      rw [Finset.prod_insert hi, hui, hwi, hS, ← map_mul, Finset.sum_insert hi]
      set Ai : K[X] := C (2 * (n i : K)) * X ^ (sExp i.val)
      set Bi : K[X] := C ((n i : K) * ((n i : K) - 1) / 2) * (C 2 * X ^ (sExp i.val)) ^ 2
      set AS : K[X] := ∑ j ∈ S, C (2 * (n j : K)) * X ^ (sExp j.val)
      have hAi_eq : C (n i : K) * (C 2 * X ^ (sExp i.val)) = Ai := by
        dsimp [Ai]; rw [map_mul]; ring
      have hMnew_c0 : (M' + Bi + Ai * AS).coeff 0 = 0 := by
        rw [coeff_add, coeff_add, hM'0, zero_add]
        have hBi0 : Bi.coeff 0 = 0 := by
          dsimp [Bi]
          rw [mul_pow, ← mul_assoc, ← pow_mul, ← C_pow, ← C_mul, coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => by have := sExp_pos i.val; omega), mul_zero]
        have hAi0 : Ai.coeff 0 = 0 := by
          dsimp [Ai]
          rw [coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne h).elim), mul_zero]
        rw [hBi0, zero_add, coeff_mul_zero_eq, hAi0, zero_mul]
      have hAi_deg : Ai.natDegree ≤ 4 ^ m := by
        dsimp [Ai]
        exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact sExp_le_pow i)
      have hBi_deg : Bi.natDegree ≤ 2 * 4 ^ m := by
        dsimp [Bi]
        rw [mul_pow, ← mul_assoc, ← pow_mul, ← C_pow, ← C_mul]
        exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; have := sExp_le_pow i; omega)
      have hAS_deg : AS.natDegree ≤ 4 ^ m := by
        dsimp [AS]
        exact le_trans (natDegree_sum_le S _) (Finset.sup_le fun j _ =>
          le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact sExp_le_pow j))
      have hMnew_deg : (M' + Bi + Ai * AS).natDegree ≤ 2 * 4 ^ m := by
        have h1 : (M' + Bi).natDegree ≤ 2 * 4 ^ m :=
          le_trans (natDegree_add_le _ _) (max_le hM'deg hBi_deg)
        have h2 : (Ai * AS).natDegree ≤ 2 * 4 ^ m := le_trans natDegree_mul_le (by omega)
        exact le_trans (natDegree_add_le _ _) (max_le h1 h2)
      refine ⟨M' + Bi + Ai * AS, w' + wi + Ai * M' + Bi * AS, hMnew_c0, hMnew_deg, ?_⟩
      rw [mkQ_eq_iff, hAi_eq]
      refine ⟨(Ai * w' + Bi * M' + wi * AS) + (Bi * w' + wi * M') * JTK K p m +
        (wi * w') * (JTK K p m) ^ 2, ?_⟩
      ring
  exact hstep Finset.univ

lemma rhoB_zpow_unit {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (x : (BSub p b m K)ˣ) (t : ℤ) :
    rhoB hp b m K ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K) =
      (((x.isUnit.map (rhoB hp b m K)).unit ^ t : (QRing p m K)ˣ) : QRing p m K) := by
  set ux : (QRing p m K)ˣ := (x.isUnit.map (rhoB hp b m K)).unit
  have hux : (ux : QRing p m K) = rhoB hp b m K (x : BSub p b m K) :=
    (x.isUnit.map (rhoB hp b m K)).unit_spec
  have huxi : ((ux⁻¹ : (QRing p m K)ˣ) : QRing p m K) =
      rhoB hp b m K ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) := by
    apply ux.isUnit.mul_left_cancel
    rw [Units.mul_inv, hux, ← (rhoB hp b m K).map_mul, x.mul_inv, (rhoB hp b m K).map_one]
  induction t with
  | zero => simp
  | succ d ih =>
    rw [zpow_add_one, Units.val_mul, (rhoB hp b m K).map_mul, ih, ← hux, zpow_add_one, Units.val_mul]
  | pred d ih =>
    rw [zpow_sub_one, Units.val_mul, (rhoB hp b m K).map_mul, ih, ← huxi, zpow_sub_one, Units.val_mul]

def uBOfExp {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (n : Fin (m + 1) → ℤ) : BSub p b m K :=
  ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m), aeval_int_mem_BSub _⟩ *
    ∏ i : Fin (m + 1), (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)

lemma uBOfExp_isUnit {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (n : Fin (m + 1) → ℤ) : IsUnit (uBOfExp hp b m K n) :=
  (BSub_gZ_isUnit hp b m K).mul (isUnit_finset_prod Finset.univ _ fun _ _ => Units.isUnit _)

lemma uBOfExp_val {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (n : Fin (m + 1) → ℤ) :
    (uBOfExp hp b m K n).val =
      Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m) *
        ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n i) := by
  dsimp [uBOfExp]
  congr 1
  change (BSub p b m K).val (∏ i : Fin (m + 1), _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hval_u : ∀ (x : (BSub p b m K)ˣ) (t : ℤ),
      ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K).val = (x : BSub p b m K).val ^ t := by
    intro x t
    have hx0 : (x : BSub p b m K).val ≠ 0 := by
      intro h0
      have h1 := congrArg Subtype.val x.mul_inv
      rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    induction t with
    | zero => simp
    | succ d ih => rw [zpow_add_one, zpow_add_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
    | pred d ih =>
      rw [zpow_sub_one, zpow_sub_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
      congr 1
      exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val x.mul_inv)
  change ((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ).val.val = _
  rw [hval_u, (BSub_fZ_isUnit hp b m K i).unit_spec]

lemma uBOfExp_rat {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (K : Type) [Field K] [CharZero K]
    (n : Fin (m + 1) → ℤ) : ratPred (uBOfExp hp b m K n).val := by
  rw [uBOfExp_val]
  refine ratPred_mul (ratPred_aeval _) (ratPred_finset_prod Finset.univ _ fun i _ => ?_)
  have hf0 : Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i) ≠ 0 := by
    intro h0
    have hF := aeval_FZ_ne_zero hp b m K
    rw [FZ, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at hF
    exact hF rfl
  exact ratPred_zpow (ratPred_aeval _) hf0 (n i)

lemma uBOfExp_injective {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K) (b m : ℕ) :
    Function.Injective (uBOfExp hp b m K) := by
  classical
  intro n1 n2 heq
  have hval : (uBOfExp hp b m K n1).val = (uBOfExp hp b m K n2).val := congrArg Subtype.val heq
  rw [uBOfExp_val, uBOfExp_val] at hval
  have hg0 : Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m) ≠ 0 := by
    intro h0
    have hF := aeval_FZ_ne_zero hp b m K
    rw [FZ, map_mul, h0, zero_mul] at hF
    exact hF rfl
  have hprod : (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n1 i)) =
      ∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (n2 i) :=
    mul_left_cancel₀ hg0 hval
  ext i0
  by_contra hne
  have hmap_aeval : ∀ s : ℤ[X],
      algebraMap K[X] (RatFunc K) (s.map (Int.castRingHom K)) =
        Polynomial.aeval (RatFunc.X : RatFunc K) s := by
    intro s
    rw [← ιOK_map_int_eq_aeval]
    change algebraMap K[X] (RatFunc K) _ =
      algebraMap K[X] (RatFunc K) ((s.map (Int.castRingHom (𝓞 K))).map (algebraMap (𝓞 K) K))
    rw [Polynomial.map_map]; congr 2
  have hf0 : ∀ i : Fin (m + 1), Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i) ≠ 0 := by
    intro i h0
    have hF := aeval_FZ_ne_zero hp b m K
    rw [FZ, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero] at hF
    exact hF rfl
  have hdiff : ∀ (d1 d2 : Fin (m + 1) → ℤ),
      (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d1 i)) =
      (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d2 i)) →
      d1 i0 < d2 i0 → False := by
    intro d1 d2 hp_eq hlt
    let Spos : Finset (Fin (m + 1)) := Finset.univ.filter fun i => d1 i < d2 i
    let Sneg : Finset (Fin (m + 1)) := Finset.univ.filter fun i => d2 i < d1 i
    have hi0_pos : i0 ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    let Ppos : K[X] := ∏ i ∈ Spos, ((fZ p b m i).map (Int.castRingHom K)) ^ (d2 i - d1 i).toNat
    let Pneg : K[X] := ∏ i ∈ Sneg, ((fZ p b m i).map (Int.castRingHom K)) ^ (d1 i - d2 i).toNat
    have hPP : Ppos = Pneg := by
      apply IsFractionRing.injective K[X] (RatFunc K)
      have h1 : (∏ i : Fin (m + 1),
          (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d2 i - d1 i)) = 1 := by
        have hmul : (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d1 i)) *
            (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d2 i - d1 i)) =
            (∏ i : Fin (m + 1), (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d1 i)) * 1 := by
          rw [mul_one, ← Finset.prod_mul_distrib, hp_eq]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_add₀ (hf0 i), add_sub_cancel]
        exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf0 i)) hmul
      have h2 : algebraMap K[X] (RatFunc K) Ppos * (algebraMap K[X] (RatFunc K) Pneg)⁻¹ = 1 := by
        rw [← h1]
        have hpos_eq : algebraMap K[X] (RatFunc K) Ppos =
            ∏ i ∈ Spos, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d2 i - d1 i) := by
          dsimp [Ppos]
          rw [map_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hlti : d1 i < d2 i := (Finset.mem_filter.mp hi).2
          rw [map_pow, hmap_aeval, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        have hneg_eq : (algebraMap K[X] (RatFunc K) Pneg)⁻¹ =
            ∏ i ∈ Sneg, (Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i)) ^ (d2 i - d1 i) := by
          dsimp [Pneg]
          rw [map_prod, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hgti : d2 i < d1 i := (Finset.mem_filter.mp hi).2
          rw [map_pow, hmap_aeval, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega)]
          congr 1; omega
        rw [hpos_eq, hneg_eq]
        have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
        rw [← Finset.prod_union hdisj]
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hnot
        have heqi : d2 i = d1 i := by
          simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          omega
        rw [heqi, sub_self, zpow_zero]
      have hneg0 : algebraMap K[X] (RatFunc K) Pneg ≠ 0 := by
        dsimp [Pneg]
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          rw [map_pow, hmap_aeval]; exact pow_ne_zero _ (hf0 i)
      exact (mul_inv_eq_one₀ hneg0).mp h2
    have hprime0 : Prime ((fZ p b m i0).map (Int.castRingHom K)) :=
      (fZ_mapK_irreducible hp hnd b m i0).prime
    have hdvd_pos : (fZ p b m i0).map (Int.castRingHom K) ∣ Ppos := by
      have hpos_exp : 0 < (d2 i0 - d1 i0).toNat := by omega
      have h1 : (fZ p b m i0).map (Int.castRingHom K) ∣
          ((fZ p b m i0).map (Int.castRingHom K)) ^ (d2 i0 - d1 i0).toNat :=
        dvd_pow_self _ hpos_exp.ne'
      exact h1.trans (Finset.dvd_prod_of_mem _ hi0_pos)
    rw [hPP] at hdvd_pos
    have hdvd_finset : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → K[X]),
        (fZ p b m i0).map (Int.castRingHom K) ∣ ∏ j ∈ s, f j →
        ∃ j ∈ s, (fZ p b m i0).map (Int.castRingHom K) ∣ f j := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]; intro h1; exact (hprime0.not_isUnit (isUnit_of_dvd_one h1)).elim
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]; intro h1
        rcases hprime0.dvd_or_dvd h1 with ha' | ht'
        · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
        · obtain ⟨j, hj, hjd⟩ := ih ht'; exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
    obtain ⟨j, hjS, hjdvd⟩ := hdvd_finset Sneg _ hdvd_pos
    have hjdvd1 : (fZ p b m i0).map (Int.castRingHom K) ∣ (fZ p b m j).map (Int.castRingHom K) :=
      hprime0.dvd_of_dvd_pow hjdvd
    have hirrj : Irreducible ((fZ p b m j).map (Int.castRingHom K)) :=
      fZ_mapK_irreducible hp hnd b m j
    have hne_ij : i0 ≠ j := by
      intro h; subst h
      have := (Finset.mem_filter.mp hjS).2
      omega
    obtain ⟨w, hw⟩ := hjdvd1
    rcases hirrj.isUnit_or_isUnit hw with hu0 | huw
    · exact hprime0.not_isUnit hu0
    · have hdeg_eq : ((fZ p b m j).map (Int.castRingHom K)).natDegree =
          ((fZ p b m i0).map (Int.castRingHom K)).natDegree := by
        rw [hw, natDegree_mul hprime0.ne_zero huw.ne_zero, natDegree_eq_zero_of_isUnit huw, add_zero]
      rw [fZ_mapK_natDegree hp b m j, fZ_mapK_natDegree hp b m i0] at hdeg_eq
      exact hne_ij (fDeg_injective hp m hdeg_eq).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdiff n1 n2 hprod hlt
  · exact hdiff n2 n1 hprod.symm hgt

lemma cusp_expansion_from_exponents {K : Type} [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) (b : ℕ) {m : ℕ}
    (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (z : ASub hp b H K) (n : Fin (m + 1) → ℤ) :
    let uB := uBOfExp hp b m K n
    let L : K[X] := 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
    ∃ M : K[X], M.coeff 0 = 0 ∧ M.natDegree ≤ 2 * 4 ^ m ∧
      (let aX : K[X] := C (2 : K)⁻¹ * L ^ 2
       let bX : K[X] := L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3
       aX.degree < (JTK K p m).degree ∧ bX.degree < (JTK K p m).degree ∧
       rhoB hp b m K (uB - 2) ^ 4 = 0 ∧
       rhoB hp b m K ((uB - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * ⟨z.val, z.property.1⟩ * (uB - 2))) =
         rhoB hp b m K uB * mkQ p m K (aX * (JTK K p m) ^ 2 + bX * (JTK K p m) ^ 3)) := by
  intro uB L
  obtain ⟨M0, w0, hM0c, hM0d, hprod⟩ := prod_fTK_mod3 p m K n
  set A0 : K[X] := ∑ i : Fin (m + 1), C (2 * (n i : K)) * X ^ (sExp i.val)
  have hrho_u : rhoB hp b m K uB =
      mkQ p m K (2 + L * JTK K p m + (A0 + C 2 * M0) * (JTK K p m) ^ 2 +
        (M0 + C 2 * w0) * (JTK K p m) ^ 3) := by
    dsimp [uB, uBOfExp]
    rw [(rhoB hp b m K).map_mul, map_prod (rhoB hp b m K)]
    have hg : rhoB hp b m K ⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m),
        aeval_int_mem_BSub _⟩ = mkQ p m K (2 + JTK K p m) := by
      rw [rhoB_aeval_int, scaleToT_gZ]
      congr 1; rw [gTK_eq, JTK_eq]; ring
    have hf : (∏ i : Fin (m + 1),
        rhoB hp b m K (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) =
        mkQ p m K (1 + A0 * JTK K p m + M0 * (JTK K p m) ^ 2 + w0 * (JTK K p m) ^ 3) := by
      rw [← hprod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [rhoB_zpow_unit]
      congr 2
      apply Units.ext
      rw [((BSub_fZ_isUnit hp b m K i).unit.isUnit.map (rhoB hp b m K)).unit_spec,
        (BSub_fZ_isUnit hp b m K i).unit_spec, rhoB_aeval_int, scaleToT_fZ,
        (mkQ_fTK_isUnit p m K i).unit_spec]
    rw [hg, hf, ← map_mul, mkQ_eq_iff]
    have hL : L = 1 + C 2 * A0 := by
      dsimp [L, A0]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← C_mul]
      congr 2; ring
    refine ⟨w0, ?_⟩
    rw [hL, map_ofNat (C : K →+* K[X]) 2]; ring
  set M : K[X] := A0 + C 2 * M0
  have hMc0 : M.coeff 0 = 0 := by
    dsimp [M, A0]
    rw [coeff_C_mul, hM0c, mul_zero, add_zero, sum_coeff_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne h).elim),
      mul_zero]
  have hA0d : A0.natDegree ≤ 4 ^ m := by
    dsimp [A0]
    exact le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ =>
      le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact sExp_le_pow j))
  have hMd : M.natDegree ≤ 2 * 4 ^ m := by
    dsimp [M]
    exact le_trans (natDegree_add_le _ _) (max_le (by omega) (le_trans (natDegree_C_mul_le _ _) hM0d))
  have hLd : L.natDegree ≤ 4 ^ m := by
    dsimp [L]
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ =>
      le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact sExp_le_pow j))
  set aX : K[X] := C (2 : K)⁻¹ * L ^ 2
  set bX : K[X] := L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3
  have h3lt := three_mul_pow_lt_degD hp m
  have haXd : aX.degree < (JTK K p m).degree := by
    rw [JTK_degree hp m]
    refine lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr ?_)
    have h1 : aX.natDegree ≤ 2 * 4 ^ m :=
      le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le (by omega))
    omega
  have hbXd : bX.degree < (JTK K p m).degree := by
    rw [JTK_degree hp m]
    refine lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr ?_)
    have h1 : (L * M).natDegree ≤ 3 * 4 ^ m := le_trans natDegree_mul_le (by omega)
    have h2 : (C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3).natDegree ≤ 3 * 4 ^ m :=
      le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_pow_le (by omega))
    have h3 : bX.natDegree ≤ 3 * 4 ^ m := le_trans (natDegree_add_le _ _) (max_le h1 h2)
    omega
  have hrho_u2 : rhoB hp b m K (uB - 2) =
      mkQ p m K (L * JTK K p m + M * (JTK K p m) ^ 2 + (M0 + C 2 * w0) * (JTK K p m) ^ 3) := by
    rw [(rhoB hp b m K).map_sub, map_ofNat (rhoB hp b m K) 2, hrho_u, mkQ_ofNat p m K 2, ← map_sub]
    congr 1; rw [map_ofNat (C : K →+* K[X]) 2]; ring
  have hY0 : rhoB hp b m K (uB - 2) ^ 4 = 0 := by
    rw [hrho_u2, ← map_pow, ← map_zero (mkQ p m K), mkQ_eq_iff, sub_zero]
    refine ⟨(L + M * JTK K p m + (M0 + C 2 * w0) * (JTK K p m) ^ 2) ^ 4, ?_⟩
    ring
  have hrho_z : ∃ wz : K[X], rhoB hp b m K ⟨z.val, z.property.1⟩ =
      mkQ p m K (C (piA hp b H K z) + wz * (JTK K p m) ^ 2) := by
    obtain ⟨pz, hpz⟩ := Ideal.Quotient.mk_surjective (rhoB hp b m K ⟨z.val, z.property.1⟩)
    have hz0 : jet0P p m K pz = C (piA hp b H K z) := by
      have := piA_eq_jet0 hp b H z; rw [← hpz] at this; exact this
    have hz1 : jet1P p m K pz = 0 := by
      have := z.property.2.2.1; rw [← hpz] at this; exact this
    refine ⟨jet2P p m K pz + jet3P p m K pz * JTK K p m + jet4Q p m K pz * (JTK K p m) ^ 2, ?_⟩
    rw [← hpz]
    congr 1
    have hd := jet_decomp p m K pz
    rw [hz0, hz1] at hd
    linear_combination hd
  obtain ⟨wz, hwz⟩ := hrho_z
  have hXeq : rhoB hp b m K
      ((uB - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * ⟨z.val, z.property.1⟩ * (uB - 2))) =
      rhoB hp b m K uB * mkQ p m K (aX * (JTK K p m) ^ 2 + bX * (JTK K p m) ^ 3) := by
    rw [(rhoB hp b m K).map_mul, map_pow (rhoB hp b m K), (rhoB hp b m K).map_add,
      (rhoB hp b m K).map_one, (rhoB hp b m K).map_mul, (rhoB hp b m K).map_mul,
      map_intCast (rhoB hp b m K), hrho_u2, hwz, hrho_u,
      show (1 : QRing p m K) = mkQ p m K 1 by simp, mkQ_intCast p m K (dInt b)]
    simp only [← map_pow, ← map_mul, ← map_add]
    rw [mkQ_eq_iff]
    set W0 := M0 + C 2 * w0
    set t1 := L * JTK K p m + M * (JTK K p m) ^ 2 + W0 * (JTK K p m) ^ 3
    have hLHS : t1 ^ 2 * (1 + C (dInt b : K) * (C (piA hp b H K z) + wz * (JTK K p m) ^ 2) * t1) -
        (2 + L * JTK K p m + M * (JTK K p m) ^ 2 + W0 * (JTK K p m) ^ 3) *
          (aX * (JTK K p m) ^ 2 + bX * (JTK K p m) ^ 3) =
        (JTK K p m) ^ 4 * (
          (M ^ 2 + 2 * L * W0 + (2 * M * W0 + W0 ^ 2 * JTK K p m) * JTK K p m) +
          C (dInt b : K) * C (piA hp b H K z) * (
            3 * L ^ 2 * M +
            (3 * L * M ^ 2 + 3 * L ^ 2 * W0) * JTK K p m +
            (M ^ 3 + 6 * L * M * W0) * (JTK K p m) ^ 2 +
            (3 * M ^ 2 * W0 + 3 * L * W0 ^ 2) * (JTK K p m) ^ 3 +
            (3 * M * W0 ^ 2) * (JTK K p m) ^ 4 +
            W0 ^ 3 * (JTK K p m) ^ 5) +
          C (dInt b : K) * wz * (L + M * JTK K p m + W0 * (JTK K p m) ^ 2) ^ 3 * JTK K p m -
          (L * bX + M * aX + (M * bX + W0 * aX) * JTK K p m + W0 * bX * (JTK K p m) ^ 2)) := by
      dsimp [t1, aX, bX]
      have h2inv : (2 : K[X]) * C (2 : K)⁻¹ = 1 := by
        rw [← map_ofNat (C : K →+* K[X]) 2, ← C_mul]; norm_num
      have hCd : C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) =
          C (2 : K)⁻¹ * C (dInt b : K) * C (piA hp b H K z) - C (2 : K)⁻¹ * C (2 : K)⁻¹ := by
        rw [← C_mul, ← C_mul, ← C_mul, ← C_sub]
        congr 1; ring
      rw [hCd]
      linear_combination (L ^ 2 * (JTK K p m) ^ 2 +
        (C (dInt b : K) * C (piA hp b H K z) * L ^ 3 - C (2 : K)⁻¹ * L ^ 3) * (JTK K p m) ^ 3) * (-h2inv)
    exact ⟨_, hLHS⟩
  exact ⟨M, hMc0, hMd, haXd, hbXd, hY0, hXeq⟩

lemma resultant_zero_of_common_root {K : Type} [Field K] {f g : K[X]} {u : K}
    (hf : f ≠ 0) (hrf : eval u f = 0) (hrg : eval u g = 0) :
    f.resultant g = 0 := by
  rw [Polynomial.resultant_eq_zero_iff]
  refine ⟨Or.inl hf, ?_⟩
  intro hcop
  obtain ⟨a, b, hab⟩ := hcop
  have h1 := congrArg (eval u) hab
  simp [hrf, hrg] at h1

lemma fwd_unit_mod_d_BSub {K : Type} [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) (b m : ℕ) (n : Fin (m + 1) → ℤ) :
    (dInt b : BSub p b m K) ∣ uBOfExp hp b m K n - 5 := by
  have hgd : (dInt b : BSub p b m K) ∣
      (⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m), aeval_int_mem_BSub _⟩ : BSub p b m K) - 5 := by
    have hd : 1 ≤ degD p m := degD_pos hp m
    have hZ : gZ p b m - 5 = C (dInt b) * (C ((dInt b) ^ (degD p m - 1)) * X ^ (degD p m)) := by
      unfold gZ TZ
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      have hdd : dInt b * (dInt b) ^ (degD p m - 1) = (dInt b) ^ (degD p m) := by
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      rw [hdd]; ring
    refine ⟨⟨Polynomial.aeval (RatFunc.X : RatFunc K) (C ((dInt b) ^ (degD p m - 1)) * X ^ (degD p m)),
      aeval_int_mem_BSub _⟩, Subtype.ext ?_⟩
    change Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m) - 5 =
      (dInt b : RatFunc K) * Polynomial.aeval (RatFunc.X : RatFunc K) _
    have h1 := congrArg (Polynomial.aeval (RatFunc.X : RatFunc K)) hZ
    simpa [map_sub, map_mul, map_ofNat] using h1
  have hfd : ∀ i : Fin (m + 1),
      (dInt b : BSub p b m K) ∣
        (⟨Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i), aeval_int_mem_BSub _⟩ : BSub p b m K) - 1 := by
    intro i
    have hTZ : C (dInt b) ∣ TZ b := ⟨X, rfl⟩
    have hs : C (dInt b) ∣ (TZ b) ^ (sExp i.val) := dvd_pow hTZ (sExp_pos i.val).ne'
    have hi1 : C (dInt b) ∣ (TZ b) ^ (fShift p m i) := dvd_pow hTZ (fShift_pos hp m i).ne'
    obtain ⟨q1, hq1⟩ := hs
    obtain ⟨q2, hq2⟩ := hi1
    have hZ : fZ p b m i - 1 = C (dInt b) * (2 * q1 * JZ p b m + 2 * (JZ p b m) ^ 4 * q2) := by
      unfold fZ; rw [hq1, hq2]; ring
    refine ⟨⟨Polynomial.aeval (RatFunc.X : RatFunc K) (2 * q1 * JZ p b m + 2 * (JZ p b m) ^ 4 * q2),
      aeval_int_mem_BSub _⟩, Subtype.ext ?_⟩
    change Polynomial.aeval (RatFunc.X : RatFunc K) (fZ p b m i) - 1 =
      (dInt b : RatFunc K) * Polynomial.aeval (RatFunc.X : RatFunc K) _
    have h1 := congrArg (Polynomial.aeval (RatFunc.X : RatFunc K)) hZ
    simpa [map_sub, map_mul, map_one] using h1
  have hunit_zpow : ∀ (x : (BSub p b m K)ˣ) (t : ℤ),
      (dInt b : BSub p b m K) ∣ (x : BSub p b m K) - 1 →
      (dInt b : BSub p b m K) ∣ ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K) - 1 := by
    intro x t hx
    have hinv : (dInt b : BSub p b m K) ∣ ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) - 1 := by
      obtain ⟨w, hw⟩ := hx
      refine ⟨-((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) * w, ?_⟩
      have h1 : ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) * ((x : BSub p b m K) - 1) =
          1 - ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) := by
        rw [mul_sub, mul_one, Units.inv_mul]
      linear_combination h1 - ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) * hw
    induction t with
    | zero => simp
    | succ d ih =>
      rw [zpow_add_one, Units.val_mul]
      have h1 : ((x ^ (d : ℤ) : (BSub p b m K)ˣ) : BSub p b m K) * (x : BSub p b m K) - 1 =
          (((x ^ (d : ℤ) : (BSub p b m K)ˣ) : BSub p b m K) - 1) * (x : BSub p b m K) +
            ((x : BSub p b m K) - 1) := by ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hx
    | pred d ih =>
      rw [zpow_sub_one, Units.val_mul]
      have h1 : ((x ^ (-(d : ℤ)) : (BSub p b m K)ˣ) : BSub p b m K) *
            ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) - 1 =
          (((x ^ (-(d : ℤ)) : (BSub p b m K)ˣ) : BSub p b m K) - 1) *
            ((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) +
            (((x⁻¹ : (BSub p b m K)ˣ) : BSub p b m K) - 1) := by ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hinv
  have hprod_d : (dInt b : BSub p b m K) ∣
      (∏ i : Fin (m + 1), (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) - 1 := by
    have haux : ∀ S : Finset (Fin (m + 1)),
        (dInt b : BSub p b m K) ∣
          (∏ i ∈ S, (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) - 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_d : (dInt b : BSub p b m K) ∣
            (((BSub_fZ_isUnit hp b m K a).unit ^ (n a) : (BSub p b m K)ˣ) : BSub p b m K) - 1 :=
          hunit_zpow _ _ (by rw [(BSub_fZ_isUnit hp b m K a).unit_spec]; exact hfd a)
        have h1 : (((BSub_fZ_isUnit hp b m K a).unit ^ (n a) : (BSub p b m K)ˣ) : BSub p b m K) *
            (∏ i ∈ s, (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) - 1 =
            ((((BSub_fZ_isUnit hp b m K a).unit ^ (n a) : (BSub p b m K)ˣ) : BSub p b m K) - 1) *
              (∏ i ∈ s, (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) +
            ((∏ i ∈ s, (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) - 1) := by ring
        rw [h1]
        exact dvd_add (dvd_mul_of_dvd_left ha_d _) ih
    exact haux Finset.univ
  have hfinal : uBOfExp hp b m K n - 5 =
      (⟨Polynomial.aeval (RatFunc.X : RatFunc K) (gZ p b m), aeval_int_mem_BSub _⟩ - 5) *
        (∏ i : Fin (m + 1), (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) +
      5 * ((∏ i : Fin (m + 1), (((BSub_fZ_isUnit hp b m K i).unit ^ (n i) : (BSub p b m K)ˣ) : BSub p b m K)) - 1) := by
    dsimp [uBOfExp]; ring
  rw [hfinal]
  exact dvd_add (dvd_mul_of_dvd_left hgd _) (dvd_mul_of_dvd_right hprod_d _)

lemma BSub_sol_from_uB {K : Type} [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) {b m : ℕ} {a c : ℤ}
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (zB : BSub p b m K) (n : Fin (m + 1) → ℤ) :
    let uB := uBOfExp hp b m K n
    ∃ xB yB : BSub p b m K,
      ((uB - 2) ^ 4 = ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) * uB) ∧
      ((uB - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * zB * (uB - 2)) =
        ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) * uB) ∧
      solPred b a c zB.val xB.val yB.val := by
  intro uB
  obtain ⟨uInv, huInv⟩ := (uBOfExp_isUnit hp b m K n).exists_right_inv
  have hu5 : (dInt b : BSub p b m K) ∣ uB - 5 := fwd_unit_mod_d_BSub hp b m n
  let XB : BSub p b m K := (uB - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * zB * (uB - 2)) * uInv
  let YB : BSub p b m K := (uB - 2) ^ 4 * uInv
  have hXB_eq : XB * uB = (uB - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * zB * (uB - 2)) := by
    dsimp [XB]; rw [mul_assoc, mul_comm uInv uB, huInv, mul_one]
  have hYB_eq : YB * uB = (uB - 2) ^ 4 := by
    dsimp [YB]; rw [mul_assoc, mul_comm uInv uB, huInv, mul_one]
  have hXd : (dInt b : BSub p b m K) ∣ XB - (a : BSub p b m K) := by
    obtain ⟨w, hw⟩ := hu5
    obtain ⟨ka, hka⟩ := had
    have hka' : (5 : BSub p b m K) * (a : BSub p b m K) - 9 = (dInt b : BSub p b m K) * (ka : BSub p b m K) := by
      exact_mod_cast hka
    have hu5_eq : uB = 5 + (dInt b : BSub p b m K) * w := by linear_combination hw
    have hdvd_mul : (dInt b : BSub p b m K) ∣ (XB - (a : BSub p b m K)) * uB := by
      rw [sub_mul, hXB_eq, hu5_eq]
      refine ⟨(3 + (dInt b : BSub p b m K) * w) ^ 2 * zB * (3 + (dInt b : BSub p b m K) * w) +
          (dInt b : BSub p b m K) * w ^ 2 + 6 * w - (a : BSub p b m K) * w - (ka : BSub p b m K), ?_⟩
      linear_combination -hka'
    obtain ⟨q, hq⟩ := hdvd_mul
    refine ⟨q * uInv, ?_⟩
    calc XB - (a : BSub p b m K) = ((XB - (a : BSub p b m K)) * uB) * uInv := by rw [mul_assoc, huInv, mul_one]
      _ = (dInt b : BSub p b m K) * (q * uInv) := by rw [hq]; ring
  have hYd : (dInt b : BSub p b m K) ∣ YB - (c : BSub p b m K) := by
    obtain ⟨w, hw⟩ := hu5
    obtain ⟨kc, hkc⟩ := hcd
    have hkc' : (5 : BSub p b m K) * (c : BSub p b m K) - 81 = (dInt b : BSub p b m K) * (kc : BSub p b m K) := by
      exact_mod_cast hkc
    have hu5_eq : uB = 5 + (dInt b : BSub p b m K) * w := by linear_combination hw
    have hdvd_mul : (dInt b : BSub p b m K) ∣ (YB - (c : BSub p b m K)) * uB := by
      rw [sub_mul, hYB_eq, hu5_eq]
      refine ⟨108 * w + 54 * (dInt b : BSub p b m K) * w ^ 2 +
          12 * (dInt b : BSub p b m K) ^ 2 * w ^ 3 + (dInt b : BSub p b m K) ^ 3 * w ^ 4 -
          (c : BSub p b m K) * w - (kc : BSub p b m K), ?_⟩
      linear_combination -hkc'
    obtain ⟨q, hq⟩ := hdvd_mul
    refine ⟨q * uInv, ?_⟩
    calc YB - (c : BSub p b m K) = ((YB - (c : BSub p b m K)) * uB) * uInv := by rw [mul_assoc, huInv, mul_one]
      _ = (dInt b : BSub p b m K) * (q * uInv) := by rw [hq]; ring
  obtain ⟨xB, hxB⟩ := hXd
  obtain ⟨yB, hyB⟩ := hYd
  have hX_def : XB = (a : BSub p b m K) + (dInt b : BSub p b m K) * xB := by linear_combination hxB
  have hY_def : YB = (c : BSub p b m K) + (dInt b : BSub p b m K) * yB := by linear_combination hyB
  refine ⟨xB, yB, by rw [← hY_def, hYB_eq], by rw [← hX_def, hXB_eq], ?_⟩
  apply resultant_zero_of_common_root (u := uB.val)
  · have hm : ((Polynomial.X - 2 : Polynomial (RatFunc K)) ^ 4 -
        Polynomial.C ((c : RatFunc K) + (dInt b : RatFunc K) * yB.val) * Polynomial.X).Monic := by
      apply Monic.sub_of_left
      · simpa only [map_ofNat] using (monic_X_sub_C (2 : RatFunc K)).pow 4
      · apply degree_lt_degree
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_C, natDegree_X, natDegree_pow]
        have deg : (Polynomial.X - 2 : Polynomial (RatFunc K)).natDegree = 1 := by
          simpa only [map_ofNat] using (natDegree_X_sub_C (2 : RatFunc K))
        rw [deg]; decide
    exact hm.ne_zero
  · have h1 : (uB.val - 2) ^ 4 = ((c : RatFunc K) + (dInt b : RatFunc K) * yB.val) * uB.val := by
      have h := congrArg (BSub p b m K).val (hY_def ▸ hYB_eq)
      simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_intCast] at h
      exact h.symm
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul, eval_C]
    exact sub_eq_zero.mpr h1
  · have h1 : (uB.val - 2) ^ 2 * (1 + (dInt b : RatFunc K) * zB.val * (uB.val - 2)) =
        ((a : RatFunc K) + (dInt b : RatFunc K) * xB.val) * uB.val := by
      have h := congrArg (BSub p b m K).val (hX_def ▸ hXB_eq)
      simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_intCast] at h
      exact h.symm
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_one, eval_X, eval_ofNat, eval_C]
    exact sub_eq_zero.mpr h1

lemma sol_in_BSub {K : Type} [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) {b m : ℕ} {a c : ℤ}
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81) (e : ℤ) :
    ∃ x ∈ BSub p b m K, ∃ y ∈ BSub p b m K, solPred b a c (e : RatFunc K) x y := by
  obtain ⟨xB, yB, _, _, hsol⟩ := BSub_sol_from_uB hp had hcd (e : BSub p b m K) (fun _ => 0)
  have he : ((e : BSub p b m K) : RatFunc K) = (e : RatFunc K) := map_intCast (BSub p b m K).val e
  rw [he] at hsol
  exact ⟨xB.val, xB.property, yB.val, yB.property, hsol⟩

lemma resultant_BSub_eq_zero {p b m : ℕ} {a c : ℤ} {K : Type} [Field K]
    (zB xB yB : BSub p b m K) (hsol : solPred b a c zB.val xB.val yB.val) :
    ((Polynomial.X - 2) ^ 4 -
        Polynomial.C ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) * Polynomial.X).resultant
      ((Polynomial.X - 2) ^ 2 *
        (1 + Polynomial.C ((dInt b : BSub p b m K) * zB) * (Polynomial.X - 2)) -
        Polynomial.C ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) * Polynomial.X) = 0 := by
  let j : BSub p b m K →+* RatFunc K := (BSub p b m K).val
  have hj : Function.Injective j := Subtype.val_injective
  apply hj
  rw [map_zero]
  set fB : (BSub p b m K)[X] :=
    (Polynomial.X - 2) ^ 4 - Polynomial.C ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) * Polynomial.X
  set gB : (BSub p b m K)[X] :=
    (Polynomial.X - 2) ^ 2 * (1 + Polynomial.C ((dInt b : BSub p b m K) * zB) * (Polynomial.X - 2)) -
      Polynomial.C ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) * Polynomial.X
  have hfmap : fB.map j =
      (Polynomial.X - 2) ^ 4 - Polynomial.C ((c : RatFunc K) + (dInt b : RatFunc K) * yB.val) * Polynomial.X := by
    dsimp [fB]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat]
    rw [j.map_add, j.map_mul, map_intCast j, map_intCast j]
    rfl
  have hgmap : gB.map j =
      (Polynomial.X - 2) ^ 2 * (1 + Polynomial.C ((dInt b : RatFunc K) * zB.val) * (Polynomial.X - 2)) -
        Polynomial.C ((a : RatFunc K) + (dInt b : RatFunc K) * xB.val) * Polynomial.X := by
    dsimp [gB]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_C]
    rw [j.map_add, j.map_mul, j.map_mul, map_intCast j, map_intCast j]
    rfl
  have hrm := Polynomial.resultant_map_map fB gB fB.natDegree gB.natDegree j
  have hdf : (fB.map j).natDegree = fB.natDegree := Polynomial.natDegree_map_eq_of_injective hj fB
  have hdg : (gB.map j).natDegree = gB.natDegree := Polynomial.natDegree_map_eq_of_injective hj gB
  rw [← hrm, ← hdf, ← hdg, hfmap, hgmap]
  exact hsol

lemma quartic_extract_uB {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K)
    {b : ℕ} (hb : 0 < b) {a c : ℤ}
    (ha0 : 0 ≤ a) (hal : a < dInt b) (hc0 : 0 ≤ c) (hcl : c < dInt b)
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (z : ASub hp b H K)
    {x y : RatFunc K} (hxA : x ∈ ASub hp b H K) (hyA : y ∈ ASub hp b H K)
    (hsol : solPred b a c z.val x y) :
    ∃ n : Fin (m + 1) → ℤ,
      (uBOfExp hp b m K n - 2) ^ 4 =
        ((c : BSub p b m K) + (dInt b : BSub p b m K) * ⟨y, ASub_le_BSub hp b H K hyA⟩) *
          uBOfExp hp b m K n ∧
      (uBOfExp hp b m K n - 2) ^ 2 *
          (1 + (dInt b : BSub p b m K) * ⟨z.val, ASub_le_BSub hp b H K z.property⟩ *
            (uBOfExp hp b m K n - 2)) =
        ((a : BSub p b m K) + (dInt b : BSub p b m K) * ⟨x, ASub_le_BSub hp b H K hxA⟩) *
          uBOfExp hp b m K n := by
  let xB : BSub p b m K := ⟨x, ASub_le_BSub hp b H K hxA⟩
  let yB : BSub p b m K := ⟨y, ASub_le_BSub hp b H K hyA⟩
  let zB : BSub p b m K := ⟨z.val, ASub_le_BSub hp b H K z.property⟩
  have _ : IsIntegrallyClosed (BSub p b m K) := BSub_isIntegrallyClosed hp b m K
  have hresB := resultant_BSub_eq_zero zB xB yB hsol
  obtain ⟨u, ⟨hfu, hgu, hu16, hu5⟩, _⟩ :=
    Conjectures.CenterManuscripts.QuarticParameterPrimePowers b hb a c ha0 hal hc0 hcl had hcd
      (BSub p b m K) (BSub_not_isUnit_73 hp b m K) zB xB yB hresB
  have hfeq : (u - 2) ^ 4 = ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) * u := by
    have h := hfu
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hgeq : (u - 2) ^ 2 * (1 + (dInt b : BSub p b m K) * zB * (u - 2)) =
      ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) * u := by
    have h := hgu
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_one, eval_X, eval_ofNat, eval_C] at h
    exact sub_eq_zero.mp h
  obtain ⟨CK, k, n, hCdvd, hu_eq⟩ := factor_unit_BSub hp hnd b m u hu16
  have hmod_d := eval_zero_mod_d hp b m u hu5 CK k n hu_eq
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, zpow_zero, Units.val_one, mul_one, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmod_d
    exact OK_no_dvd16_mod_five hb hcase hCdvd hmod_d
  obtain ⟨ug, hug⟩ := BSub_gZ_isUnit hp b m K
  choose uf huf using BSub_fZ_isUnit hp b m K
  let CB : BSub p b m K := ⟨ιOK K (C CK), ιOK_mem_BSub _⟩
  have hCB_val : CB.val = algebraMap K (RatFunc K) (CK : K) := ιOK_C CK
  have huB : u = CB * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K) *
      ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K) := by
    apply Subtype.ext
    have hmap : (CB * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K) *
        ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K)).val =
        CB.val * ((ug ^ k : (BSub p b m K)ˣ) : BSub p b m K).val *
          ∏ i : Fin (m + 1), ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K).val := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
      congr 1
      exact map_prod (BSub p b m K).val
        (fun i : Fin (m + 1) => ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K)) Finset.univ
    rw [hmap, hCB_val, hu_eq]
    have hval_u : ∀ (x : (BSub p b m K)ˣ) (t : ℤ),
        ((x ^ t : (BSub p b m K)ˣ) : BSub p b m K).val = (x : BSub p b m K).val ^ t := by
      intro x t
      have hx0 : (x : BSub p b m K).val ≠ 0 := by
        intro h0
        have h1 := congrArg Subtype.val x.mul_inv
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      induction t with
      | zero => simp
      | succ d ih => rw [zpow_add_one, zpow_add_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
      | pred d ih =>
        rw [zpow_sub_one, zpow_sub_one₀ hx0, Units.val_mul, Subalgebra.coe_mul, ih]
        congr 1
        exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val x.mul_inv)
    rw [hval_u ug k, hug]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hval_u (uf i) (n i), huf i]
  set u0 : K := (CK : K) * (2 : K) ^ k
  set Lk : K[X] := C (k : K) + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
  have hrho_u_mod2 : ∃ wU : K[X], rhoB hp b m K u =
      mkQ p m K (C u0 + C (u0 / 2) * Lk * JTK K p m + wU * (JTK K p m) ^ 2) := by
    obtain ⟨wg, hwg⟩ := zpow_gTK_mod2 p m K k
    obtain ⟨Mf, wf, _, _, hpf⟩ := prod_fTK_mod3 p m K n
    have h1 := congrArg (rhoB hp b m K) huB
    rw [(rhoB hp b m K).map_mul, (rhoB hp b m K).map_mul, map_prod (rhoB hp b m K),
      rhoB_zpow_unit] at h1
    have hrho_CB : rhoB hp b m K CB = mkQ p m K (C (CK : K)) := by
      dsimp [CB]; rw [rhoB_ιOK]
      change mkQ p m K (scaleToT K b ((C CK).map (algebraMap (𝓞 K) K))) = _
      simp [scaleToT]
    have hug_eq : (ug.isUnit.map (rhoB hp b m K)).unit = (mkQ_gTK_isUnit p m K).unit := by
      apply Units.ext
      rw [(ug.isUnit.map (rhoB hp b m K)).unit_spec, hug, rhoB_aeval_int, scaleToT_gZ,
        (mkQ_gTK_isUnit p m K).unit_spec]
    have huf_eq : ∀ i : Fin (m + 1),
        rhoB hp b m K ((uf i ^ n i : (BSub p b m K)ˣ) : BSub p b m K) =
        (((mkQ_fTK_isUnit p m K i).unit ^ (n i) : (QRing p m K)ˣ) : QRing p m K) := by
      intro i
      rw [rhoB_zpow_unit]
      congr 2
      apply Units.ext
      rw [((uf i).isUnit.map (rhoB hp b m K)).unit_spec, huf i, rhoB_aeval_int, scaleToT_fZ,
        (mkQ_fTK_isUnit p m K i).unit_spec]
    simp_rw [huf_eq] at h1
    rw [hrho_CB, hug_eq, hwg, hpf, ← map_mul, ← map_mul] at h1
    set Af : K[X] := ∑ i : Fin (m + 1), C (2 * (n i : K)) * X ^ (sExp i.val)
    refine ⟨C u0 * (Mf + C ((k : K) / 2) * Af + wg +
      (wf + C ((k : K) / 2) * Mf + wg * Af) * JTK K p m +
      (C ((k : K) / 2) * wf + wg * Mf) * (JTK K p m) ^ 2 + wg * wf * (JTK K p m) ^ 3), ?_⟩
    rw [h1]
    congr 1
    have hLk : C (u0 / 2) * Lk = C u0 * (C ((k : K) / 2) + Af) := by
      dsimp [Lk, Af]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · rw [← C_mul, ← C_mul]; congr 1; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2; ring
    rw [hLk, show C u0 = C (CK : K) * C ((2 : K) ^ k) by dsimp [u0]; rw [map_mul]]
    ring
  obtain ⟨wU, hU2⟩ := hrho_u_mod2
  have hY_cusp : ∃ (gammaY : K) (wY : K[X]),
      rhoB hp b m K ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) =
        mkQ p m K (C gammaY + wY * (JTK K p m) ^ 2) := by
    obtain ⟨⟨cy, hcy⟩, hy1, _, _⟩ := hyA.2
    obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective (rhoB hp b m K yB)
    have hp0 : jet0P p m K py = C cy := by rw [← hpy] at hcy; exact hcy
    have hp1 : jet1P p m K py = 0 := by rw [← hpy] at hy1; exact hy1
    refine ⟨(c : K) + (dInt b : K) * cy,
      C (dInt b : K) * (jet2P p m K py + jet3P p m K py * JTK K p m +
        jet4Q p m K py * (JTK K p m) ^ 2), ?_⟩
    rw [(rhoB hp b m K).map_add, map_intCast (rhoB hp b m K), (rhoB hp b m K).map_mul,
      map_intCast (rhoB hp b m K), ← hpy, mkQ_intCast p m K c, mkQ_intCast p m K (dInt b),
      ← map_mul, ← map_add]
    congr 1
    have hd := jet_decomp p m K py
    rw [hp0, hp1] at hd
    rw [C_add, C_mul]
    linear_combination C (dInt b : K) * hd
  obtain ⟨gammaY, wY, hY2⟩ := hY_cusp
  have hfeq_rho := congrArg (rhoB hp b m K) hfeq
  rw [map_pow (rhoB hp b m K), (rhoB hp b m K).map_sub, map_ofNat (rhoB hp b m K) 2,
    (rhoB hp b m K).map_mul, hU2, hY2, mkQ_ofNat p m K 2, ← map_sub, ← map_pow, ← map_mul] at hfeq_rho
  have hLk_deg : Lk.degree < (JTK K p m).degree := by
    rw [JTK_degree hp m]
    refine lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.mpr ?_)
    have h1 : Lk.natDegree ≤ 4 ^ m := by
      dsimp [Lk]
      refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (natDegree_sum_le _ _) (Finset.sup_le fun j _ =>
        le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; exact sExp_le_pow j))
    have h3 := three_mul_pow_lt_degD hp m
    omega
  have hLk_ne : Lk ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : K[X] => q.coeff 0) h0
    rw [coeff_zero] at hc
    dsimp [Lk] at hc
    rw [coeff_C_zero, sum_coeff_eq] at hc
    have hsum : (∑ i : Fin (m + 1), (C (4 * (n i : K)) * X ^ (sExp i.val)).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne h).elim), mul_zero]
    rw [hsum, add_zero] at hc
    exact hk_ne (Int.cast_eq_zero.mp hc)
  have hU2_pow4 : ∃ wL : K[X],
      (C u0 + C (u0 / 2) * Lk * JTK K p m + wU * (JTK K p m) ^ 2 - C 2) ^ 4 =
      C ((u0 - 2) ^ 4) + C (4 * (u0 - 2) ^ 3 * (u0 / 2)) * Lk * JTK K p m +
        wL * (JTK K p m) ^ 2 := by
    have hpoly_id : ∀ (A B W J : K[X]),
        ∃ wL : K[X], (A + B * J + W * J ^ 2) ^ 4 = A ^ 4 + 4 * A ^ 3 * B * J + wL * J ^ 2 := by
      intro A B W J
      refine ⟨6 * A ^ 2 * B ^ 2 + 4 * A ^ 3 * W +
          (4 * A * B ^ 3 + 12 * A ^ 2 * B * W) * J +
          (B ^ 4 + 12 * A * B ^ 2 * W + 6 * A ^ 2 * W ^ 2) * J ^ 2 +
          (4 * B ^ 3 * W + 12 * A * B * W ^ 2) * J ^ 3 +
          (6 * B ^ 2 * W ^ 2 + 4 * A * W ^ 3) * J ^ 4 +
          (4 * B * W ^ 3) * J ^ 5 + W ^ 4 * J ^ 6, by ring⟩
    obtain ⟨wL, hwL⟩ := hpoly_id (C (u0 - 2)) (C (u0 / 2) * Lk) wU (JTK K p m)
    refine ⟨wL, ?_⟩
    have heq : C u0 + C (u0 / 2) * Lk * JTK K p m + wU * (JTK K p m) ^ 2 - C 2 =
        C (u0 - 2) + C (u0 / 2) * Lk * JTK K p m + wU * (JTK K p m) ^ 2 := by
      rw [C_sub]; ring
    rw [heq, hwL]
    have h1 : (C (u0 - 2) : K[X]) ^ 4 = C ((u0 - 2) ^ 4) := C_pow.symm
    have h2 : (4 : K[X]) * C (u0 - 2) ^ 3 * (C (u0 / 2) * Lk) =
        C (4 * (u0 - 2) ^ 3 * (u0 / 2)) * Lk := by
      rw [← C_pow, ← map_ofNat (C : K →+* K[X]) 4, ← mul_assoc, ← C_mul, ← C_mul]
    rw [h1, h2]
  have hYR_mul : ∃ wR : K[X],
      (C gammaY + wY * (JTK K p m) ^ 2) *
        (C u0 + C (u0 / 2) * Lk * JTK K p m + wU * (JTK K p m) ^ 2) =
      C (gammaY * u0) + C (gammaY * (u0 / 2)) * Lk * JTK K p m + wR * (JTK K p m) ^ 2 := by
    refine ⟨C gammaY * wU + wY * C u0 + wY * C (u0 / 2) * Lk * JTK K p m +
        wY * wU * (JTK K p m) ^ 2, ?_⟩
    simp only [map_mul]; ring
  obtain ⟨wL, hwL⟩ := hU2_pow4
  obtain ⟨wR, hwR⟩ := hYR_mul
  rw [hwL, hwR, mkQ_eq_iff] at hfeq_rho
  have hdiv_J2 : (JTK K p m) ^ 2 ∣
      C ((u0 - 2) ^ 4 - gammaY * u0) +
        C (4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2)) * Lk * JTK K p m := by
    obtain ⟨t, ht⟩ := hfeq_rho
    refine ⟨wR - wL + t * (JTK K p m) ^ 2, ?_⟩
    rw [C_sub, C_sub]
    linear_combination ht
  have hdiv_J1 : JTK K p m ∣ C ((u0 - 2) ^ 4 - gammaY * u0) := by
    have h1 : JTK K p m ∣ (JTK K p m) ^ 2 := ⟨JTK K p m, sq _⟩
    have h2 := h1.trans hdiv_J2
    have h3 : JTK K p m ∣ C (4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2)) * Lk * JTK K p m :=
      dvd_mul_left _ _
    exact (dvd_add_left h3).mp h2
  have hgam_eq : (u0 - 2) ^ 4 = gammaY * u0 := by
    have h0 : C ((u0 - 2) ^ 4 - gammaY * u0) = 0 := by
      have hd : (C ((u0 - 2) ^ 4 - gammaY * u0)).degree < (JTK K p m).degree := by
        rw [JTK_degree hp m]; exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (degD_pos hp m))
      have hmod := (modByMonic_eq_zero_iff_dvd (JTK_monic hp m)).mpr hdiv_J1
      rwa [(modByMonic_eq_self_iff (JTK_monic hp m)).mpr hd] at hmod
    exact sub_eq_zero.mp (C_eq_zero.mp h0)
  rw [hgam_eq, sub_self, map_zero, zero_add] at hdiv_J2
  have hdiv_L : JTK K p m ∣ C (4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2)) * Lk := by
    obtain ⟨t, ht⟩ := hdiv_J2
    refine ⟨t, mul_right_cancel₀ (JTK_monic hp m).ne_zero ?_⟩
    rw [ht]; ring
  have hcoeff1 : 4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2) = 0 := by
    have h0 : C (4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2)) * Lk = 0 := by
      have hd : (C (4 * (u0 - 2) ^ 3 * (u0 / 2) - gammaY * (u0 / 2)) * Lk).degree <
          (JTK K p m).degree := lt_of_le_of_lt (deg_C_mul_le _ _) hLk_deg
      have hmod := (modByMonic_eq_zero_iff_dvd (JTK_monic hp m)).mpr hdiv_L
      rwa [(modByMonic_eq_self_iff (JTK_monic hp m)).mpr hd] at hmod
    exact C_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hLk_ne)
  have hpoly_u0 : (u0 - 2) ^ 3 * (3 * u0 + 2) = 0 := by
    linear_combination 2 * hcoeff1 - hgam_eq
  have hu0_eq2 : u0 = 2 := by
    rcases mul_eq_zero.mp hpoly_u0 with h1 | h2
    · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
    · exfalso
      have h3 : (3 : K) * ((CK : K) * (2 : K) ^ k) = -2 := by
        have : (3 : K) * u0 = -2 := by linear_combination h2
        exact this
      rcases le_total 0 k with hk0 | hk0
      · lift k to ℕ using hk0
        have h3OK : (3 : 𝓞 K) * (CK * 2 ^ k) = -2 := by
          have hinj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
          apply hinj
          rw [map_mul, map_mul, map_pow, map_neg, map_ofNat, map_ofNat]
          rw [zpow_natCast] at h3
          exact h3
        have hd3 : (3 : ℤ) ∣ -2 := int_dvd_of_OK_dvd (K := K) ⟨CK * 2 ^ k, by simpa using h3OK.symm⟩
        omega
      · have hkneg : 0 ≤ -k := by omega
        lift -k to ℕ using hkneg with j hj
        have hk_eq : k = -(j : ℤ) := by omega
        rw [hk_eq, zpow_neg, zpow_natCast] at h3
        have h2j : (2 : K) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        have h3K : (3 : K) * (CK : K) = -(2 : K) ^ (j + 1) := by
          have := congrArg (fun t : K => t * (2 : K) ^ j) h3
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ h2j, mul_one] at this
          rw [pow_succ']
          linear_combination this
        have h3OK : (3 : 𝓞 K) * CK = -(2 : 𝓞 K) ^ (j + 1) := by
          have hinj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
          apply hinj
          rw [map_mul, map_neg, map_pow, map_ofNat, map_ofNat]
          exact h3K
        have hd3 : (3 : ℤ) ∣ -(2 : ℤ) ^ (j + 1) :=
          int_dvd_of_OK_dvd (K := K) ⟨CK, by simpa using h3OK.symm⟩
        have h3d' : 3 ∣ 2 ^ (j + 1) := by
          have hpos : (3 : ℤ) ∣ (2 : ℤ) ^ (j + 1) := dvd_neg.mp hd3
          exact Int.ofNat_dvd.mp (by push_cast; exact hpos)
        have hcop : Nat.Coprime 3 (2 ^ (j + 1)) := (by decide : Nat.Coprime 3 2).pow_right _
        have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl h3d'
        omega
  have hCK_rat : (CK : K) = algebraMap ℚ K ((2 : ℚ) ^ (1 - k)) := by
    have h2k : (2 : K) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    have h1 : (CK : K) = (2 : K) ^ (1 - k) := by
      apply mul_right_cancel₀ h2k
      rw [← zpow_add₀ (by norm_num : (2 : K) ≠ 0), sub_add_cancel, zpow_one]
      exact hu0_eq2
    rw [h1, map_zpow₀]; simp
  have hkle1 : k ≤ 1 := by
    by_contra hgt
    have hpos : 0 < k - 1 := by omega
    lift k - 1 to ℕ using hpos.le with j hj
    have hj_pos : 0 < j := by omega
    have hq_int : IsIntegral ℤ ((2 : ℚ) ^ (-(j : ℤ))) := by
      have heq : (1 - k : ℤ) = -(j : ℤ) := by omega
      have hintCK : IsIntegral ℤ (CK : K) := RingOfIntegers.isIntegral_coe CK
      rw [hCK_rat, heq] at hintCK
      exact isIntegral_algebraMap_iff.mp hintCK
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have h1 : (2 : ℚ) ^ j * (q : ℚ) = 1 := by
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hq' : (q : ℚ) = ((2 : ℚ) ^ j)⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg]; exact hq
      rw [hq', mul_inv_cancel₀ h2j]
    have h1z : (2 : ℤ) ^ j * q = 1 := by exact_mod_cast h1
    have h2d : (2 : ℤ) ∣ 1 := (dvd_pow_self (2 : ℤ) hj_pos.ne').trans ⟨q, h1z.symm⟩
    omega
  have hkge3 : -3 ≤ k := by
    by_contra hlt
    have hpos : 0 < -(k + 3) := by omega
    lift -(k + 3) to ℕ using hpos.le with j hj
    have hj_pos : 0 < j := by omega
    obtain ⟨v16, hv16⟩ := hCdvd
    have hv_rat : (v16 : K) = algebraMap ℚ K ((2 : ℚ) ^ (-(j : ℤ))) := by
      have hCK0 : (CK : K) ≠ 0 := by
        rw [hCK_rat]; intro h0
        have := (algebraMap ℚ K).injective (h0.trans (map_zero _).symm)
        exact zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0) this
      apply mul_left_cancel₀ hCK0
      have hvK : (CK : K) * (v16 : K) = 16 := by
        have := congrArg (algebraMap (𝓞 K) K) hv16
        rw [map_mul, map_ofNat] at this
        exact this.symm
      rw [hvK, hCK_rat, ← map_mul, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : 1 - k + -(j : ℤ) = (4 : ℤ) := by omega
      rw [hexp]; norm_num
    have hq_int : IsIntegral ℤ ((2 : ℚ) ^ (-(j : ℤ))) := by
      have hintv : IsIntegral ℤ (v16 : K) := RingOfIntegers.isIntegral_coe v16
      rw [hv_rat] at hintv
      exact isIntegral_algebraMap_iff.mp hintv
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have h1 : (2 : ℚ) ^ j * (q : ℚ) = 1 := by
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      have hq' : (q : ℚ) = ((2 : ℚ) ^ j)⁻¹ := by rw [← zpow_natCast, ← zpow_neg]; exact hq
      rw [hq', mul_inv_cancel₀ h2j]
    have h1z : (2 : ℤ) ^ j * q = 1 := by exact_mod_cast h1
    have h2d : (2 : ℤ) ∣ 1 := (dvd_pow_self (2 : ℤ) hj_pos.ne').trans ⟨q, h1z.symm⟩
    omega
  have hk_eq1 : k = 1 := by
    have hcontra : ∀ (t : ℕ), k = 1 - (t : ℤ) → t ∈ ({2, 3, 4} : Finset ℕ) → False := by
      intro t hkt ht
      have hCK_val : CK = ((2 : ℤ) ^ t : 𝓞 K) := by
        have hinj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
        apply hinj
        change (CK : K) = algebraMap (𝓞 K) K ((2 : ℤ) ^ t : 𝓞 K)
        rw [hCK_rat, hkt, sub_sub_cancel, zpow_natCast]
        simp [map_ofNat]
      have hu5_pow : (((mkOK_five_isUnit b K).unit ^ (t : ℤ) : (QOK b K)ˣ) : QOK b K) =
          mkOK b K ((5 : ℤ) ^ t : 𝓞 K) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, (mkOK_five_isUnit b K).unit_spec, ← map_pow]
        simp
      have hmul5 := congrArg (fun x : QOK b K => x * mkOK b K ((5 : ℤ) ^ (t - 1) : 𝓞 K)) hmod_d
      have ht1 : 1 ≤ t := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega
      have hpow_comb : (((mkOK_five_isUnit b K).unit ^ k : (QOK b K)ˣ) : QOK b K) *
          mkOK b K ((5 : ℤ) ^ (t - 1) : 𝓞 K) = 1 := by
        have h1 : mkOK b K ((5 : ℤ) ^ (t - 1) : 𝓞 K) =
            (((mkOK_five_isUnit b K).unit ^ ((t - 1 : ℕ) : ℤ) : (QOK b K)ˣ) : QOK b K) := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, (mkOK_five_isUnit b K).unit_spec, ← map_pow]
          simp
        rw [h1, ← Units.val_mul, ← zpow_add, show k + ((t - 1 : ℕ) : ℤ) = 0 by omega,
          zpow_zero, Units.val_one]
      rw [mul_assoc, hpow_comb, mul_one, hCK_val, ← map_mul] at hmul5
      have h5t : (5 : 𝓞 K) * ((5 : ℤ) ^ (t - 1) : 𝓞 K) = ((5 : ℤ) ^ t : 𝓞 K) := by
        push_cast
        rw [← pow_succ', Nat.sub_add_cancel ht1]
      rw [h5t, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hmul5
      have hd73 : (73 : ℤ) ∣ dInt b := dvd_pow_self 73 hb.ne'
      have hdZ : dInt b ∣ (2 : ℤ) ^ t - (5 : ℤ) ^ t := by
        apply int_dvd_of_OK_dvd (K := K)
        simpa [Int.cast_sub, Int.cast_pow] using hmul5
      have h73_dvd : (73 : ℤ) ∣ (2 : ℤ) ^ t - (5 : ℤ) ^ t := hd73.trans hdZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> omega
    have hcases : k = 1 ∨ k = 0 ∨ k = -1 ∨ k = -2 ∨ k = -3 := by omega
    rcases hcases with rfl | h0 | hm1 | hm2 | hm3
    · rfl
    · exact (hk_ne h0).elim
    · exact (hcontra 2 (by omega) (by decide)).elim
    · exact (hcontra 3 (by omega) (by decide)).elim
    · exact (hcontra 4 (by omega) (by decide)).elim
  subst hk_eq1
  have hCK_eq1 : CK = 1 := by
    have hinj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
    apply hinj
    change (CK : K) = algebraMap (𝓞 K) K 1
    rw [hCK_rat]
    simp
  subst hCK_eq1
  have hu_eq_uB : u = uBOfExp hp b m K n := by
    rw [huB]
    have hCB1 : CB = 1 := Subtype.ext (by
      rw [hCB_val]
      change algebraMap K (RatFunc K) (algebraMap (𝓞 K) K 1) = 1
      rw [map_one, map_one])
    rw [hCB1, one_mul, zpow_one, hug]
    dsimp [uBOfExp]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    exact Units.ext (by rw [huf i, (BSub_fZ_isUnit hp b m K i).unit_spec])
  rw [hu_eq_uB] at hfeq hgeq
  exact ⟨n, hfeq, hgeq⟩

lemma quartic_forward_extract {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K)
    {b : ℕ} (hb : 0 < b) {a c : ℤ}
    (ha0 : 0 ≤ a) (hal : a < dInt b) (hc0 : 0 ≤ c) (hcl : c < dInt b)
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (hH : ∀ g ∈ H, g.totalDegree ≤ 2) (z : ASub hp b H K)
    {x y : RatFunc K} (hxA : x ∈ ASub hp b H K) (hyA : y ∈ ASub hp b H K)
    (hsol : solPred b a c z.val x y) :
    ∃ n : Fin (m + 1) → ℤ,
      (n 0 : K) = piA hp b H K z ∧
      (∀ g ∈ H, MvPolynomial.eval n g = 0) ∧
      ((uBOfExp hp b m K n).val - 2) ^ 4 =
        ((c : RatFunc K) + (dInt b : RatFunc K) * y) * (uBOfExp hp b m K n).val ∧
      ((uBOfExp hp b m K n).val - 2) ^ 2 *
          (1 + (dInt b : RatFunc K) * z.val * ((uBOfExp hp b m K n).val - 2)) =
        ((a : RatFunc K) + (dInt b : RatFunc K) * x) * (uBOfExp hp b m K n).val := by
  let xB : BSub p b m K := ⟨x, ASub_le_BSub hp b H K hxA⟩
  let yB : BSub p b m K := ⟨y, ASub_le_BSub hp b H K hyA⟩
  let zB : BSub p b m K := ⟨z.val, ASub_le_BSub hp b H K z.property⟩
  obtain ⟨n, hfeq, hgeq⟩ := quartic_extract_uB hp hnd hb ha0 hal hc0 hcl had hcd hcase H z hxA hyA hsol
  obtain ⟨M, hMc0, hMd, haXd, hbXd, _, hXeq⟩ := cusp_expansion_from_exponents hp b H z n
  have hrho_u_unit : IsUnit (rhoB hp b m K (uBOfExp hp b m K n)) := (uBOfExp_isUnit hp b m K n).map _
  have hX_rho : rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) =
      mkQ p m K (C (2 : K)⁻¹ * (1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)) ^ 2 *
          (JTK K p m) ^ 2 +
        ((1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)) * M +
          C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) *
            (1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)) ^ 3) * (JTK K p m) ^ 3) := by
    apply hrho_u_unit.mul_right_cancel
    have h1 : rhoB hp b m K ((uBOfExp hp b m K n - 2) ^ 2 *
          (1 + (dInt b : BSub p b m K) * zB * (uBOfExp hp b m K n - 2))) =
        rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) *
          rhoB hp b m K (uBOfExp hp b m K n) := by
      rw [hgeq, (rhoB hp b m K).map_mul]
    rw [← h1, hXeq, mul_comm]
  have hX_cusp : CuspPred hp b H (rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB)) := by
    rw [(rhoB hp b m K).map_add, map_intCast (rhoB hp b m K), (rhoB hp b m K).map_mul,
      map_intCast (rhoB hp b m K), mkQ_intCast p m K a, mkQ_intCast p m K (dInt b)]
    exact CuspPred_add hp b H (CuspPred_C hp b H (a : K))
      (CuspPred_mul hp b H (CuspPred_C hp b H (dInt b : K)) hxA.2)
  set L : K[X] := 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
  set aX : K[X] := C (2 : K)⁻¹ * L ^ 2
  set bX : K[X] := L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3
  have d0 : (0 : K[X]).degree < (JTK K p m).degree := by
    rw [degree_zero, JTK_degree hp m]; exact WithBot.bot_lt_coe _
  have hjets := jet_mkQ_unique hp d0 d0 haXd hbXd (w := 0)
  simp only [zero_add, zero_mul, add_zero] at hjets
  rw [← hX_rho] at hjets
  obtain ⟨_, _, hX_lam, hX_lin⟩ := hX_cusp
  rw [hjets.2.2.1] at hX_lam
  rw [hjets.2.2.1, hjets.2.2.2] at hX_lin
  refine ⟨n, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hL2_0, hL2_s, _, _⟩ := L_sq_coeffs (K := K) n
    have haX0 : aX.coeff 0 = (2 : K)⁻¹ := by dsimp [aX]; rw [coeff_C_mul, hL2_0, mul_one]
    have haX1 : aX.coeff 1 = 4 * (n 0 : K) := by
      have hs0 : sExp (0 : Fin (m + 1)).val = 1 := by simp [sExp]
      have h1 := hL2_s 0; rw [hs0] at h1
      dsimp [aX]; rw [coeff_C_mul, h1]; ring
    have hL0 : L.coeff 0 = 1 := by
      rw [show L = 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val) from rfl,
        coeff_add, coeff_one, ite_eq_left_iff.mpr (fun h => (h rfl).elim), sum_coeff_eq]
      have h0 : (∑ i : Fin (m + 1), (C (4 * (n i : K)) * X ^ (sExp i.val)).coeff 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne h).elim), mul_zero]
      rw [h0, add_zero]
    have hbX0 : bX.coeff 0 = (dInt b : K) * piA hp b H K z / 2 - 1 / 4 := by
      rw [show bX = L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3 from rfl,
        coeff_add, coeff_mul_zero_eq, hMc0, mul_zero, zero_add, coeff_C_mul,
        show (L ^ 3).coeff 0 = (L.coeff 0) ^ 3 by simp [pow_succ], hL0, one_pow, mul_one]
    rw [haX0, haX1, hbX0] at hX_lin
    have h4d : 4 * (dInt b : K) ≠ 0 := mul_ne_zero (by norm_num) (dInt_cast_ne_zero b)
    apply mul_left_cancel₀ h4d
    linear_combination -hX_lin
  · intro P hP
    have hlam := hX_lam P hP
    dsimp [aX] at hlam
    rw [lamPoly_C_mul, lamPoly_L_sq P (hH P hP) n] at hlam
    have h2 : (2 : K)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlam).resolve_left h2)
  · have h := congrArg (BSub p b m K).val hfeq
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_intCast] at h
    exact h
  · have h := congrArg (BSub p b m K).val hgeq
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_intCast] at h
    exact h

lemma quartic_backward_build {K : Type} [Field K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) {b : ℕ} {a c : ℤ}
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (hH : ∀ g ∈ H, g.totalDegree ≤ 2) (z : ASub hp b H K)
    (n : Fin (m + 1) → ℤ) (hn0 : (n 0 : K) = piA hp b H K z)
    (hnH : ∀ g ∈ H, MvPolynomial.eval n g = 0) :
    ∃ x y : RatFunc K, x ∈ ASub hp b H K ∧ y ∈ ASub hp b H K ∧
      solPred b a c z.val x y ∧
      ((uBOfExp hp b m K n).val - 2) ^ 4 = ((c : RatFunc K) + (dInt b : RatFunc K) * y) * (uBOfExp hp b m K n).val ∧
      ((uBOfExp hp b m K n).val - 2) ^ 2 *
          (1 + (dInt b : RatFunc K) * z.val * ((uBOfExp hp b m K n).val - 2)) =
        ((a : RatFunc K) + (dInt b : RatFunc K) * x) * (uBOfExp hp b m K n).val := by
  let zB : BSub p b m K := ⟨z.val, ASub_le_BSub hp b H K z.property⟩
  obtain ⟨xB, yB, hfeq, hgeq, hsol⟩ := BSub_sol_from_uB hp had hcd zB n
  let uB := uBOfExp hp b m K n
  obtain ⟨M, hMc0, hMd, haXd, hbXd, hY0, hXeq⟩ := cusp_expansion_from_exponents hp b H z n
  have hrho_u_unit : IsUnit (rhoB hp b m K uB) := (uBOfExp_isUnit hp b m K n).map _
  have hrho_Y : rhoB hp b m K ((c : BSub p b m K) + (dInt b : BSub p b m K) * yB) = 0 := by
    apply hrho_u_unit.mul_right_cancel
    rw [← (rhoB hp b m K).map_mul, ← hfeq, map_pow (rhoB hp b m K), hY0, zero_mul]
  have hrho_y : rhoB hp b m K yB = mkQ p m K (C (-(c : K) / (dInt b : K))) := by
    have h1 : (dInt b : QRing p m K) * rhoB hp b m K yB = -(c : QRing p m K) := by
      have h2 := hrho_Y
      rw [(rhoB hp b m K).map_add, map_intCast (rhoB hp b m K), (rhoB hp b m K).map_mul,
        map_intCast (rhoB hp b m K)] at h2
      linear_combination h2
    have hdu : mkQ p m K (C (dInt b : K)⁻¹) * (dInt b : QRing p m K) = 1 := by
      rw [mkQ_intCast, ← map_mul, ← C_mul, inv_mul_cancel₀ (dInt_cast_ne_zero b), C_1, map_one]
    have hc_eq : -(c : QRing p m K) = mkQ p m K (C (-(c : K))) := by
      rw [mkQ_intCast p m K c, ← (mkQ p m K).map_neg, ← C_neg]
    calc rhoB hp b m K yB
        = mkQ p m K (C (dInt b : K)⁻¹) * ((dInt b : QRing p m K) * rhoB hp b m K yB) := by
            rw [← mul_assoc, hdu, one_mul]
      _ = mkQ p m K (C (dInt b : K)⁻¹) * mkQ p m K (C (-(c : K))) := by rw [h1, hc_eq]
      _ = mkQ p m K (C (-(c : K) / (dInt b : K))) := by rw [← map_mul, ← C_mul]; congr 2; ring
  have hyA : yB.val ∈ ASub hp b H K := ⟨yB.property, hrho_y ▸ CuspPred_C hp b H _⟩
  set L : K[X] := 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val)
  set aX : K[X] := C (2 : K)⁻¹ * L ^ 2
  set bX : K[X] := L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3
  have hrho_X : rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) =
      mkQ p m K (aX * (JTK K p m) ^ 2 + bX * (JTK K p m) ^ 3) := by
    apply hrho_u_unit.mul_right_cancel
    rw [← (rhoB hp b m K).map_mul, ← hgeq, hXeq, mul_comm]
  have hX_cusp : CuspPred hp b H (rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB)) := by
    have d0 : (0 : K[X]).degree < (JTK K p m).degree := by
      rw [degree_zero, JTK_degree hp m]; exact WithBot.bot_lt_coe _
    have hjets := jet_mkQ_unique hp d0 d0 haXd hbXd (w := 0)
    simp only [zero_add, zero_mul, add_zero] at hjets
    rw [← hrho_X] at hjets
    refine ⟨⟨0, by rw [hjets.1, C_0]⟩, hjets.2.1, ?_, ?_⟩
    · intro P hP
      rw [hjets.2.2.1]
      dsimp [aX]
      rw [lamPoly_C_mul, lamPoly_L_sq P (hH P hP) n, hnH P hP, Int.cast_zero, mul_zero]
    · rw [hjets.2.2.1, hjets.2.2.2]
      obtain ⟨hL2_0, hL2_s, _, _⟩ := L_sq_coeffs (K := K) n
      have haX0 : aX.coeff 0 = (2 : K)⁻¹ := by dsimp [aX]; rw [coeff_C_mul, hL2_0, mul_one]
      have haX1 : aX.coeff 1 = 4 * (n 0 : K) := by
        have hs0 : sExp (0 : Fin (m + 1)).val = 1 := by simp [sExp]
        have h1 := hL2_s 0; rw [hs0] at h1
        dsimp [aX]; rw [coeff_C_mul, h1]; ring
      have hL0 : L.coeff 0 = 1 := by
        rw [show L = 1 + ∑ i : Fin (m + 1), C (4 * (n i : K)) * X ^ (sExp i.val) from rfl,
          coeff_add, coeff_one, ite_eq_left_iff.mpr (fun h => (h rfl).elim), sum_coeff_eq]
        have h0 : (∑ i : Fin (m + 1), (C (4 * (n i : K)) * X ^ (sExp i.val)).coeff 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [coeff_C_mul, coeff_X_pow,
            ite_eq_right_iff.mpr (fun h => ((sExp_pos i.val).ne h).elim), mul_zero]
        rw [h0, add_zero]
      have hbX0 : bX.coeff 0 = (dInt b : K) * piA hp b H K z / 2 - 1 / 4 := by
        rw [show bX = L * M + C ((dInt b : K) * piA hp b H K z / 2 - 1 / 4) * L ^ 3 from rfl,
          coeff_add, coeff_mul_zero_eq, hMc0, mul_zero, zero_add, coeff_C_mul,
          show (L ^ 3).coeff 0 = (L.coeff 0) ^ 3 by simp [pow_succ], hL0, one_pow, mul_one]
      rw [haX0, haX1, hbX0, hn0]
      ring
  have hrho_x_cusp : CuspPred hp b H (rhoB hp b m K xB) := by
    have h1 : rhoB hp b m K xB = mkQ p m K (C (dInt b : K)⁻¹) *
        (rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) +
          -(mkQ p m K (C (a : K)))) := by
      have h2 : rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) =
          (a : QRing p m K) + (dInt b : QRing p m K) * rhoB hp b m K xB := by
        rw [(rhoB hp b m K).map_add, map_intCast (rhoB hp b m K), (rhoB hp b m K).map_mul,
          map_intCast (rhoB hp b m K)]
      have hdu : mkQ p m K (C (dInt b : K)⁻¹) * (dInt b : QRing p m K) = 1 := by
        rw [mkQ_intCast, ← map_mul, ← C_mul, inv_mul_cancel₀ (dInt_cast_ne_zero b), C_1, map_one]
      have ha_eq : (a : QRing p m K) = mkQ p m K (C (a : K)) := mkQ_intCast p m K a
      calc rhoB hp b m K xB
          = mkQ p m K (C (dInt b : K)⁻¹) * ((dInt b : QRing p m K) * rhoB hp b m K xB) := by
              rw [← mul_assoc, hdu, one_mul]
        _ = mkQ p m K (C (dInt b : K)⁻¹) *
              (rhoB hp b m K ((a : BSub p b m K) + (dInt b : BSub p b m K) * xB) +
                -(mkQ p m K (C (a : K)))) := by
              congr 1; linear_combination -h2 - ha_eq
    rw [h1]
    exact CuspPred_mul hp b H (CuspPred_C hp b H _)
      (CuspPred_add hp b H hX_cusp (CuspPred_neg hp b H (CuspPred_C hp b H (a : K))))
  have hxA : xB.val ∈ ASub hp b H K := ⟨xB.property, hrho_x_cusp⟩
  refine ⟨xB.val, yB.val, hxA, hyA, hsol, ?_, ?_⟩
  · have h := congrArg (BSub p b m K).val hfeq
    simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_intCast] at h
    exact h
  · have h := congrArg (BSub p b m K).val hgeq
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_intCast] at h
    exact h

lemma sol_int_rat {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K)
    {b : ℕ} (hb : 0 < b) {a c : ℤ}
    (ha0 : 0 ≤ a) (hal : a < dInt b) (hc0 : 0 ≤ c) (hcl : c < dInt b)
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (hH : ∀ g ∈ H, g.totalDegree ≤ 2)
    (e : ℤ) {x y : RatFunc K} (hxA : x ∈ ASub hp b H K) (hyA : y ∈ ASub hp b H K)
    (hsol : solPred b a c (e : RatFunc K) x y) :
    ratPred x ∧ ratPred y := by
  let zA : ASub hp b H K := (e : ASub hp b H K)
  have hzval : zA.val = (e : RatFunc K) := map_intCast (ASub hp b H K).val e
  obtain ⟨n, _, _, hfeq, hgeq⟩ := quartic_forward_extract hp hnd hb ha0 hal hc0 hcl had hcd hcase
    H hH zA hxA hyA (hzval.symm ▸ hsol)
  set u := (uBOfExp hp b m K n).val
  have hu0 : u ≠ 0 := by
    obtain ⟨v, hv⟩ := (uBOfExp_isUnit hp b m K n).exists_right_inv
    intro h0
    have h1 := congrArg Subtype.val hv
    change u * v.val = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hd0 : (dInt b : RatFunc K) ≠ 0 := Int.cast_ne_zero.mpr (dInt_ne_zero b)
  have hu_rat : ratPred u := uBOfExp_rat hp b m K n
  have hy_eq : y = ((u - 2) ^ 4 / u - (c : RatFunc K)) / (dInt b : RatFunc K) := by
    apply mul_left_cancel₀ hd0
    rw [mul_div_cancel₀ _ hd0]
    apply mul_right_cancel₀ hu0
    rw [sub_mul, div_mul_cancel₀ _ hu0]
    linear_combination -hfeq
  have hx_eq : x = ((u - 2) ^ 2 * (1 + (dInt b : RatFunc K) * (e : RatFunc K) * (u - 2)) / u -
      (a : RatFunc K)) / (dInt b : RatFunc K) := by
    rw [hzval] at hgeq
    apply mul_left_cancel₀ hd0
    rw [mul_div_cancel₀ _ hd0]
    apply mul_right_cancel₀ hu0
    rw [sub_mul, div_mul_cancel₀ _ hu0]
    linear_combination -hgeq
  constructor
  · rw [hx_eq]
    exact ratPred_div
      (ratPred_sub
        (ratPred_div
          (ratPred_mul (ratPred_pow (ratPred_sub hu_rat (ratPred_ofNat 2)) 2)
            (ratPred_add ratPred_one (ratPred_mul (ratPred_mul (ratPred_int _) (ratPred_int _))
              (ratPred_sub hu_rat (ratPred_ofNat 2)))))
          hu_rat hu0)
        (ratPred_int _))
      (ratPred_int _) hd0
  · rw [hy_eq]
    exact ratPred_div
      (ratPred_sub (ratPred_div (ratPred_pow (ratPred_sub hu_rat (ratPred_ofNat 2)) 4) hu_rat hu0)
        (ratPred_int _))
      (ratPred_int _) hd0

lemma fibre_equiv {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ p ∣ Module.finrank ℚ K)
    {b : ℕ} (hb : 0 < b) {a c : ℤ}
    (ha0 : 0 ≤ a) (hal : a < dInt b) (hc0 : 0 ≤ c) (hcl : c < dInt b)
    (had : dInt b ∣ 5 * a - 9) (hcd : dInt b ∣ 5 * c - 81)
    (hcase : Odd (Module.finrank ℚ K) ∨
      2 ^ (4 * Module.finrank ℚ K) + 5 ^ (Module.finrank ℚ K) < 73 ^ b)
    {m : ℕ} (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))
    (hH : ∀ g ∈ H, g.totalDegree ≤ 2) (z : ASub hp b H K) :
    Nonempty ({n : Fin (m + 1) → ℤ // (n 0 : K) = piA hp b H K z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0} ≃
      {v : RatFunc K × RatFunc K // v.1 ∈ ASub hp b H K ∧ v.2 ∈ ASub hp b H K ∧ solPred b a c z.val v.1 v.2}) := by
  have hd0 : (dInt b : RatFunc K) ≠ 0 := Int.cast_ne_zero.mpr (dInt_ne_zero b)
  let Φ : {n : Fin (m + 1) → ℤ // (n 0 : K) = piA hp b H K z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0} →
      {v : RatFunc K × RatFunc K // v.1 ∈ ASub hp b H K ∧ v.2 ∈ ASub hp b H K ∧ solPred b a c z.val v.1 v.2} :=
    fun ⟨n, hn0, hnH⟩ =>
      let h := quartic_backward_build hp had hcd H hH z n hn0 hnH
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        let hs := Classical.choose_spec (Classical.choose_spec h)
        ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩
  have hΦ_eq : ∀ s,
      ((uBOfExp hp b m K s.val).val - 2) ^ 4 =
        ((c : RatFunc K) + (dInt b : RatFunc K) * (Φ s).val.2) * (uBOfExp hp b m K s.val).val ∧
      ((uBOfExp hp b m K s.val).val - 2) ^ 2 *
          (1 + (dInt b : RatFunc K) * z.val * ((uBOfExp hp b m K s.val).val - 2)) =
        ((a : RatFunc K) + (dInt b : RatFunc K) * (Φ s).val.1) * (uBOfExp hp b m K s.val).val := by
    intro ⟨n, hn0, hnH⟩
    have hs := Classical.choose_spec (Classical.choose_spec (quartic_backward_build hp had hcd H hH z n hn0 hnH))
    exact ⟨hs.2.2.2.1, hs.2.2.2.2⟩
  refine ⟨Equiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · intro s1 s2 hΦ12
    have h1 := hΦ_eq s1
    have h2 := hΦ_eq s2
    rw [hΦ12] at h1
    set v := (Φ s2).val
    let xB : BSub p b m K := ⟨v.1, ASub_le_BSub hp b H K (Φ s2).property.1⟩
    let yB : BSub p b m K := ⟨v.2, ASub_le_BSub hp b H K (Φ s2).property.2.1⟩
    let zB : BSub p b m K := ⟨z.val, ASub_le_BSub hp b H K z.property⟩
    have _ : IsIntegrallyClosed (BSub p b m K) := BSub_isIntegrallyClosed hp b m K
    have hresB := resultant_BSub_eq_zero zB xB yB (Φ s2).property.2.2
    obtain ⟨u0, _, huniq⟩ :=
      Conjectures.CenterManuscripts.QuarticParameterPrimePowers b hb a c ha0 hal hc0 hcl had hcd
        (BSub p b m K) (BSub_not_isUnit_73 hp b m K) zB xB yB hresB
    have hsat : ∀ s : {n : Fin (m + 1) → ℤ // (n 0 : K) = piA hp b H K z ∧ ∀ g ∈ H, MvPolynomial.eval n g = 0},
        ((uBOfExp hp b m K s.val).val - 2) ^ 4 = ((c : RatFunc K) + (dInt b : RatFunc K) * v.2) * (uBOfExp hp b m K s.val).val →
        ((uBOfExp hp b m K s.val).val - 2) ^ 2 * (1 + (dInt b : RatFunc K) * z.val * ((uBOfExp hp b m K s.val).val - 2)) =
          ((a : RatFunc K) + (dInt b : RatFunc K) * v.1) * (uBOfExp hp b m K s.val).val →
        uBOfExp hp b m K s.val = u0 := by
      intro s hf_s hg_s
      apply huniq
      refine ⟨?_, ?_, (uBOfExp_isUnit hp b m K s.val).dvd, fwd_unit_mod_d_BSub hp b m s.val⟩
      · simp only [eval_sub, eval_pow, eval_X, eval_ofNat, eval_mul, eval_C]
        apply sub_eq_zero.mpr
        have hinj : Function.Injective (BSub p b m K).val := Subtype.val_injective
        apply hinj
        simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_intCast]
        exact hf_s
      · simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_one, eval_X, eval_ofNat, eval_C]
        apply sub_eq_zero.mpr
        have hinj : Function.Injective (BSub p b m K).val := Subtype.val_injective
        apply hinj
        simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_intCast]
        exact hg_s
    have hu12 : uBOfExp hp b m K s1.val = uBOfExp hp b m K s2.val :=
      (hsat s1 h1.1 h1.2).trans (hsat s2 h2.1 h2.2).symm
    exact Subtype.ext (uBOfExp_injective hp hnd b m hu12)
  · rintro ⟨⟨x, y⟩, hxA, hyA, hsol⟩
    obtain ⟨n, hn0, hnH, hf1, hg1⟩ := quartic_forward_extract hp hnd hb ha0 hal hc0 hcl had hcd hcase
      H hH z hxA hyA hsol
    refine ⟨⟨n, hn0, hnH⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hΦ := (hΦ_eq ⟨n, hn0, hnH⟩).2
      have hu0 : (uBOfExp hp b m K n).val ≠ 0 := by
        obtain ⟨w, hw⟩ := (uBOfExp_isUnit hp b m K n).exists_right_inv
        intro h0
        have h1 := congrArg Subtype.val hw
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      have hmul : ((a : RatFunc K) + (dInt b : RatFunc K) * (Φ ⟨n, hn0, hnH⟩).val.1) *
            (uBOfExp hp b m K n).val =
          ((a : RatFunc K) + (dInt b : RatFunc K) * x) * (uBOfExp hp b m K n).val :=
        hΦ.symm.trans hg1
      have hadd := mul_right_cancel₀ hu0 hmul
      exact mul_left_cancel₀ hd0 (add_left_cancel hadd)
    · have hΦ := (hΦ_eq ⟨n, hn0, hnH⟩).1
      have hu0 : (uBOfExp hp b m K n).val ≠ 0 := by
        obtain ⟨w, hw⟩ := (uBOfExp_isUnit hp b m K n).exists_right_inv
        intro h0
        have h1 := congrArg Subtype.val hw
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      have hmul : ((c : RatFunc K) + (dInt b : RatFunc K) * (Φ ⟨n, hn0, hnH⟩).val.2) *
            (uBOfExp hp b m K n).val =
          ((c : RatFunc K) + (dInt b : RatFunc K) * y) * (uBOfExp hp b m K n).val :=
        hΦ.symm.trans hf1
      have hadd := mul_right_cancel₀ hu0 hmul
      exact mul_left_cancel₀ hd0 (add_left_cancel hadd)

end

end QFP
