import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Residual.HassePower
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Split.DisplacementEncoding
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Split.Pairing
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Bounds
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.JetInverse
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsSubst
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Obstruction.AmplifiedAgreement
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DecodePair
section FileDecodePair
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ R K : Type*} [CommRing R] [Field K]

abbrev Row (I : τ → Finset (σ →₀ ℕ)) := Σ t, ↥(I t)

def probe [DecidableEq τ] (J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ R) (x : σ → R) (b : τ) :
    Matrix (Row I) (Mon σ J) R :=
  Matrix.of fun r m => if r.1 = b then
    coeff m.val (translate x (h b * monomial r.2.val 1)) else 0

theorem ordinaryPair {B : MvPolynomial σ R}
    {I : Finset (σ →₀ ℕ)} (hB : B.support ⊆ I) (x : σ → R)
    (f : MvPolynomial σ R) (k : σ →₀ ℕ) :
    ∑ m : ↥I, B.coeff m.val * coeff k (translate x (f * monomial m.val 1)) =
      coeff k (translate x (f * B)) := by
  classical
  rw [Finset.sum_coe_sort I (fun m => B.coeff m * coeff k (translate x (f * monomial m 1)))]
  conv_rhs =>
    rw [B.as_sum, Finset.sum_subset (f := fun m => monomial m (B.coeff m)) hB (fun m _ hm => by
      exact (congrArg (monomial m) (notMem_support_iff.mp hm)).trans (map_zero _)), Finset.mul_sum, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← coeff_C_mul_apply, ← translate_C x, ← map_mul, mul_left_comm,
      C_mul_monomial, mul_one]

variable {s J : ℕ}
  [Fintype τ] [DecidableEq τ] {I : τ → Finset (σ →₀ ℕ)}

theorem mixedPair {B : τ → Mixed σ s K}
    (hB : ∀ t, (B t).support ⊆ I t) (x : σ → K)
    (h : τ → MvPolynomial σ K) (b : τ) (k : Mon σ J) :
    ∑ r : Row I, coeff r.2.val (B r.1) * C (probe J I h x b r k) =
      coeff k.val (ordShift x (ordinary (h b) * B b)) := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (ordinaryPair (hB b)
      (C ∘ x) (ordinary (h b)) k.val)
    change _ = coeff m.val (B b) * _
    rw [probe, Matrix.of_apply, ite_eq_left rfl, ← coeff_ordinary, ordinary_translate,
      map_mul ordinary, ordinary_monomial, map_one]
    rfl
  · intro i _ hi
    simp [probe, hi]
  · simp

theorem blockPair {B : τ → MvPolynomial σ R}
    (hB : ∀ t, (B t).support ⊆ I t) (x : σ → R)
    (h : τ → MvPolynomial σ R) (b : τ) (k : Mon σ J) :
    ∑ r : Row I, coeff r.2.val (B r.1) * probe J I h x b r k =
      coeff k.val (translate x (h b * B b)) := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single b]
  · simpa [probe] using ordinaryPair (hB b) x (h b) k.val
  · intro i _ hi
    simp [probe, hi]
  · simp

def SimCert {σ ι Λ Alt Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    (z : ι → σ → W p s K)
    (S : ι → Alt → Matrix Rw Col K)
    (first : Alt) (target : Λ → ι) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix (Λ × Col) Rw (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i a c c', Jet (z i) radius
      ((G * (S i first).map (C (σ := σ × Fin s))) c c')
      ((G * (S i a).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ l c c', Jet (z (target l)) radius
      ((G * (S (target l) first).map (C (σ := σ × Fin s))) c c')
      (if c = (l,c') then 1 else 0))

end Consecutive.Decode
end
end
end FileDecodePair

-- Runs.DecodeWeights
section FileDecodeWeights
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

variable {σ K : Type*} [Field K] {w : σ → ℝ} {d e : ℝ}
    {f g : MvPolynomial σ K}

theorem leading_part (w : σ → ℝ) (hf : f ≠ 0) :
    ∃ (d : ℝ) (L : MvPolynomial σ K), L ≠ 0 ∧ Homog w d L ∧
      Deg w d f ∧ OnSupp (fun m => weight w m < d) (f - L) := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  let Q (i : σ →₀ ℕ) := weight w i = weight w m
  refine ⟨_, keep Q f, support_nonempty.mp ⟨m, mem_support_keep.mpr ⟨hm, rfl⟩⟩,
    onSupp_keep _ _, hmax, ?_⟩
  intro i hi
  exact lt_of_le_of_ne ((Deg.sub (show Deg w _ f from hmax)
    ((show Deg w _ f from hmax).keep Q)) _ hi) (onSupp_sub_keep Q f _ hi)

theorem product_bound (h : Deg w d (f * g)) {m n : σ →₀ ℕ}
    (hm : m ∈ f.support) (hn : n ∈ g.support) :
    weight w m + weight w n ≤ d := by
  obtain ⟨a, L, hL, hLa, hf, hfl⟩ := leading_part w
    (support_nonempty.mp ⟨m, hm⟩)
  obtain ⟨b, M, hM, hMb, hg, hgm⟩ := leading_part w
    (support_nonempty.mp ⟨n, hn⟩)
  refine (add_le_add (hf _ hm) (hg _ hn)).trans ?_
  have hs : OnSupp (fun i => weight w i < a + b) (f*g - L*M) := by
    rw [show f*g - L*M = (f-L)*g + L*(g-M) by ring]
    exact (hfl.mul hg (U := fun i => weight w i < a + b) fun i j hi hj =>
      by rw [map_add]; exact add_lt_add_of_lt_of_le hi hj).add
      (OnSupp.mul hLa.deg hgm fun i j hi hj =>
        by rw [map_add]; exact add_lt_add_of_le_of_lt hi hj)
  obtain ⟨i, hi⟩ := support_nonempty.mpr (mul_ne_zero hL hM)
  have ho := (hLa.mul hMb) _ hi
  have h₀ : i ∉ (f*g-L*M).support := fun hi' => (hs _ hi').ne ho
  rw [← ho]
  apply h
  apply mem_support_iff.mpr
  have he := notMem_support_iff.mp h₀
  rw [coeff_sub, sub_eq_zero] at he
  exact he.symm ▸ mem_support_iff.mp hi

theorem cancel_bound (h : Deg w d (f*g)) (hf : f ≠ 0)
    (hf' : ∀ c, Deg w c f → e ≤ c) : Deg w (d-e) g := by
  intro n hn
  rw [le_sub_iff_add_le']
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  exact (add_le_add (hf' _ hmax) le_rfl).trans (product_bound h hm hn)

theorem hasse_cost (hf : Deg w d f) (k : σ →₀ ℕ) :
    Deg w (d - weight w k) (hasse k f) := by
  intro m hm
  rw [le_sub_iff_add_le, ← map_add]
  apply hf
  apply mem_support_iff.mpr
  have ho : coeff m (hasse k f) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_hasse] at ho
  exact right_ne_zero_of_mul ho

theorem hasse_quotient_cost (hr : Deg w d g) {q : MvPolynomial σ K}
    {k : σ →₀ ℕ} (hk : k ∈ (hasseSeries (f*g)).support) (h : hasse k (f*g) = f*q) :
    Deg w (d - weight w k) q := by
  have hn := (mem_support_hasseSeries ..).mp hk
  rw [h] at hn
  have hf := left_ne_zero_of_mul hn
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (weight w)
    (support_nonempty.mpr hf)
  have hc := hasse_cost ((show Deg w _ f from hmax).mul hr) k
  rw [h, add_sub_assoc] at hc
  intro n hq
  exact le_of_add_le_add_left (product_bound hc hm hq)

theorem displacement_cost {s : ℕ} (U : σ → WP σ s K) (hw : ∀ i, 0 ≤ w i)
    (k : σ →₀ ℕ) : Deg w (weight w k) (disp U k) := by
  unfold disp
  rw [Finsupp.weight_apply]
  refine Deg.prod (fun i _ => ?_)
  simp only [nsmul_eq_mul]
  exact ((Deg.C (hw i)).sub (Deg.X le_rfl)).pow _

end Consecutive.Decode
end
end
end FileDecodeWeights

-- Runs.DecodeEncode
section FileDecodeEncode
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

theorem weighted_factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * weight v d ≤ weight (fun i => v i.1 * w i) m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    ite_eq_right (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hv i) (hw (i, j)))) (Finset.mem_univ 0))
    simp only [hbase, nsmul_eq_mul, mul_one]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hv i)
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]

variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]

def CostEncoded (v : σ → ℝ) (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℝ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ Deg v td B ∧
    DisplacementAgreement p L (ordinary h * B) Φ

variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L : ℕ} {v : σ → ℝ} {td : ℝ}
  {Φ Φ' : Mixed σ s K}

theorem CostEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    CostEncoded v p L h wd td Φ :=
  ⟨0, .zero, Deg.zero, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩

theorem CostEncoded.zero : CostEncoded v p L h wd td (0 : Mixed σ s K) :=
  CostEncoded.of_matches_zero fun c _ => c.refl _

theorem CostEncoded.add (hΦ : CostEncoded v p L h wd td Φ)
    (hΦ' : CostEncoded v p L h wd td Φ') :
    CostEncoded v p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', ht.add ht', fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)

theorem CostEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, CostEncoded v p L h wd td (a i)) :
    CostEncoded v p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => CostEncoded.add) CostEncoded.zero ha

theorem costEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hv : ∀ i, 0 ≤ v i) (hr : Deg v td r)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    CostEncoded v p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine CostEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · have hq' := hasse_quotient_cost hr hk hq
      have hr' : Deg v (td - weight v k) (C m * ordinary q : Mixed σ s K) :=
        (hq'.map C).C_mul m
      exact (hr'.mul (displacement_cost (basePow p s) hv k)).mono (sub_add_cancel ..).le
  · refine CostEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _

theorem costEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hv : ∀ i, 0 ≤ v i) (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : Deg v (td - M) a)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    CostEncoded v p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine CostEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := weighted_factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we v hv m (coeff m R)
  rw [heq]
  change CostEncoded v _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine costEncoded_term (Deg.monomial ?_) hw hv ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : weight v k ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    exact (ht.mul (Deg.monomial hk')).mono (sub_add_cancel ..).le
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

theorem degree_of_factor {δ : ℝ} {v : σ → ℝ}
    {f g : MvPolynomial σ K} (hv : ∀ i, 0 ≤ v i)
    (hf : f ≠ 0) (hfg : Deg v δ (f*g)) : Deg v δ g := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf
  exact fun _ hn => (le_add_of_nonneg_left (weight_nonneg hv m)).trans
    (product_bound hfg hm hn)

theorem encode_powers [Fact p.Prime] [Fintype σ] {T : ℕ}
    {M E c : ℝ} {q : MvPolynomial σ K} {R : WP σ s K}
    (hv : ∀ i, 0 ≤ v i) (hT : L ≤ T)
    (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hq : Deg v c q) :
    CostEncoded v p L (q ^ (T - L)) wd (M + L * c)
      (C (aeval (basePow p s) q ^ T * R)) := by
  have hs : q ^ (T - L) * q ^ L = q ^ T := by rw [← pow_add, Nat.sub_add_cancel hT]
  rw [← map_pow, ← hs]
  refine costEncoded_residual hv hM hE ((hq.pow L).mono ?_) hw ?_
  · linarith
  · intro r k hk
    rw [hs]
    simpa only [Finset.prod_singleton] using
      OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul ({()} : Finset Unit)
        (fun _ => q) (fun _ => T) r k hk

end Consecutive.Decode
end
end
end FileDecodeEncode

-- Runs.DecodeSelector
section FileDecodeSelector
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ : Type*} [Field K] {J : ℕ} {v : σ → ℝ}

def rowset [Finite σ] (hv : ∀ i, 0 < v i) (L : ℝ) : Finset (σ →₀ ℕ) :=
  (show {m : σ →₀ ℕ | weight v m ≤ L}.Finite from finite_weight_le hv L).toFinset

@[simp] theorem mem_rowset [Finite σ] (hv : ∀ i, 0 < v i) {L : ℝ} {m : σ →₀ ℕ} :
    m ∈ rowset hv L ↔ weight v m ≤ L := by
  simp [rowset]

theorem support_rowset [Finite σ] {R : Type*} [CommSemiring R] (hv : ∀ i, 0 < v i)
    {L : ℝ} {f : MvPolynomial σ R} (hf : Deg v L f) : f.support ⊆ rowset hv L :=
  fun i hi => (mem_rowset hv).mpr (hf i hi)

theorem coeff_pow_vanish {f : MvPolynomial σ K} (h : constantCoeff f = 0)
    (g : MvPolynomial σ K) (k : Mon σ J) : coeff k.val (f^(J+1)*g) = 0 := by
  have ha := OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul
    ({()} : Finset Unit) (fun _ => f) (fun _ => J+1) g k.val k.le
  simpa only [Finset.prod_singleton, h, Nat.add_sub_cancel_left, pow_one, zero_dvd_iff] using ha

theorem coeff_mul_trunc (f g : MvPolynomial σ K) (k : Mon σ J) :
    coeff k.val (f * keep (fun m : σ →₀ ℕ => m.degree ≤ J) g) =
      coeff k.val (f * g) := by
  classical
  rw [coeff_mul_apply, coeff_mul_apply]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have he : i+j = k.val := Finset.mem_antidiagonal.mp hij
  have h : j.degree ≤ J := by
    have hd := k.le
    rw [← he, map_add] at hd
    exact le_trans (Nat.le_add_left ..) hd
  exact congrArg (fun t => coeff i f * t) ((coeff_keep _ _ _).trans (ite_eq_left h))

theorem local_selector {f : MvPolynomial σ K} {x : σ → K}
    (hx : eval x f ≠ 0) (m : Mon σ J) :
    ∃ V : MvPolynomial σ K, V.totalDegree ≤ J ∧
      ∀ k : Mon σ J, coeff k.val (translate x (f*V)) =
        coeff k.val (monomial m.val (1 : K)) := by
  classical
  let a := (eval x f)⁻¹
  let r := 1 - translate x f * C a
  have hr : constantCoeff r = 0 := by
    simp [r, a, constantCoeff_translate, mul_inv_cancel₀ hx]
  let g := (C a * ∑ i ∈ Finset.range (J+1), r^i) * monomial m.val (1 : K)
  let P (i : σ →₀ ℕ) := i.degree ≤ J
  refine ⟨translate (-x) (keep P g), (totalDegree_translate_le ..).trans ?_, ?_⟩
  · exact Finset.sup_le fun i hi => (mem_support_keep.mp hi).2
  intro k
  rw [map_mul, translate_translate, add_neg_cancel, translate_zero, AlgHom.id_apply,
    coeff_mul_trunc]
  unfold g
  rw [← mul_assoc, ← mul_assoc, show translate x f * C a = 1 - r by rw [sub_sub_cancel],
    mul_neg_geom_sum, sub_mul, one_mul, coeff_sub_apply, coeff_pow_vanish hr _ k, sub_zero]

def Separated (x : Λ → σ → K) (v : σ → ℝ) (b : ℝ) : Prop :=
  ∀ l, ∃ Q : MvPolynomial σ K, Deg v b Q ∧ eval (x l) Q ≠ 0 ∧
    ∀ l', l' ≠ l → eval (x l') Q = 0

theorem separated_grid {A : Type*} [Fintype A] {x : Λ → σ → K}
    (L : A → MvPolynomial σ K) (D : A → Finset K) (c : A → ℝ)
    (hc : ∀ a, 0 ≤ c a) (hL : ∀ a, Deg v (c a) (L a))
    (hD : ∀ a l, eval (x l) (L a) ∈ D a)
    (hi : Function.Injective (fun l a => eval (x l) (L a))) :
    Separated x v (∑ a, (D a).card * c a) := by
  classical
  intro l
  let E (a : A) := (D a).erase (eval (x l) (L a))
  let Q (a : A) := ∏ u ∈ E a, (L a - C u)
  refine ⟨∏ a, Q a, ?_, ?_, ?_⟩
  · refine Deg.prod fun a _ => ?_
    refine (Deg.prod (d := fun _ => c a) (fun u (_ : u ∈ E a) =>
      (hL a).sub (Deg.C (r := u) (hc a)))).mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.erase_subset ..))) (hc a)
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    unfold Q
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    rw [map_sub, eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hu).1.symm
  · intro l' hl'
    have hne := mt (@hi l' l) hl'
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    unfold Q
    rw [map_prod]
    have hu : eval (x l') (L a) ∈ E a := Finset.mem_erase.mpr ⟨ha, hD _ _⟩
    refine Finset.prod_eq_zero hu ?_
    rw [map_sub, eval_C, sub_self]

theorem Separated.mono {x : Λ → σ → K} {a b : ℝ} (h : Separated x v a) (h' : a ≤ b) :
    Separated x v b := by
  intro l
  obtain ⟨Q, hQ, hu, hv⟩ := h l
  exact ⟨Q, hQ.mono h', hu, hv⟩

def selectorCost (b : ℝ) (J : ℕ) : ℝ := (J+1 : ℝ)*b + J

theorem Separated.select [DecidableEq Λ] [DecidableEq σ]
    {x : Λ → σ → K} {b : ℝ} (h : Separated x v b)
    (hv : ∀ i, v i ≤ 1) (l : Λ) (m : Mon σ J)
    {f : MvPolynomial σ K} (hf : eval (x l) f ≠ 0) :
    ∃ V : MvPolynomial σ K, Deg v (selectorCost b J) V ∧
      ∀ l' (k : Mon σ J), coeff k.val (translate (x l') (f * V)) =
        if (l, m) = (l', k) then 1 else 0 := by
  classical
  obtain ⟨Q, hQ, hn, ho⟩ := h l
  have hq : eval (x l) (f * Q ^ (J+1)) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero hf (pow_ne_zero _ hn)
  obtain ⟨P, hP, hc⟩ := local_selector hq m
  refine ⟨Q^(J+1)*P, ?_, ?_⟩
  · have hd : Deg v (J : ℝ) P :=
      ((Deg.total P).mono (Nat.cast_le.mpr hP)).mono_weight hv
    exact ((hQ.pow _).mul hd).mono (by simp [selectorCost])
  intro l' k
  by_cases hl' : l' = l
  · subst l'
    rw [← mul_assoc, hc k, coeff_monomial_apply]
    simp only [Prod.mk.injEq, true_and, Mon.val_injective.eq_iff]
  · rw [mul_left_comm, map_mul, map_pow, coeff_pow_vanish
      (by rw [constantCoeff_translate]; exact ho l' hl') _ k, ite_eq_right]
    exact fun he => hl' (congrArg Prod.fst he.symm)

end Consecutive.Decode
end
end
end FileDecodeSelector

-- Runs.DecodeInverse
section FileDecodeInverse
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ : Type*} [Field K]
  [DecidableEq Λ] [Fintype τ] [DecidableEq τ] {J : ℕ} {v : σ → ℝ}
  {x : Λ → σ → K} {b : ℝ} {I : τ → Finset (σ →₀ ℕ)}
  {h : τ → MvPolynomial σ K}

def Covers (I : Finset (σ →₀ ℕ)) (v : σ → ℝ) (L : ℝ) : Prop :=
  ∀ m, weight v m ≤ L → m ∈ I

theorem covers_rowset [Finite σ] (hv : ∀ i, 0 < v i) {L d : ℝ} (hd : d ≤ L) :
    Covers (rowset hv L) v d := fun _ hm => (mem_rowset hv).mpr (hm.trans hd)

theorem Covers.support {R : Type*} [CommSemiring R] {U : Finset (σ →₀ ℕ)} {L : ℝ}
    (h : Covers U v L) {f : MvPolynomial σ R} (hf : Deg v L f) :
    f.support ⊆ U := fun _ hm => h _ (hf _ hm)

theorem Covers.mono {U : Finset (σ →₀ ℕ)} {L d : ℝ}
    (h : Covers U v L) (hd : d ≤ L) : Covers U v d := fun _ hm => h _ (hm.trans hd)

variable [DecidableEq σ]

theorem Separated.probe_recover (hx : Separated x v b)
    (hv : ∀ i, v i ≤ 1) (a : τ)
    (hcov : Covers (I a) v (selectorCost b J)) (hn : ∀ l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (Λ × Mon σ J) (Row I) K, ∀ l a' c k,
      (V * probe J I h (x l) a') c k =
        if a = a' ∧ c = (l,k) then 1 else 0 := by
  classical
  choose B hB hcoeff using fun (l : Λ) (m : Mon σ J) => hx.select hv l m (hn l)
  refine ⟨Matrix.of fun c r => if a = r.1 then coeff r.2.val (B c.1 c.2) else 0, ?_⟩
  rintro l a' ⟨t,m⟩ k
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · by_cases he : a = a'
    · subst a'
      simpa [probe] using (ordinaryPair (hcov.support (hB t m)) (x l) (h a) k.val).trans
        (hcoeff t m l k)
    · simp [probe, he]
  · intro a' _ ha'
    simp [Ne.symm ha']
  · simp

def fullProbe (J : ℕ) (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (x : Λ → σ → K) : Matrix (Row I) (τ × Λ × Mon σ J) K :=
  Matrix.of fun r c => probe J I h (x c.2.1) c.1 r c.2.2

def diffProbe (J : ℕ) (I : τ → Finset (σ →₀ ℕ)) (h : τ → MvPolynomial σ K)
    (x : Λ → σ → K) (a b : τ) : Matrix (Row I) (Λ × Mon σ J) K :=
  Matrix.of fun r c => (probe J I h (x c.1) a - probe J I h (x c.1) b) r c.2

theorem Separated.full_left (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    (hcov : ∀ a, Covers (I a) v (selectorCost b J))
    (hn : ∀ a l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (τ × Λ × Mon σ J) (Row I) K, V * fullProbe J I h x = 1 := by
  choose V hV using fun a => hx.probe_recover hv a (hcov a) (hn a)
  refine ⟨Matrix.of fun c r => V c.1 c.2 r, ?_⟩
  ext ⟨a,c⟩ ⟨a',l,k⟩
  simpa only [fullProbe, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    using hV a l a' c k

theorem Separated.diff_left (hx : Separated x v b) (hv : ∀ i, v i ≤ 1)
    {a a' : τ} (hne : a ≠ a') (hcov : Covers (I a) v (selectorCost b J))
    (hn : ∀ l, eval (x l) (h a) ≠ 0) :
    ∃ V : Matrix (Λ × Mon σ J) (Row I) K, V * diffProbe J I h x a a' = 1 := by
  obtain ⟨V,hV⟩ := hx.probe_recover hv a hcov hn
  refine ⟨V, ?_⟩
  ext c ⟨l,k⟩
  change (V * (probe J I h (x l) a - probe J I h (x l) a')) c k = _
  rw [Matrix.mul_sub, Matrix.sub_apply, hV, hV]
  simp [hne, Matrix.one_apply]

end Consecutive.Decode
end
end
end FileDecodeInverse

-- Runs.DecodeSimultaneous
section FileDecodeSimultaneous
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ τ ι : Type*} [Field K] [DecidableEq σ] [DecidableEq Λ]
  {p s J : ℕ} [Fact p.Prime] [NeZero s] {v : σ → ℝ} {b d : ℝ}
  {z : ι → σ → W p s K} {target : Λ → ι} {Φ : WP σ s K}

theorem simultaneous_normalize (J : ℕ)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hv : ∀ i, v i ≤ 1) (hn : ∀ l, waeval (z (target l)) Φ ≠ 0) (d : ℝ)
    (c : Λ × Mon σ J) :
    ∃ V : Mixed σ s K, WittDeg p d V ∧ Deg v (selectorCost b J) V ∧
      ∀ l (k : Mon σ J), Jet (z (target l)) d
        (coeff k.val (C Φ * ordShift (center (z (target l))) V))
        (if c = (l,k) then 1 else 0) := by
  rcases c with ⟨l,m⟩
  obtain ⟨A,hA,hInv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr (hn l)) d
  obtain ⟨V,hV,hVal⟩ := hx.select hv l m (f := 1) (by simp)
  refine ⟨C A * ordinary V, ((WittDeg.C hA).mul (.ordinary _)).mono (add_zero d).le,
    (hV.map C).C_mul _, ?_⟩
  intro l' k
  have hv' := hVal l' k
  rw [one_mul] at hv'
  rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
    coeff_C_mul_apply, coeff_ordinary, hv']
  split
  next he =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [map_one, mul_one]
    exact hInv
  · rw [map_zero, mul_zero]

variable [Fintype τ] [DecidableEq τ] {I : τ → Finset (σ →₀ ℕ)}
  {h : τ → MvPolynomial σ K} {D : ℝ} {L : τ → ℝ}

theorem simultaneous (first : τ)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hv : ∀ i, v i ≤ 1) (hn : ∀ l, waeval (z (target l)) Φ ≠ 0)
    (hcov : ∀ t, Covers (I t) v (L t + selectorCost b J))
    (hB : ∀ t, ∃ B : Mixed σ s K, WittDeg p D B ∧ Deg v (L t) B ∧
      ∀ i, Rect (z i) d J (ordShift (center (z i)) (ordinary (h t) * B)) (C Φ)) :
    SimCert z (fun i => probe J I h (center (z i))) first target (D+d) d := by
  choose B hW hL hΩ using hB
  choose V hw hv' hN using simultaneous_normalize J hx hv hn d
  let G : Matrix (Λ × Mon σ J) (Row I) (WP σ s K) :=
    Matrix.of fun c r => coeff r.2.val (B r.1 * V c)
  have product (i : ι) (a : τ) (c : Λ × Mon σ J) (k : Mon σ J) :
      Jet (z i) d
        ((G * (probe J I h (center (z i)) a).map (C (σ := σ × Fin s))) c k)
        (coeff k.val (C Φ * ordShift (center (z i)) (V c))) := by
    have supp (t : τ) : (B t * V c).support ⊆ I t :=
      (hcov t).support ((hL t).mul (hv' c))
    have he := mixedPair (B := fun t => B t * V c) supp (center (z i)) h a k
    rw [← mul_assoc, map_mul] at he
    exact (Jet.of_eq he).trans ((hΩ a i).mul_right _ k.val k.le)
  exact ⟨G, fun c r => ((hW r.1).mul (hw c)) r.2.val,
    fun i a c k => (product i first c k).trans (product i a c k).symm,
    fun l c k => (product (target l) first c k).trans (hN c l k)⟩

end Consecutive.Decode
end
end
end FileDecodeSimultaneous

-- Runs.DecodeAmplify
section FileDecodeAmplify
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
open OAI.NumberTheory.Transcendence.PolyAction

variable {σ K Λ ι : Type*} [Field K] {p s J T : ℕ}
  {v : σ → ℝ} {b c d : ℝ} {F G : WP σ s K} {q : MvPolynomial σ K}
  {z : ι → σ → W p s K} {target : Λ → ι}

theorem residual_exists [NeZero s] (hv : ∀ i, 0 ≤ v i)
    (h : aeval (basePow p s) q ∣ G)
    (hG : Deg (scaledWt p v) (c * P p s) G) (hE : Deg (energy p) (c * P p s) G) :
    ∃ U : WP σ s K, G = aeval (basePow p s) q * U ∧
      Deg (scaledWt p v) (c * P p s) U ∧ Deg (energy p) (c * P p s) U := by
  by_cases h0 : G = 0
  · exact ⟨0, by rw [h0, mul_zero], .zero, .zero⟩
  obtain ⟨U, hu⟩ := h
  rw [hu] at h0 hG hE
  exact ⟨U, hu, degree_of_factor (scaledWt_nonneg p hv) (left_ne_zero_of_mul h0) hG,
    degree_of_factor (energy_nonneg p) (left_ne_zero_of_mul h0) hE⟩

theorem patch_cost (T J : ℕ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G) :
    Deg (scaledWt p v) ((T * d + ↑(2*J : ℕ) * c) * P p s)
      (patchPower T ↑(2*J : ℕ) F G) ∧
    Deg (energy p) (c * (T * P p s)) (patchPower T ↑(2*J : ℕ) F G) := by
  have hp := P_nonneg (p := p) (s := s)
  constructor
  · have h0 := mul_nonneg hc hp
    exact (deg_patchPower T _ h0 hF
      (hG.mono (le_add_of_nonneg_left (mul_nonneg hd hp)))).mono (by ring_nf; exact le_rfl)
  · refine (deg_patchPower T _ (show (0:ℝ) ≤ 0 from le_rfl) hE ?_).mono ?_
    · simpa
    · exact le_of_eq (by ring)

variable [Fintype σ] [Fact p.Prime] [NeZero s]

theorem power_encoding {R : WP σ s K} {M : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hM : Deg (scaledWt p v) (M * P p s) R)
    (hE : Deg (energy p) (c * (T * P p s)) R) (hq : Deg v b q) :
    CostEncoded v p (2*J) (q ^ (T - 2*J)) ((c+2) * (T * P p s)) (M + ↑(2*J : ℕ)*b)
      (C (aeval (basePow p s) q ^ T * R)) := by
  refine encode_powers hv hT hM hE ?_ hq
  have hP := P_nonneg (p := p) (s := s)
  linear_combination
    (P p s) * (Nat.cast_le (α := ℝ)).mpr hf +
    (P p s) * (Nat.cast_le (α := ℝ)).mpr hT

def multiplier (q : MvPolynomial σ K) (T J : ℕ) : Bool → MvPolynomial σ K
  | false => 1
  | true => q ^ (T - 2*J)

def cost (T J : ℕ) (c d : ℝ) : Bool → ℝ
  | false => T*d + ↑(2*J : ℕ)*c
  | true => T*c + ↑(2*J : ℕ)*c

theorem amplify (hv : ∀ i, 0 ≤ v i) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G)
    (hq : Deg v c q) (hdiv : aeval (basePow p s) q ∣ G)
    (hjet : ∀ i, Jet (z i) (P p s / 2) F G) (a : Bool) :
    ∃ Φ : WP σ s K,
      CostEncoded v p (2*J) (multiplier q T J a) ((c+2)*(T * P p s)) (cost T J c d a)
        (C Φ) ∧ ∀ i, Jet (z i) (J * P p s) Φ (G^T) := by
  cases a with
  | false =>
    obtain ⟨hM,hEn⟩ := patch_cost T J hc hd hF hG hE hE'
    refine ⟨patchPower T ↑(2*J : ℕ) F G, ?_, fun i => ?_⟩
    · have he := power_encoding hv hT hf hM hEn (Deg.one (R := K) (w := v) le_rfl)
      simpa only [multiplier, cost, one_pow, map_one, one_mul, mul_zero, add_zero] using he
    · have hp := P_nonneg (p := p) (s := s)
      exact (jet_patchPower T (cut := ↑(2*J : ℕ)) (by positivity) (by positivity)
        (hjet i)).mono (le_of_eq (by push_cast; ring))
  | true =>
    obtain ⟨U,hu,hM,hEn⟩ := residual_exists hv hdiv hG hE'
    refine ⟨G^T, ?_, fun i => Jet.refl _⟩
    · rw [hu, mul_pow]
      exact power_encoding (M := T*c) hv hT hf ((hM.pow _).mono (le_of_eq (by ring)))
        ((hEn.pow _).mono (le_of_eq (by ring))) hq

variable [DecidableEq σ] [DecidableEq Λ]

theorem SimCert.mono {σ ι Λ Alt Rw Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Rw] [DecidableEq Λ] [DecidableEq Col]
    {z : ι → σ → W p s K} {S : ι → Alt → Matrix Rw Col K}
    {first : Alt} {target : Λ → ι} {D D' r r' : ℝ}
    (h : SimCert z S first target D r) (hD : D ≤ D') (hr : r' ≤ r) :
    SimCert z S first target D' r' := by
  obtain ⟨G,hG,hA,hB⟩ := h
  exact ⟨G, fun c i => (hG c i).mono hD, fun i a c k => (hA i a c k).mono hr,
    fun l c k => (hB l c k).mono hr⟩

theorem decode [CharP K p]
    {I : Bool → Finset (σ →₀ ℕ)}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hT : 2*J ≤ T) (hf : Fintype.card σ ≤ T)
    (hF : Deg (scaledWt p v) (d * P p s) F) (hG : Deg (scaledWt p v) (c * P p s) G)
    (hE : Deg (energy p) (c * P p s) F) (hE' : Deg (energy p) (c * P p s) G)
    (hq : Deg v c q) (hdiv : aeval (basePow p s) q ∣ G)
    (hjet : ∀ i, Jet (z i) (P p s / 2) F G)
    (hn : ∀ l, waeval (z (target l)) G ≠ 0)
    (hx : Separated (fun l => center (z (target l))) v b)
    (hcov : ∀ a, Covers (I a) v (cost T J c d a + selectorCost b J)) :
    SimCert z (fun i => probe J I (multiplier q T J) (center (z i))) false target
      ((c+3)*(T * P p s)) (J * P p s) := by
  have hN (l : Λ) : waeval (z (target l)) (G ^ T) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (hn l)
  refine SimCert.mono (simultaneous (D := (c+2)*(T*P p s)) false hx hv' hN hcov ?_) ?_ le_rfl
  · intro a
    obtain ⟨Φ,⟨B,hW,hL,hRect⟩,hJet⟩ :=
      amplify hv hc hd hT hf hF hG hE hE' hq hdiv hjet a
    refine ⟨B,hW,hL,fun i => ?_⟩
    have hh : (J : ℝ) * P p s < P p s * (J+1) := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one _) P_pos
    refine (hRect.rect hh (z i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hJet i)
  · have hP := P_nonneg (p := p) (s := s)
    linear_combination (P p s) * (Nat.cast_le (α := ℝ)).mpr
      (show J ≤ T by omega)

end Consecutive.Decode
end
end
end FileDecodeAmplify

-- Runs.DecodeBudget
section FileDecodeBudget
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

variable {σ : Type*} {v : σ → ℝ} {Γ g c b ρ : ℝ} {J T : ℕ}

def budget (Γ g c : ℝ) (T : ℕ) : Bool → ℝ
  | false => (Γ-4*g)*T
  | true => (c+2)*T

def sets [Finite σ] (hv : ∀ i, 0 < v i) (Γ g c : ℝ) (T : ℕ) (a : Bool) :
    Finset (σ →₀ ℕ) := rowset hv (budget Γ g c T a)

structure Plan (Γ g c b ρ : ℝ) : Prop where
  cost_nn : 0 ≤ c
  sep_nn : 0 ≤ b
  gap : 0 < g
  gap_le : g ≤ 1
  low_nn : 0 ≤ Γ - 8*g
  rho_pos : 0 < ρ
  rho_le : ρ ≤ 1/4
  amp : 3*ρ*c ≤ g
  sel : 2*ρ*(b+1) ≤ g

theorem plan_small (hc : 0 ≤ c) (hb : 0 ≤ b) (hg : 0 < g) (hg' : g ≤ 1)
    (hΓ : 0 ≤ Γ - 8*g) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → Plan Γ g c b ρ := by
  let ρ₀ := min (1/4) (min (g/(3*(c+1))) (g/(2*(b+1))))
  refine ⟨ρ₀, by unfold ρ₀; positivity, ?_⟩
  intro ρ hρ hu
  obtain ⟨h1,h2,h3⟩ := show ρ ≤ 1/4 ∧ ρ ≤ g/(3*(c+1)) ∧ ρ ≤ g/(2*(b+1)) from
    ⟨(le_min_iff.mp hu).1, le_min_iff.mp (le_min_iff.mp hu).2⟩
  refine ⟨hc,hb,hg,hg',hΓ,hρ,h1,?_,?_⟩
  · have hh := (le_div_iff₀ (by positivity : 0 < 3*(c+1))).mp h2
    linear_combination hh + 3*hρ.le
  · have hh := (le_div_iff₀ (by positivity : 0 < 2*(b+1))).mp h3
    linear_combination hh

theorem Plan.sizes (h : Plan Γ g c b ρ) (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) :
    1 ≤ J ∧ 3*J ≤ T ∧ ρ/2*T ≤ J ∧ (J : ℝ) ≤ ρ*T := by
  have hl : 1 ≤ J := hJ ▸ Nat.le_floor (by simpa)
  have hu : (J : ℝ) ≤ ρ*T := hJ ▸ Nat.floor_le (by linarith)
  have ht := Nat.lt_floor_add_one (ρ * T)
  rw [← hJ] at ht
  have h1 : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hl
  have h3 : 3*(J : ℝ) ≤ T := by
    linear_combination 3*hu + 3*(T:ℝ)*h.rho_le
      + (1/4)*(Nat.cast_nonneg (α := ℝ) T)
  exact ⟨hl,by exact_mod_cast h3, by linarith,hu⟩

theorem Plan.cover [Finite σ] (h : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (a : Bool) :
    Covers (sets hv Γ g c T a) v (cost T J c (Γ-8*g) a + selectorCost b J) := by
  obtain ⟨hl,_,_,hu⟩ := h.sizes hT hJ
  have h1 : 1 ≤ (J : ℝ) := Nat.one_le_cast.mpr hl
  have hc := h.cost_nn
  have hb := h.sep_nn
  have hr := h.rho_pos
  have hg := h.gap
  have hs : selectorCost b J ≤ g*T := by
    unfold selectorCost
    linear_combination (T:ℝ)*h.sel + (2*b+2)*hu + b*h1 + (Nat.cast_nonneg (α := ℝ) J)
  have ha : ↑(2*J : ℕ)*c ≤ g*T := by
    push_cast
    linear_combination (T:ℝ)*h.amp + 2*c*hu + c*(T:ℝ)*hr.le
  refine covers_rowset hv ?_
  cases a
  · rw [budget,cost]
    linear_combination ha + hs + 2*g*(Nat.cast_nonneg (α := ℝ) T)
  · rw [budget,cost]
    linear_combination ha + hs + 2*(T:ℝ)*h.gap_le

theorem Plan.select [Finite σ] (h : Plan Γ g c b ρ) (hv : ∀ i, 0 < v i)
    (hT : 1 ≤ ρ*T) (hJ : J = ⌊ρ*T⌋₊) (a : Bool) :
    Covers (sets hv Γ g c T a) v (selectorCost b J) := by
  have := h.low_nn
  have := h.cost_nn
  refine (h.cover hv hT hJ a).mono (le_add_of_nonneg_left ?_)
  cases a <;> rw [cost] <;> positivity

theorem Plan.budget_le (h : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (T : ℕ) (a : Bool) : budget Γ g c T a ≤ (c+2)*T := by
  cases a
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [h.gap]
  · exact le_rfl

end Consecutive.Decode
end
end
end FileDecodeBudget

-- Runs.DecodeDimensions
section FileDecodeDimensions
section
noncomputable section

namespace Consecutive.Decode

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Finsupp (weight)

open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)

variable {σ : Type*} [Fintype σ] {v : σ → ℝ} {L S : ℝ} {a : σ → ℕ}
  {J T j : ℕ} {Γ g c b ρ : ℝ}

theorem quotient_degree {m : σ →₀ ℕ} (ha : ∀ i, S ≤ a i * v i)
    (hv : ∀ i, 0 < v i) (hm : weight v m ≤ L) (hS : 0 < S) (h : L < (j+1 : ℝ)*S) :
    (Finsupp.equivFunOnFinite.symm (fun i => m i / a i)).degree ≤ j := by
  have eq (i : σ) : ((m i / a i : ℕ) : ℝ) * S ≤ m i * v i := by
    calc
      _ ≤ ↑(m i / a i : ℕ) * (a i * v i) :=
        mul_le_mul_of_nonneg_left (ha i) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [mul_comm]; exact Nat.mul_div_le _ _)) (hv i).le
  have le : (∑ i, ((m i / a i : ℕ) : ℝ))*S ≤ weight v m := by
    rw [Finset.sum_mul, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_le_sum fun i _ => (eq i).trans_eq (nsmul_eq_mul _ _).symm
  have lt := (mul_lt_mul_iff_left₀ hS).mp (lt_of_le_of_lt (le.trans hm) h)
  rw [Finsupp.degree_eq_sum]
  apply Nat.le_of_lt_succ
  exact_mod_cast lt

theorem card_block (hv : ∀ i, 0 < v i)
    (ha : ∀ i, S ≤ a i * v i) (hS : 0 < S) (h : L < (j+1 : ℝ)*S) :
    card ↥(rowset hv L) ≤ (∏ i, a i) * card (Mon σ j) := by
  classical
  have ha' (i : σ) : 0 < a i := Nat.pos_of_ne_zero fun hi => by
    have := ha i
    rw [hi, Nat.cast_zero, zero_mul] at this
    exact hS.not_ge this
  let split (m : ↥(rowset hv L)) : (∀ i, Fin (a i)) × Mon σ j :=
    ⟨fun i => ⟨m.val i % a i, Nat.mod_lt _ (ha' i)⟩,
      ⟨_, quotient_degree ha hv ((mem_rowset hv).mp m.property) hS h⟩⟩
  have hinj : Function.Injective split := by
    intro m n e
    apply Subtype.ext
    ext i
    have er : m.val i % a i = n.val i % a i :=
      congrArg Fin.val (congrFun (congrArg Prod.fst e) i)
    have eq : m.val i / a i = n.val i / a i :=
      DFunLike.congr_fun (congrArg (fun x => x.2.val) e) i
    exact (Nat.mod_add_div (m.val i) (a i)).symm.trans
      (by rw [eq, er, Nat.mod_add_div])
  simpa only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective split hinj

theorem Plan.dimension_block (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (ha : ∀ i, 2*(c+2)/ρ ≤ a i * v i)
    (T : ℕ) (e : Bool) :
    card ↥(sets hv Γ g c T e) ≤ (∏ i, a i) * card (Mon σ (⌊ρ*T⌋₊ / 2)) := by
  have hr := plan.rho_pos
  have hc := plan.cost_nn
  refine card_block hv ha (by positivity) ((plan.budget_le hΓ T e).trans_lt ?_)
  rw [← mul_div_assoc, lt_div_iff₀ hr]
  have he : ⌊ρ*T⌋₊ + 1 ≤ 2*(⌊ρ*T⌋₊ / 2 + 1) := by omega
  have he' : (⌊ρ*T⌋₊ : ℝ) + 1 ≤ 2*((⌊ρ*T⌋₊ / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast he
  have lt := lt_of_lt_of_le (Nat.lt_floor_add_one (ρ*T)) he'
  linear_combination (c+2)*lt

theorem Plan.dimension (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) (ha : ∀ i, 2*(c+2)/ρ ≤ a i * v i) (T : ℕ) :
    card (Row (sets hv Γ g c T)) ≤ 2*(∏ i, a i) * card (Mon σ (⌊ρ*T⌋₊ / 2)) := by
  rw [Fintype.card_sigma, Fintype.sum_bool, mul_assoc, two_mul]
  exact Nat.add_le_add (plan.dimension_block hΓ hv ha T true)
    (plan.dimension_block hΓ hv ha T false)

theorem Plan.uniform_dimension (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) {N : ℕ} {n : σ → ℕ} (hn : ∏ i, n i = N)
    {w : ℝ} (hw : 0 < w) (hmin : ∀ i, w ≤ n i * v i)
    (T : ℕ) :
    card (Row (sets hv Γ g c T)) ≤
      (2*⌈(2*(c+2)/ρ)/w⌉₊^card σ) * (N * card (Mon σ (⌊ρ*T⌋₊ / 2))) := by
  let A := ⌈(2*(c+2)/ρ)/w⌉₊
  have ha : ∀ i, 2*(c+2)/ρ ≤ (↑(A*n i) : ℝ) * v i := by
    intro i
    rw [Nat.cast_mul, mul_assoc]
    exact ((div_le_iff₀ hw).mp (Nat.le_ceil _)).trans
      (mul_le_mul_of_nonneg_left (hmin i) (Nat.cast_nonneg _))
  refine (plan.dimension hΓ hv ha T).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hn]
  simp only [A, mul_assoc]

theorem Plan.column_growth (plan : Plan Γ g c b ρ)
    (hT : 1 ≤ ρ*T) : card (Mon σ (⌊ρ*T⌋₊ / 2)) ≤ T ^ card σ := by
  obtain ⟨_,ht,_,_⟩ := plan.sizes hT rfl
  exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)

theorem Plan.polynomial_growth (plan : Plan Γ g c b ρ) (hΓ : Γ ≤ c)
    (hv : ∀ i, 0 < v i) {N : ℕ} {n : σ → ℕ} (hn : ∏ i, n i = N)
    {w : ℝ} (hw : 0 < w) (hmin : ∀ i, w ≤ n i * v i)
    (hT : 1 ≤ ρ*T) (hc : 2*⌈(2*(c+2)/ρ)/w⌉₊^card σ ≤ T)
    {r : ℕ} (hN : N ≤ T^r) :
    card (Row (sets hv Γ g c T)) ≤ T^(1 + (r + card σ)) := by
  rw [pow_add, pow_add, pow_one]
  exact (plan.uniform_dimension hΓ hv hn hw hmin T).trans
    (Nat.mul_le_mul hc (Nat.mul_le_mul hN (plan.column_growth hT)))

end Consecutive.Decode
end
end
end FileDecodeDimensions
