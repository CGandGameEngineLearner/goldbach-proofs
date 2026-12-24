import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.LfunctionRational

/-!
Unconditional proof of `Conjectures.Bsd.RadcomSt.RankinService` using the
already-accepted modularity theorem `OAI.NumberTheory.RankCircuits.LT.modularity`
in `Conjectures.Bsd.LfunctionRational`.

Adapted from OpenAI/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/ST/Rankin/Euler.lean`
- `OAI/NumberTheory/BSD/RADCOM/ST/Rankin/Atlas.lean`
- `OAI/NumberTheory/BSD/RADCOM/C09/Energy/Atlas.lean`
- `OAI/NumberTheory/BSD/RADCOM/ST/Rankin/Provide.lean`
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStRankinServiceProof

open Filter Set Topology MeasureTheory Real Finset AddCircle
open scoped UpperHalfPlane
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic
open Conjectures.Bsd.RadcomSt (RankinBound curveTr)
open Conjectures.Bsd.SeedC07 (logPrime)

private abbrev Primes := Nat.Primes

private def Band (v : Primes → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ W : Finset (Finset Primes),
    (∀ s ∈ W, ∏ p ∈ s, (p.val : ℝ) ∈ Set.Ico x (exp 1 * x)) →
    ∑ s ∈ W, ∏ p ∈ s, v p ≤ C

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ih hs0, ← Real.mul_rpow ha0 (Finset.prod_nonneg hs0)]

private lemma geo {α : Type} (f X : α → ℝ) (V : Finset α)
    (fp : ∀ a, 0 ≤ f a) (Xp : ∀ a, 0 < X a) {c C : ℝ} (hc : 1 < c)
    (b : ∀ x, 0 < x → ∀ W : Finset α, W ⊆ V →
      (∀ a ∈ W, X a ∈ Set.Ico x (c * x)) → ∑ a ∈ W, f a ≤ C)
    {s : ℝ} (hs : s < 0) (x : ℝ) (hx : 0 < x) (lo : ∀ a ∈ V, x ≤ X a) :
    (∑ a ∈ V, f a * X a ^ s) * (1 - c ^ s) ≤ C * x ^ s := by
  classical
  induction V using Finset.strongInductionOn generalizing x with
  | _ V ih =>
    have cp : 0 ≤ C := by simpa using b x hx ∅ (by simp) (by simp)
    obtain rfl | ne := V.eq_empty_or_nonempty
    · simp; positivity
    obtain ⟨a, ha, m⟩ := V.exists_min_image X ne
    have hsub : 0 ≤ 1 - c ^ s :=
      sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hc.le hs.le)
    have c' : 0 < c := by linarith
    rw [← sum_filter_add_sum_filter_not V (fun a' => X a' < c * X a), add_mul]
    calc
      (∑ a' ∈ V.filter (fun a' => X a' < c * X a), f a' * X a' ^ s) * (1 - c ^ s) +
        (∑ a' ∈ V.filter (fun a' => ¬ X a' < c * X a), f a' * X a' ^ s) * (1 - c ^ s)
        ≤ C * X a ^ s * (1 - c ^ s) + C * (c * X a) ^ s := by
          apply add_le_add
          · refine mul_le_mul_of_nonneg_right ?_ hsub
            refine le_trans ?_ (mul_le_mul_of_nonneg_right
              (b _ (Xp a) _ (filter_subset (fun r => X r < c * X a) V) ?_)
              (rpow_nonneg (Xp a).le s))
            · rw [sum_mul]
              exact sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left
                (rpow_le_rpow_of_nonpos (Xp a) (m _ (mem_filter.mp ha').1) hs.le) (fp _)
            · exact fun a' ha' => ⟨m _ (mem_filter.mp ha').1, (mem_filter.mp ha').2⟩
          · apply ih
            · exact ⟨filter_subset .., fun h =>
                (mem_filter.mp (h ha)).2 (lt_mul_of_one_lt_left (Xp a) hc)⟩
            · exact fun y yp W h => b y yp W (h.trans (filter_subset ..))
            · exact mul_pos c' (Xp _)
            · exact fun _ ha' => le_of_not_gt (mem_filter.mp ha').2
      _ = C * X a ^ s := by rw [mul_rpow c'.le (Xp a).le]; ring
      _ ≤ C * x ^ s :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx (lo a ha) hs.le) cp

private def factor (v : Primes → ℝ) (ε : ℝ) (p : Primes) : ℝ :=
  1 + v p * (p.val : ℝ) ^ (-ε)

private lemma prime_pos_real (p : Primes) : (0 : ℝ) < p.val := by
  exact_mod_cast p.property.pos

private lemma factor_nonneg {v : Primes → ℝ} (hv : 0 ≤ v) (ε : ℝ) (p : Primes) :
    0 ≤ factor v ε p := by
  exact add_nonneg zero_le_one (mul_nonneg (hv p) (rpow_nonneg (prime_pos_real p).le _))

private lemma euler {v : Primes → ℝ} (hv : 0 ≤ v) (hb : Band v) :
    ∃ C, ∀ ε > 0, ∀ V : Finset Primes,
      (∏ p ∈ V, factor v ε p) * (1 - exp (-ε)) ≤ C := by
  obtain ⟨C, b⟩ := hb
  refine ⟨C, fun ε hε V => ?_⟩
  have h := geo (fun s => ∏ p ∈ s, v p) (fun s => ∏ p ∈ s, (p.val : ℝ)) V.powerset
    (fun _ => prod_nonneg fun p _ => hv p)
    (fun _ => prod_pos fun p _ => prime_pos_real p)
    (one_lt_exp_iff.mpr one_pos) (fun y yp W _ => b y yp W)
    (neg_lt_zero.mpr hε) 1 one_pos (fun _ _ => one_le_prod₀ (by
      intro p _; exact_mod_cast p.property.one_lt.le))
  unfold factor
  rw [prod_one_add]
  rw [one_rpow, mul_one, ← exp_mul, one_mul] at h
  convert h using 2
  apply sum_congr rfl
  intro s _
  rw [← finset_prod_rpow_eq _ _ _ (fun p _ => (prime_pos_real p).le), prod_mul_distrib]

private lemma singleton_terms {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h₁ := sum_nonneg (s := s) fun j _ => h j
    nlinarith [h i]

private lemma block {v : Primes → ℝ} (hv : 0 ≤ v) {ε δ c : ℝ} (hε : 0 < ε)
    {n : ℕ} (hδ : ((n : ℝ) + 1) * ε ≤ δ)
    (s : Finset Primes) (hs : ∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n + 1))
    (h : c ≤ ∑ p ∈ s, logPrime p * v p) :
    1 + c * exp (-δ) / ((n : ℝ) + 1) ≤ ∏ p ∈ s, factor v ε p := by
  refine le_trans ?_
    (singleton_terms s _ (fun p => mul_nonneg (hv p) (rpow_nonneg (prime_pos_real p).le _)))
  gcongr
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hlog := (hs p hp).2.le
  rw [rpow_def_of_pos (prime_pos_real p), mul_comm (v p * _), ← mul_assoc]
  have hv_p : 0 ≤ v p := hv p
  gcongr
  · unfold logPrime at hlog
    nlinarith

private def lower (b : ℝ) (N k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1 + b / (i + (N : ℝ) + 1))

private def excess (b : ℝ) (N k : ℕ) : ℝ :=
  ∏ i ∈ range k, (1 + (b - 1) / (i + (N : ℝ) + 2))

private lemma telescoping (b : ℝ) (N k : ℕ) :
    lower b N k = (k + (N : ℝ) + 1) / (N + 1) * excess b N k := by
  unfold lower excess
  induction k with
  | zero =>
    simp [div_self (by positivity : (N : ℝ) + 1 ≠ 0)]
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

private lemma excess_large {b : ℝ} (hb : 1 < b) (N : ℕ) (D : ℝ) :
    ∃ k, D < excess b N k := by
  by_contra! h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (N + 2)).mp
  refine summable_of_sum_range_le (c := D / (b - 1)) (fun _ => by positivity) (fun k => ?_)
  rw [le_div_iff₀ (sub_pos.mpr hb), sum_mul]
  apply le_trans _ (h k)
  unfold excess
  apply le_trans _ (singleton_terms _ _ (fun _ => div_nonneg (by linarith) (by positivity)))
  apply le_add_of_nonneg_of_le zero_le_one
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [← add_assoc]
  ring

private lemma product_lower {v : Primes → ℝ} (hv : 0 ≤ v) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : ∀ n ≥ N, ∃ s : Finset Primes,
      (∀ p ∈ s, logPrime p ∈ Set.Ioo (n : ℝ) (n + 1)) ∧
      c ≤ ∑ p ∈ s, logPrime p * v p)
    (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hd : (k + (N : ℝ) + 1) * ε = δ) :
    ∃ V : Finset Primes, lower (c * exp (-δ)) N k ≤ ∏ p ∈ V, factor v ε p := by
  classical
  choose s hs hlo using (fun i => h (i + N) (by omega))
  have dis (i j : ℕ) (hij : i < j) : Disjoint (s i) (s j) := by
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hlt : ((i + N : ℕ) : ℝ) + 1 ≤ ((j + N : ℕ) : ℝ) := by
      exact_mod_cast (show i + N + 1 ≤ j + N by omega)
    linarith [(hs i p hpi).2, (hs j p hpj).1]
  refine ⟨(range k).biUnion s, ?_⟩
  rw [prod_biUnion]
  · refine prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => ?_)
    rw [← Nat.cast_add]
    apply block hv hε _ _ (hs i) (hlo i)
    rw [← hd]
    push_cast
    gcongr
    exact (mem_range.mp hi).le
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact dis _ _ hlt
    · exact (dis _ _ hgt).symm

private lemma exp_loss {ε δ : ℝ} (h : 0 < ε) (h' : ε ≤ δ) :
    ε * exp (-δ) ≤ 1 - exp (-ε) := by
  calc
    ε * exp (-δ) ≤ ε * exp (-ε) := by gcongr
    _ ≤ (exp ε - 1) * exp (-ε) := by
      gcongr
      linarith [add_one_le_exp ε]
    _ = 1 - exp (-ε) := by rw [sub_mul, ← exp_add]; simp

private theorem rankinBound_of_band (a : Primes → ℤ)
    (hb : Band (fun p => ((a p : ℝ) / p.val) ^ 2)) : RankinBound a := by
  intro c hc h
  let v (p : Primes) := ((a p : ℝ) / p.val) ^ 2
  have hv : 0 ≤ v := fun _ => sq_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨C, upper⟩ := euler hv hb
  obtain ⟨δ, hδ, hd⟩ := exists_between (log_pos hc)
  have hc₀ : 0 < c := by linarith
  let b := c * exp (-δ)
  have hb₁ : 1 < b := by
    rw [show b = c / exp δ by simp [b, exp_neg, div_eq_mul_inv], one_lt_div (exp_pos δ)]
    exact (exp_lt_exp.mpr hd).trans_eq (exp_log hc₀)
  let scale := δ * exp (-δ) / (N + 1)
  obtain ⟨k, hk⟩ := excess_large hb₁ N (C / scale)
  let ε := δ / (k + (N : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := div_le_self hδ.le (le_add_of_nonneg_left (by positivity))
  obtain ⟨V, hV⟩ := product_lower hv hc₀ hN k hε (δ := δ) (by unfold ε; field_simp)
  apply (upper ε hε V).not_gt
  calc
    C < excess b N k * scale := (div_lt_iff₀ (by unfold scale; positivity)).mp hk
    _ = lower b N k * (ε * exp (-δ)) := by
      rw [telescoping]
      unfold scale ε
      field_simp
    _ ≤ (∏ p ∈ V, factor v ε p) * (1 - exp (-ε)) :=
      mul_le_mul hV (exp_loss hε hεδ) (by positivity)
        (prod_nonneg fun p _ => factor_nonneg hv ε p)

private lemma rankinBound_congr {a b : Primes → ℤ} (h : RankinBound a)
    (he : ∀ᶠ p in cofinite, b p = a p) : RankinBound b := by
  intro c hc bad
  apply h c hc
  have hf : {p | b p = a p}ᶜ.Finite := he
  obtain ⟨M, hM⟩ := (hf.image logPrime).bddAbove
  filter_upwards [bad, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
    with n hn hMn
  obtain ⟨s, hs, hlo⟩ := hn
  refine ⟨s, hs, hlo.trans_eq (sum_congr rfl fun p hp => ?_)⟩
  rw [show b p = a p from by_contra fun ne =>
    (hs p hp).1.not_ge ((hM ⟨p, ne, rfl⟩).trans hMn)]

private lemma bessel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℕ → E} (hv : Orthonormal ℂ v) {a : ℕ → ℂ} {x : E}
    (hs : HasSum (fun n => a n • v n) x) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have e (n : ℕ) : inner ℂ (v n) x = a n := by
    apply tendsto_nhds_unique ((innerSL ℂ (v n)).continuous.continuousAt.tendsto.comp hs)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with t ht
    exact (hv.inner_right_sum a (ht (Finset.mem_singleton_self n))).symm
  simpa only [e] using hv.sum_inner_products_le (s := s) x

private lemma circle_bessel {a : ℕ → ℂ} {F : C(AddCircle (1 : ℝ), ℂ)}
    (hs : HasSum (fun n : ℕ => a n • fourier n) F) (s : Finset ℕ) :
    ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  let L := ContinuousMap.toLp (E := ℂ) (α := AddCircle (1 : ℝ)) 2 haarAddCircle ℂ
  have hL : ‖L‖ ≤ 1 := by
    apply le_trans (ContinuousMap.toLp_norm_le _)
    simp [measureUnivNNReal]
  have hs' := L.hasSum hs
  simp only [map_smul] at hs'
  apply le_trans (bessel (orthonormal_fourier.comp _ Nat.cast_injective) hs' s)
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((L.le_opNorm F).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) _

private def point {y : ℝ} (hy : 0 < y) (x : ℝ) : ℍ := ⟨⟨x, y⟩, hy⟩

private def damp (y : ℝ) (n : ℕ) : ℝ := exp (-2 * π * y * n)

private lemma q_pow {y : ℝ} (hy : 0 < y) (x : ℝ) (n : ℕ) :
    Function.Periodic.qParam 1 (point hy x) ^ n =
      damp y n * fourier n (x : AddCircle (1 : ℝ)) := by
  have e : (point hy x : ℂ) = x + y * Complex.I := by
    apply Complex.ext <;> simp [point]
  rw [e, Function.Periodic.qParam, ← Complex.exp_nat_mul, fourier_coe_apply, damp]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  linear_combination 2 * (π : ℂ) * (y : ℂ) * (n : ℂ) * Complex.I_sq

private lemma score_bound {b : ℕ → ℂ} {f : ℍ → ℂ} (hf : Score f b)
    {y : ℝ} (hy : 0 < y) {D : ℝ} (h : ∀ x, ‖f (point hy x)‖ ≤ D) (s : Finset ℕ) :
    ∑ n ∈ s, ‖b n * damp y n‖ ^ 2 ≤ D ^ 2 := by
  let a n : ℂ := b n * damp y n
  have series (x : ℝ) : HasSum (fun n => a n * fourier n (x : AddCircle (1 : ℝ)))
      (f (point hy x)) := by
    simpa only [a, q_pow, ← mul_assoc] using hf (point hy x)
  have ha : Summable a := by simpa using (series 0).summable
  have hs : Summable (fun n : ℕ => a n • (fourier n : C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using ha.norm
  obtain ⟨F, hF⟩ := hs
  apply le_trans (circle_bessel hF s)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [F.norm_le ((norm_nonneg _).trans (h 0))]
  intro t
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ t
  have e : F x = f (point hy x) :=
    (ContinuousMap.hasSum_apply hF (x : AddCircle (1 : ℝ))).unique (series x)
  exact e.symm ▸ h x

private def number (s : Finset Primes) : ℕ := ∏ p ∈ s, p.val

private lemma dvd_number (p : Primes) (s : Finset Primes) :
    p.val ∣ number s ↔ p ∈ s := by
  rw [number, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hd⟩
    rwa [show p = q from Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd)]
  · exact fun hp => ⟨p, hp, dvd_rfl⟩

private lemma number_inj : Function.Injective number := by
  intro s t h
  exact Finset.ext fun p => by rw [← dvd_number, ← dvd_number, h]

private lemma coeff_number (A : Atlas) (s : Finset Primes) :
    A.coeff (number s) = ∏ p ∈ s, A.trace p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [number, A.coeff_one]
  | @insert p s hp ih =>
    have cop : Nat.Coprime p.val (number s) := by
      rwa [p.property.coprime_iff_not_dvd, dvd_number]
    rw [show number (insert p s) = p.val * number s from Finset.prod_insert hp,
      Finset.prod_insert hp, A.coeff_mul cop, A.coeff_prime, ih]

private lemma weight_product (A : Atlas) (s : Finset Primes) :
    ∏ p ∈ s, ((A.trace p : ℝ) / p.val) ^ 2 =
      ((A.coeff (number s) : ℝ) / number s) ^ 2 := by
  rw [coeff_number, number, Finset.prod_pow, Finset.prod_div_distrib]
  push_cast
  rfl

private def dampConst : ℝ := exp (-2 * π * exp 1)

private lemma weighted_le_damped {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : (n : ℝ) ∈ Set.Ico x (exp 1 * x)) (a : ℤ) :
    (x * dampConst) ^ 2 * ((a : ℝ) / n) ^ 2 ≤ ‖(a : ℂ) * damp x⁻¹ n‖ ^ 2 := by
  have hk : dampConst ≤ damp x⁻¹ n := by
    unfold dampConst damp
    rw [mul_assoc (-2 * π), exp_le_exp]
    exact mul_le_mul_of_nonpos_left
      (by rw [inv_mul_eq_div, div_le_iff₀ hx]; exact hn.2.le)
      (by linarith [Real.pi_pos])
  have hd : 0 < damp x⁻¹ n := exp_pos _
  have hK : 0 < dampConst := exp_pos _
  have hn0 : (0 : ℝ) < n := hx.trans_le hn.1
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    (x * dampConst) ^ 2 * ((a : ℝ) / n) ^ 2
      ≤ ((n : ℝ) * damp x⁻¹ n) ^ 2 * ((a : ℝ) / n) ^ 2 := by gcongr; exact hn.1
    _ = (|(a : ℝ)| * damp x⁻¹ n) ^ 2 := by
      rw [mul_pow |(a : ℝ)|, sq_abs]
      field_simp

private lemma band_of_strong (A : Atlas) (h : A.Strong) :
    Band (fun p => ((A.trace p : ℝ) / p.val) ^ 2) := by
  obtain ⟨N, hN⟩ := h
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f, hf, -⟩ := hN.cusp
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  have hK : 0 < dampConst := exp_pos _
  refine ⟨(C / dampConst) ^ 2, ?_⟩
  intro x hx W hW
  have hy : 0 < x⁻¹ := inv_pos.mpr hx
  have hb (t : ℝ) : ‖f (point hy t)‖ ≤ C * x := by
    simpa [point] using hC (point hy t)
  apply le_of_mul_le_mul_left _ (show 0 < (x * dampConst) ^ 2 by positivity)
  rw [show (x * dampConst) ^ 2 * (C / dampConst) ^ 2 = (C * x) ^ 2 by field_simp]
  apply le_trans _ (score_bound hf hy hb (W.image number))
  rw [Finset.mul_sum, Finset.sum_image number_inj.injOn]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [weight_product]
  apply weighted_le_damped hx
  simpa [number] using hW s hs

private theorem rankinBound_of_atlas (A : Atlas) (h : A.Strong) (a : Primes → ℤ)
    (he : ∀ᶠ p in cofinite, a p = A.trace p) : RankinBound a :=
  rankinBound_congr (rankinBound_of_band _ (band_of_strong A h)) he

private theorem exists_atlas_for_curve (E : Conjectures.Bsd.SeedEcTower.Curve) :
    ∃ A : Atlas, A.Strong ∧ ∀ᶠ p in cofinite, curveTr E p = A.trace p := by
  have hΔ : E.integral.Δ ≠ 0 := by
    rw [Conjectures.Bsd.SeedEC.Curve.integral_delta]
    exact mul_ne_zero (by norm_num) E.disc
  have hEll : (E.weier ℚ).IsElliptic := by
    change (E.integral.map (Int.castRingHom ℚ)).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, Int.coe_castRingHom]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hΔ)
  obtain ⟨A, hA, hpoly⟩ := OAI.NumberTheory.RankCircuits.LT.modularity (E.weier ℚ) hEll
  refine ⟨A, hA, ?_⟩
  have hev := OAI.NumberTheory.RankCircuits.HW.eventually_lp
    (E := E.weier ℚ) (W := E.integral) hΔ 1 (one_smul _ _)
  filter_upwards [hev] with p hp
  have hp' : A.poly p =
      1 - Polynomial.C (EC.curveTrace E.integral p) * Polynomial.X +
        Polynomial.C (p.val : ℤ) * Polynomial.X ^ 2 :=
    (hpoly p).symm.trans hp
  have hcoeff := congrArg (fun r : Polynomial ℤ => r.coeff 1) hp'.symm
  have htr : EC.curveTrace E.integral p = A.trace p := by
    simpa [Atlas.poly, Polynomial.coeff_X_pow] using hcoeff
  exact htr

end Conjectures.Bsd.ClosureStRankinServiceProof

theorem Conjectures.Bsd.ClosureStRankinService : Conjectures.Bsd.RadcomSt.RankinService := by
  refine ⟨fun E => ?_⟩
  obtain ⟨A, hA, he⟩ := Conjectures.Bsd.ClosureStRankinServiceProof.exists_atlas_for_curve E
  exact Conjectures.Bsd.ClosureStRankinServiceProof.rankinBound_of_atlas A hA _ he
