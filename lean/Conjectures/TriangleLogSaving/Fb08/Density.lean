import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.Goldbach.CentralPositiveDensity
import Conjectures.TriangleLogSaving.Fb08.Sign

-- Density
noncomputable section
namespace FB08
open scoped Classical
open Filter

private def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

private def densityWindow (n : ℕ) :=
  (Finset.range (n+1)).filter fun p => n ≤ 3*p ∧ 3*p ≤ 2*n

private def centralMass (n : ℕ) : ℝ :=
  ∑ p ∈ densityWindow n, primeWeight p * primeWeight (n-p)

private def pairs (n : ℕ) :=
  (densityWindow n).filter fun p => p.Prime ∧ (n-p).Prime

private lemma large_prime_rough {n p : ℕ} (hn : 9 ≤ n) (hp : Nat.Prime p)
    (hs : n ≤ 3*p) : rough n p := by
  have hp3 : 3 ≤ p := by omega
  have hp2 : 9 ≤ p^2 := by nlinarith
  have hlt : n < p^3 := by
    nlinarith only [hs, Nat.mul_le_mul_right p hp2, hp3]
  intro l _ hl hl3 hld
  have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp hld
  exact hlt.not_ge (he ▸ hl3)

private lemma large_member {n q : ℕ} (hn : 9 ≤ n) (hq : Nat.Prime q)
    (hp : Nat.Prime (n-q)) (hlo : n < 2*q) (hhi : 3*q ≤ 2*n) : q ∈ G n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hlo, by omega⟩, hq, ?_⟩, hp⟩
  exact large_prime_rough hn hp (by omega)

private lemma pairs_card_le {n : ℕ} (hn : 9 ≤ n) :
    (pairs n).card ≤ 2 * (G n).card + 1 := by
  let T := (G n).image (fun q => n-q)
  have hsub : pairs n ⊆ insert (n/2) (G n ∪ T) := by
    intro p hp
    obtain ⟨hw,hp1,hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp hw
    rcases lt_trichotomy n (2*p) with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (large_member hn hp1 hp2 h hu))
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      have he : n - (n-p) = p := by omega
      exact ⟨n-p, large_member hn hp2 (he.symm ▸ hp1) (by omega) (by omega), he⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_insert_le (n/2) (G n ∪ T)
  have h₃ := Finset.card_union_le (G n) T
  have h₄ : T.card ≤ (G n).card := Finset.card_image_le
  omega

private lemma centralMass_le {n : ℕ} (hn : 9 ≤ n) :
    centralMass n ≤ (2 * ((G n).card : ℝ) + 1) * (Real.log n)^2 := by
  have he : centralMass n = ∑ p ∈ pairs n, primeWeight p * primeWeight (n-p) := by
    unfold centralMass pairs
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnp
    by_cases h : p.Prime
    · have h' : ¬ (n-p).Prime := fun ht => hnp (Finset.mem_filter.mpr ⟨hp, h, ht⟩)
      unfold primeWeight
      rw [ite_eq_right h', mul_zero]
    · unfold primeWeight
      rw [ite_eq_right h, zero_mul]
  rw [he]
  have hc : ((pairs n).card : ℝ) ≤ 2 * ((G n).card : ℝ) + 1 := by
    exact_mod_cast pairs_card_le hn
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((Real.log n)^2) ?_) ?_
  · intro p hp
    obtain ⟨hw,hp1,hp2⟩ := Finset.mem_filter.mp hp
    have hle := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    rw [primeWeight, ite_eq_left hp1, primeWeight, ite_eq_left hp2, sq]
    have hpp : 1 ≤ (p : ℝ) := by exact_mod_cast hp1.one_le
    have hnp : 1 ≤ ((n-p : ℕ) : ℝ) := by exact_mod_cast hp2.one_le
    exact mul_le_mul (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_of_lt_succ hle))
      (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n p))
      (Real.log_nonneg hnp) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma logSq_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, 32 * (Real.log n)^2 ≤ A * n := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).def
    (show 0 < A / 32 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [Real.rpow_one, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  linarith only [hn]

private lemma many_G {n X : ℕ} {A : ℝ} (hA : 0 < A) (hn : 9 ≤ n) (hu : n ≤ 2*X)
    (hs : 32 * (Real.log n)^2 ≤ A * n) (hm : A * X ≤ centralMass n) :
    4 ≤ (G n).card ∧ (A / 8) * n / (Real.log n)^2 ≤ ((G n).card : ℝ) := by
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hl : 0 < (Real.log n)^2 := sq_pos_of_pos hlog
  have hu' : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hu
  have hp := mul_le_mul_of_nonneg_left hu' hA.le
  have hm' := hm.trans (centralMass_le hn)
  have hr : (4 : ℝ) ≤ ((G n).card : ℝ) := by
    by_contra! hc
    have ht := mul_lt_mul_of_pos_right hc hl
    linarith only [ht, hs, hp, hm', hl]
  refine ⟨by exact_mod_cast hr, (div_le_iff₀ hl).mpr ?_⟩
  linarith only [hs, hp, hm', hl]

private def heavy (A : ℝ) (X : ℕ) :=
  ((Finset.Icc X (2*X)).filter Even).filter fun n => A * X ≤ centralMass n


private def rich (A : ℝ) (X : ℕ) :=
  (E X).filter fun n => A * scale X ≤ ((G n).card : ℝ)

private lemma heavy_card_le {A : ℝ} (hA : 0 < A) {X : ℕ} (hx : 9 ≤ X)
    (hs : ∀ n ≥ X, 32 * (Real.log n)^2 ≤ A * n) :
    (heavy A X).card ≤ (rich (A/32) X).card + 1 := by
  have hsub : heavy A X ⊆ insert (2*X) (rich (A/32) X) := by
    intro n hn
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn',he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn'
    rcases eq_or_lt_of_le hu with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    have hmem : n ∈ E X := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl,h⟩, he⟩
    obtain ⟨_,hd⟩ := many_G hA (hx.trans hl) hu (hs n hl) hm
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmem, le_trans ?_ hd⟩)
    have hX : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hXn : (X:ℝ) ≤ n := by exact_mod_cast hl
    have hnX : (n:ℝ) ≤ (X:ℝ)^2 := by
      have h2 : (n:ℝ) ≤ 2 * X := by exact_mod_cast hu
      have hx2 : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
      nlinarith
    have hln := Real.log_le_log (by linarith : (0:ℝ) < n) hnX
    rw [Real.log_pow] at hln
    norm_num at hln
    have hl2 : (Real.log n)^2 ≤ 4 * (Real.log X)^2 := by
      nlinarith [Real.log_pos hn1, Real.log_pos hX]
    unfold scale
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (sq_pos_of_pos (Real.log_pos hX))
      (sq_pos_of_pos (Real.log_pos hn1))).mpr
    calc
      _ ≤ (A / 32) * X * (4 * (Real.log X)^2) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (A / 8) * X * (Real.log X)^2 := by ring
      _ ≤ _ := by gcongr
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

theorem rich_density :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ X : ℕ in Filter.atTop,
      b * X ≤ (((E X).filter fun n => a * scale X ≤ ((G n).card:ℝ)).card:ℝ) := by
  have hcentral : ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      b * X ≤ ((heavy A X).card : ℝ) :=
    Conjectures.Goldbach.CentralPositiveDensity
  obtain ⟨A,b,hA,hb,X₀,hC⟩ := hcentral
  obtain ⟨N,hN⟩ := eventually_atTop.1 (logSq_small hA)
  refine ⟨A/32, b/2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop N, eventually_ge_atTop 9,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/b))] with X hx hn h9 hlarge
  have h₁ : (2:ℝ) ≤ (X:ℝ) * b := (div_le_iff₀ hb).mp hlarge
  have h₂ : ((heavy A X).card : ℝ) ≤ ((rich (A/32) X).card : ℝ) + 1 := by
    exact_mod_cast heavy_card_le hA h9 (fun n h => hN n (hn.trans h))
  change b/2*X ≤ ((rich (A/32) X).card:ℝ)
  linarith only [h₁,h₂,hC X hx]

end FB08
end

noncomputable section
namespace FB08
open Filter
open scoped Classical

private lemma pw_scale_pos {X : ℕ} (hx : 1 ≤ X) : 0 < L X := by
  have h : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hx
  have hh : (0:ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
  unfold L
  linarith

lemma pw_unif {X m : ℕ} (hx : 1 ≤ X) (hm : m ≤ 2 * X) (q : ℕ) :
    |pw X m q| ≤ 1 := by
  by_cases hq : q ∈ Q m
  · obtain ⟨hw,hp⟩ := Finset.mem_filter.mp hq
    have hq' : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hp.one_le
    have hqm := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    have hle : (q:ℝ) ≤ 2 * X := by exact_mod_cast hqm.le.trans hm
    have hl := Real.log_le_log (by linarith : (0:ℝ)<q) hle
    have hpos := pw_scale_pos hx
    rw [pw, ite_eq_left hq, abs_of_nonneg (div_nonneg (Real.log_nonneg hq') hpos.le)]
    exact (div_le_one hpos).mpr (by unfold L; linarith)
  · simp [pw, hq]

private lemma pw_below {X n q : ℕ} (hx : 1 ≤ X) (hl : 10 ≤ Real.log X)
    (hn : X ≤ n) (hq : q ∈ G n) : 1/4 ≤ pw X n q := by
  obtain ⟨hr,_⟩ := Finset.mem_filter.mp hq
  obtain ⟨hw,hp,_⟩ := Finset.mem_filter.mp hr
  have hQ : q ∈ Q n := Finset.mem_filter.mpr ⟨hw,hp⟩
  obtain ⟨_,hlo,_⟩ := Finset.mem_filter.mp hw
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log hx' (show (X:ℝ) ≤ 2*q by
    exact_mod_cast (show X ≤ 2*q by omega))
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [Real.log_mul (by norm_num) hq'.ne'] at hlog
  rw [pw, ite_eq_left hQ, le_div_iff₀ (pw_scale_pos hx), L, Real.log_mul (by norm_num) hx'.ne']
  linarith

private lemma shrink_ap {X n : ℕ} {b : ℕ → ℝ} {C : ℝ} (hc : 1 ≤ C)
    (hl : 10 ≤ Real.log X) (ha : APBound n b (X / (Real.log X)^10)) :
    APBound n (fun q => b q / (2*C)) (X / (Real.log X)^9) := by
  obtain ⟨M,hM,hb⟩ := ha
  have hc' : 0 < 2*C := by linarith
  refine ⟨M, hM.trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by have : 0 < Real.log X := by linarith
                                                        positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log X) (by decide : 9 ≤ 10))
  · intro d hd a ha
    rw [← Finset.sum_div, abs_div, abs_of_pos hc']
    exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*C)).trans (hb d hd a ha)

private lemma bias_from_rich {X n : ℕ} (hx : 1 ≤ X) (hl : 10 ≤ Real.log X)
    (hn : n ∈ E X) {a C γ : ℝ} (hc : 1 ≤ C) (hg : 0 < γ)
    (hf : ∀ x, |f X x| ≤ C)
    (hs : ∀ q ∈ Q n, q ∉ R n \ A n → f X (n-q) = 0)
    (hu : ∀ q ∈ G n, γ ≤ f X (n-q))
    (hm : a * scale X ≤ ((G n).card:ℝ))
    (hAP : APBound n (fun q => pw X n q * f X (n-q)) (X / (Real.log X)^10)) :
    Bias X n (γ / (8*C) * a) := by
  have hc₀ : 0 < C := by linarith
  have h₂ : 0 < 2*C := by positivity
  obtain ⟨hlow,hhigh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  refine ⟨fun q => (pw X n q * f X (n-q)) / (2*C), ?_, ?_, ?_, shrink_ap hc hl hAP⟩
  · intro q _
    rw [abs_div, abs_mul, abs_of_pos h₂, div_le_iff₀ h₂]
    have hb := mul_le_mul (pw_unif hx hhigh.le q) (hf (n-q)) (abs_nonneg _) zero_le_one
    linarith
  · intro q hq hbad
    simp [hs q hq hbad]
  · calc
      _ = γ / (8*C) * (a * scale X) := by ring
      _ ≤ γ / (8*C) * (G n).card := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ∑ _q ∈ G n, (1/4*γ)/(2*C) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have ht := pw_below hx hl hlow hq
        exact div_le_div_of_nonneg_right
          (mul_le_mul ht (hu q hq) hg.le (by linarith)) h₂.le

theorem density_from_rows
    (hphys : ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ X : ℕ in atTop,
      (∀ x, |f X x| ≤ C) ∧ f X 0 = 0 ∧ (∀ n ∈ E X,
        (∀ q ∈ Q n, q ∉ R n \ A n → f X (n-q) = 0) ∧
          ∀ q ∈ G n, γ ≤ f X (n-q)))
    (hmany : ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℕ in atTop,
        ∃ T ⊆ E X, (((E X) \ T).card : ℝ) ≤ δ * X ∧
          ∀ n ∈ T, APBound n (fun q => pw X n q * f X (n-q)) (X / (Real.log X)^10))
    (hsign : ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X, Bias X n c → ok (c/4) n) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      η*(E X).card ≤ (((E X).filter fun n => ok c n).card:ℝ) := by
  obtain ⟨a,b,ha,hb,hd⟩ := rich_density
  obtain ⟨C,γ,hc,hg,hf⟩ := hphys
  have hc' : 0 < C := by linarith
  let c := γ / (8*C) * a
  have hpos : 0 < c := by unfold c; positivity
  have hδ : 0 < b/2 := by positivity
  refine ⟨c/4,b/2,by positivity,hδ,?_⟩
  let U := fun X => (E X).filter fun n => ok (c/4) n
  have hfinal : ∀ᶠ X : ℕ in atTop, b/2*(E X).card ≤ ((U X).card:ℝ) := by
    filter_upwards [hd,hf,hmany _ hδ,hsign _ hpos,eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 10)] with X hrich hfx hset hsignX hx hl
    obtain ⟨T,_,hbad,hrow⟩ := hset
    let Z := (E X).filter fun n => a * scale X ≤ ((G n).card:ℝ)
    have hsub : Z ⊆ U X ∪ (E X \ T) := by
      intro n hn
      obtain ⟨he,hm⟩ := Finset.mem_filter.mp hn
      by_cases ht : n ∈ T
      · have hs := hfx.2.2 n he
        exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
          ⟨he,hsignX n he (bias_from_rich hx hl he hc hg hfx.1 hs.1 hs.2 hm (hrow n ht))⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨he,ht⟩))
    have hu : (Z.card:ℝ) ≤ (U X).card + (((E X) \ T).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have he : ((E X).card:ℝ) ≤ X := by
      have he' : (E X).card ≤ X := (Finset.card_filter_le _ _).trans (by
        rw [Nat.card_Ico]; omega)
      exact_mod_cast he'
    have hmul := mul_le_mul_of_nonneg_left he hδ.le
    change b * (X:ℝ) ≤ (Z.card:ℝ) at hrich
    linarith only [hu,hbad,hrich,hmul]
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hfinal
  exact ⟨max 1025 X₀, le_max_left _ _, fun X h => hX₀ X ((le_max_right _ _).trans h)⟩

end FB08
end

noncomputable section
namespace FB08
open Filter
open scoped Classical

theorem assembly
    (hphys : ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ X : ℕ in atTop,
      (∀ x, |f X x| ≤ C) ∧ f X 0 = 0 ∧ (∀ n ∈ E X,
        (∀ q ∈ Q n, q ∉ R n \ A n → f X (n-q) = 0) ∧
          ∀ q ∈ G n, γ ≤ f X (n-q)))
    (hpeak : ∀ᶠ X : ℕ in atTop, ∀ m ∈ Finset.Ico X (2*X),
      PeakControl X (pw X m) (f X))
    (henergy : ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in atTop, ∀ p v : ℕ → ℝ,
      ampCond X p C → ampCond X v C → PeakControl X p v →
      ∀ (N : ℕ) [NeZero N], 4*X < N →
        corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ))
    (hfourier : ∀ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ p v : ℕ → ℝ, v 0 = 0 →
      (∀ (N : ℕ) [NeZero N], 4*X < N → (∀ d : ℕ, 1 ≤ d → d ≤ D X → d ∣ N) →
        corr N X p v ≤ (N:ℝ) * (X:ℝ)^(299/100:ℝ)) →
      AllRows X p v ((X:ℝ)^2 / (Real.log X)^B))
    (hmany : ∀ C δ : ℝ, 0 < C → 0 < δ →
      ∀ᶠ X : ℕ in atTop, ∀ v : ℕ → ℝ, (∀ x, |v x| ≤ C) →
      (∀ m ∈ Finset.Ico X (2*X), AllRows X (pw X m) v ((X:ℝ)^2 / (Real.log X)^40)) →
      ∃ T ⊆ E X, (((E X) \ T).card:ℝ) ≤ δ * X ∧
        ∀ n ∈ T, APBound n (fun q => pw X n q * v (n-q)) (X / (Real.log X)^10)) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      η*(E X).card ≤ (((E X).filter fun n => ok c n).card:ℝ) := by
  refine density_from_rows hphys ?_ bias_ok
  obtain ⟨C,γ,hc,_,hf⟩ := hphys
  have hc₀ : 0 < C := by linarith
  intro δ hδ
  filter_upwards [hf,hpeak,henergy C hc₀,hfourier 40,hmany C δ hc₀ hδ,
    eventually_ge_atTop 1] with X hfx hp he hr hw hX
  refine hw (f X) hfx.1 ?_
  intro m hm
  refine hr _ _ hfx.2.1 ?_
  have hpa : ampCond X (pw X m) C :=
    fun j _ => (pw_unif hX (Finset.mem_Ico.mp hm).2.le j).trans hc
  have hfa : ampCond X (f X) C := fun j _ => hfx.1 j
  intro N _ hn _
  exact he _ _ hpa hfa (hp m hm) N hn

end FB08
end
