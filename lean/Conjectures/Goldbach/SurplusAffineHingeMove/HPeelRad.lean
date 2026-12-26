import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelBasis
namespace NianAffineMove.Peel
open Finset
noncomputable section
open scoped Classical
variable {N m q p : ℕ} {P T : Finset ℕ} {δ : ℝ}

structure Valid (N m : ℕ) (δ : ℝ) : Prop where
  large : 100 ≤ Real.log N
  hm : 1 ≤ m
  top : m ≤ N
  good : ¬ exc N δ m

lemma Valid.log_pos (V : Valid N m δ) : 0 < Real.log N := by linarith [V.large]

lemma Valid.factors (V : Valid N m δ) (hp : p ∈ m.primeFactors) : 1 ≤ p ∧ p ≤ N :=
  ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
    (Nat.le_of_dvd V.hm (Nat.dvd_of_mem_primeFactors hp)).trans V.top⟩

lemma log_cmp {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log (by exact_mod_cast (show 0 < x from hx)) (by exact_mod_cast hxy)

lemma Valid.rep_factors (V : Valid N m δ) (hp : p ∈ (rep m).primeFactors) :
    p ∈ m.primeFactors ∧ Real.log p ≤ Real.sqrt (Real.log N) := by
  have hrep : rep m ∣ m := Nat.div_dvd_of_dvd m.prod_primeFactors_dvd
  have hp' := Nat.primeFactors_mono hrep (show m ≠ 0 from Nat.ne_of_gt V.hm) hp
  have hh : 0 < rep m := Nat.pos_of_dvd_of_pos hrep V.hm
  have hl : Real.log (rep m) ≤ Real.sqrt (Real.log N) := le_of_not_gt (fun H => V.good (.inl H))
  exact ⟨hp',(log_cmp (V.factors hp').1
    (Nat.le_of_dvd hh (Nat.dvd_of_mem_primeFactors hp))).trans hl⟩

lemma Valid.large_p (V : Valid N m δ) (hp : p ∈ m.primeFactors)
    (hT : T ⊆ m.primeFactors) (hlt : ∀ t ∈ T, t < p)
    (ha : δ/2 ≤ u N p + wt N T) :
    Real.sqrt (Real.log N) < Real.log p := by
  by_contra! he
  let U := m.primeFactors.filter (fun t : ℕ => Real.log t ≤ Real.sqrt (Real.log N))
  have hin : insert p T ⊆ U := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_filter.mpr ⟨hp,he⟩
    exact mem_filter.mpr ⟨hT ht,(log_cmp (V.factors (hT ht)).1 (hlt t ht).le).trans he⟩
  have hst := wt_mono V.log_pos hin
  have hpT : p ∉ T := fun h => (hlt p h).false
  have he' : wt N (insert p T) = u N p + wt N T := sum_insert hpT
  have he'' : u N (tiny N m) = wt N U := weight_prod N (fun _ ht =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1)
  exact V.good (.inr (by rw [he'']; rw [he'] at hst; exact ha.trans hst))

lemma band_exists (hL : 0 < Real.log N) (hp1 : 1 ≤ p) (hpn : p ≤ N)
    (hp : Real.sqrt (Real.log N) < Real.log p) :
    ∃ s ∈ bands N, 1 ≤ 2*(s:ℝ)*u N p ∧ (s:ℝ)*u N p ≤ 1 := by
  have hl : 0 < Real.log p := (Real.sqrt_nonneg _).trans_lt hp
  have hp0 : 0 < u N p := div_pos hl hL
  have hp' := u_top hL hp1 hpn
  let s := ⌊1 / u N p⌋₊
  have h1 : 1 ≤ s := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hp0).mpr hp')
  have h2 : 1/u N p ≤ Real.sqrt (Real.log N) := by
    unfold u
    rw [div_div_eq_mul_div,one_mul,div_le_iff₀ hl]
    have hi := mul_le_mul_of_nonneg_left hp.le (Real.sqrt_nonneg (Real.log N))
    rwa [Real.mul_self_sqrt hL.le] at hi
  have hs : s ∈ bands N := mem_Icc.mpr ⟨h1,Nat.floor_mono h2⟩
  have h3 : (s:ℝ) ≤ 1/u N p := Nat.floor_le (by positivity)
  have h4 : 1/u N p < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have h5 : (1:ℝ) ≤ s := by exact_mod_cast h1
  exact ⟨s,hs,(div_le_iff₀ hp0).mp (by linarith), (le_div_iff₀ hp0).mp h3⟩

lemma top_exists (hr : 1/4 ≤ wt N m.primeFactors) :
    ∃ q ∈ m.primeFactors, ∀ p ∈ m.primeFactors, p ≤ q := by
  have he : m.primeFactors.Nonempty := by
    by_contra! hn
    rw [hn] at hr
    norm_num [wt] at hr
  exact ⟨_,max'_mem _ he,fun _ hp => le_max' _ _ hp⟩

end
end NianAffineMove.Peel
