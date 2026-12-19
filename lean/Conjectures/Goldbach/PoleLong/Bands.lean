import Conjectures.Goldbach.PoleLong.HeckeShadowBase

/-! Keep the interval discrepancy inside TH-8004. The same U controls
both the power moments and every possible interval in label space. -/
noncomputable section
namespace HeckeShadow
open Finset Filter HeckeSparseMoments HeckeFamilies
open scoped Classical

def band (F : Finset ℕ) (J : Set ℝ) := F.filter fun p => value p ∈ J

/-- There is no restriction on the distribution of the other primes. -/
def BandsAt (n : ℕ) (F : Finset ℕ) : Prop :=
  ∃ J : Fin (deg n + 1) → Set ℝ,
    (∀ i, (J i).OrdConnected) ∧
    (∀ i, (n:ℝ)^(1/2:ℝ) ≤ (band F (J i)).card) ∧
    ∀ i j, i ≠ j → ∀ x ∈ J i, ∀ y ∈ J j, 8 / cutoff n ≤ |x - y|

def Bands : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → ∀ a : Fin 30,
    (cls (central n) a).Nonempty → BandsAt n (cls (central n) a)

def sign (U : Finset ℕ) (p : ℕ) : ℝ := 2 * (if p ∈ U then (1:ℝ) else 0) - 1

def Balanced (n : ℕ) (C : ℝ) (U F : Finset ℕ) : Prop :=
  (∀ J : Set ℝ, J.OrdConnected →
    |2 * ((band F J ∩ U).card : ℝ) - (band F J).card| ≤ budget n C) ∧
  ∀ j : Fin (deg n+1), |∑ p ∈ F, sign U p * basis (deg n) value p j| ≤ errorSize n C

private theorem signed_card (F U : Finset ℕ) :
    ∑ p ∈ F, sign U p = 2 * ((F ∩ U).card:ℝ) - F.card := by
  simp [sign, sum_sub_distrib, mul_comm]

private theorem both_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∃ U ⊆ central n, (∀ p ∈ U, n-p ∉ U) ∧
        ∀ a : Fin 30, Balanced n C U (cls (central n) a) := by
  obtain ⟨C,hC,N,hS⟩ := HeckeUniform.uniform_threshold
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4032] with n hn hn4
  intro he
  let P := central n
  have top (p : ℕ) (hp : p ∈ P) : p ≤ n := by
    have := (mem_Icc.mp (mem_filter.mp hp).1).2
    omega
  have hp : P ⊆ range (n+1) := fun p h => mem_range.mpr (Nat.lt_succ_of_le (top p h))
  have hpr : ∀ p ∈ P, Nat.Prime p := fun p h => (mem_filter.mp h).2
  obtain ⟨U,hu,hr,hw⟩ := hS n hn he P hp value
  refine ⟨U,hu,hr,fun a => ?_⟩
  let F := cls P a
  let B := budget n C / (Real.log n)^(1/8:ℝ)
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hB : 0 ≤ B := by unfold B budget; positivity
  have restrict (W : Finset ℕ) : (P ∩ W) ∩ U = U ∩ W := by
    rw [inter_comm _ U, ← inter_assoc, inter_eq_left.mpr hu]
  have label (J : Set ℝ) : band F J = P ∩ markProg value J 0 n 30 a.val := by
    ext p
    simp only [band, F, cls, mem_inter, mem_filter, mem_markProg,
      Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.prog, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, ⟨⟨Nat.zero_le _, top _ h.1.1⟩,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩⟩
  have hle : budget n C ≤ budget n (2*C) :=
    mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*C) (by positivity)
  constructor
  · intro J hJ
    change |2 * ((band F J ∩ U).card:ℝ) - (band F J).card| ≤ _
    rw [label, restrict]
    exact (hw J hJ 0 n 30 a.val (Nat.zero_le _) le_rfl (by decide) a.isLt).1.trans hle
  intro j
  change |∑ p ∈ F, sign U p * basis (deg n) value p j| ≤ _
  simp only [basis, ← mul_assoc]
  by_cases hj : (j:ℕ) = 0
  · have hh := HeckeZero.zero_from_window_bounds P U n 0 n 30 a.val (2*C)
      (by positivity) (by omega) hu (Nat.zero_le _) le_rfl (fun l hln => by
        have hk := (hw Set.univ Set.ordConnected_univ l n 30 a.val hln le_rfl
          (by decide) a.isLt).2 hpr
        rw [markProg_univ] at hk
        exact hk.trans (div_le_div_of_nonneg_right hle (by positivity)))
    have hF : F = P ∩ HeckeZero.prog 0 n 30 a.val := by
      simpa only [band, Set.mem_univ, filter_true, markProg_univ, HeckeZero.prog,
        Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.prog] using label Set.univ
    rw [hF]
    simpa only [hj, pow_zero, mul_one, sign, errorSize, budget] using hh
  have tail (J : Set ℝ) (hJ : J.OrdConnected) (k : ℕ) (hk : k < n) :
      |∑ p ∈ F.filter (fun p => k < p ∧ value p ∈ J), sign U p| ≤ B := by
    have eq : F.filter (fun p => k < p ∧ value p ∈ J) =
        P ∩ markProg value J (k+1) n 30 a.val := by
      ext p
      simp only [F, cls, mem_inter, mem_filter, mem_markProg,
        Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux.prog, mem_Icc,
        Nat.add_one_le_iff]
      exact ⟨fun h => ⟨h.1.1, ⟨⟨h.2.1,top _ h.1.1⟩,h.1.2⟩,h.2.2⟩,
        fun h => ⟨⟨h.1,h.2.1.2⟩,h.2.1.1.1,h.2.2⟩⟩
    rw [signed_card, eq, restrict]
    exact (hw J hJ (k+1) n 30 a.val hk le_rfl (by decide) a.isLt).2 hpr
  have hm := HeckeZero.log_moments_of_window_thresholds F value (sign U) n B hB
    (fun p h => top p (mem_filter.mp h).1)
    (fun p h => large_value_bound hn4 (mem_filter.mp h).1)
    (fun t _ _ k hk => tail (Set.Ici t) Set.ordConnected_Ici k hk)
    (fun t _ _ k hk => tail (Set.Iic (-t)) Set.ordConnected_Iic k hk)
    j (Nat.pos_of_ne_zero hj)
  have hlog : Real.log n / (Real.log n)^(1/8:ℝ) = (Real.log n)^(7/8:ℝ) := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hl _).ne').mpr
    rw [← Real.rpow_add hl]
    norm_num
  apply hm.trans_eq
  unfold B errorSize budget
  rw [← hlog]
  ring

/-- At most D roots can spoil at most D of the D+1 bands. -/
theorem clean_band {n : ℕ} (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    {F : Finset ℕ} (hf : F ⊆ central n) (hb : BandsAt n F)
    (R : Multiset ℂ) (hR : R.card ≤ deg n) :
    ∃ J : Set ℝ, J.OrdConnected ∧ (n:ℝ)^(1/2:ℝ) ≤ (band F J).card ∧
      ∀ p ∈ band F J, separated value (2 / cutoff n) R p := by
  obtain ⟨J,hJ,hsize,hgap⟩ := hb
  by_contra bad
  have hit (i : Fin (deg n + 1)) :
      ∃ z ∈ R, ∃ x ∈ J i, |x - z.re| < 4 / cutoff n := by
    by_contra h
    apply bad
    refine ⟨J i,hJ i,hsize i,?_⟩
    intro p hp z hz
    by_contra! hh
    obtain ⟨hpf,hpj⟩ := mem_filter.mp hp
    exact h ⟨z,hz,value p,hpj,interval_transfer hn (hf hpf) ht z hh⟩
  choose z hz x hx hclose using hit
  have hinj : Function.Injective z := by
    intro i j he
    by_contra hij
    have h₁ := abs_lt.mp (hclose i)
    rw [he] at h₁
    have h₂ := abs_lt.mp (hclose j)
    apply (not_lt_of_ge (hgap i j hij (x i) (hx i) (x j) (hx j)))
    rw [show 8 / cutoff n = 4 / cutoff n + 4 / cutoff n by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcard : (univ : Finset (Fin (deg n+1))).card ≤ R.toFinset.card :=
    card_le_card_of_injOn z (fun i _ => Multiset.mem_toFinset.mpr (hz i)) hinj.injOn
  have h := hcard.trans ((Multiset.toFinset_card_le R).trans hR)
  simp at h

/-- A clean interval may depend on all the roots, but U is fixed in advance. -/
def CleanAt (n : ℕ) (F : Finset ℕ) : Prop :=
  ∀ R : Multiset ℂ, R.card ≤ deg n →
    ∃ J : Set ℝ, J.OrdConnected ∧ (n:ℝ)^(1/2:ℝ) ≤ (band F J).card ∧
      ∀ p ∈ band F J, separated value (2 / cutoff n) R p

def outside (n : ℕ) (F : Finset ℕ) (Y : Finset ℝ) : Finset ℕ :=
  F.filter fun p => ∀ y ∈ Y, 4 / cutoff n ≤ |value p - y|

def Escapes (n : ℕ) (F : Finset ℕ) : Prop :=
  ∀ Y : Finset ℝ, Y.card ≤ deg n →
    ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) ≤ (outside n F Y).card

/-- Sort by the number of centres to the left. On the complement of the
open windows, each fibre is an interval, including at both endpoints. -/
private theorem outside_interval (Y : Finset ℝ) (r : ℝ) (k : ℕ) :
    Set.OrdConnected {x : ℝ | (∀ y ∈ Y, r ≤ |x - y|) ∧ (Y.filter (· ≤ x)).card = k} := by
  let L (x : ℝ) := Y.filter (· ≤ x)
  have monoL : Monotone L := by
    intro a b hab y hy
    obtain ⟨hy,hya⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,le_trans hya hab⟩
  constructor
  rintro a ⟨ha,hka⟩ b ⟨hb,hkb⟩ x ⟨hax,hxb⟩
  have eq : L a = L b := eq_of_subset_of_card_le (monoL (hax.trans hxb)) (by
    unfold L
    rw [hka,hkb])
  constructor
  · intro y hy
    by_cases h : y ≤ b
    · have hyb : y ∈ L b := mem_filter.mpr ⟨hy,h⟩
      rw [← eq] at hyb
      have hya := (mem_filter.mp hyb).2
      have hh := ha y hy
      rw [abs_of_nonneg (sub_nonneg.mpr hya)] at hh
      exact hh.trans ((sub_le_sub_right hax y).trans (le_abs_self _))
    · have hby := (not_le.mp h).le
      have hh := hb y hy
      rw [abs_of_nonpos (sub_nonpos.mpr hby)] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr (hxb.trans hby))]
      linarith
  · change (L x).card = k
    exact le_antisymm ((card_le_card (monoL hxb)).trans (le_of_eq hkb))
      ((ge_of_eq hka).trans (card_le_card (monoL hax)))

theorem clean_of_escapes {n : ℕ} (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    {F : Finset ℕ} (hf : F ⊆ central n) (h : Escapes n F) : CleanAt n F := by
  intro R hR
  let Y := R.toFinset.image Complex.re
  have hy : Y.card ≤ deg n := card_image_le.trans ((Multiset.toFinset_card_le R).trans hR)
  let rank (p : ℕ) := (Y.filter (· ≤ value p)).card
  have maps (p : ℕ) (_ : p ∈ outside n F Y) : rank p ∈ range (deg n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans hy))
  have count : (range (deg n + 1)).card • ((n:ℝ)^(1/2:ℝ)) ≤
      ∑ _p ∈ outside n F Y, (1:ℝ) := by
    simpa [nsmul_eq_mul] using h Y hy
  obtain ⟨k,_,hk⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum maps
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) count
  let J := {x : ℝ | (∀ y ∈ Y, 4 / cutoff n ≤ |x - y|) ∧ (Y.filter (· ≤ x)).card = k}
  refine ⟨J, outside_interval Y _ k, ?_, ?_⟩
  · have eq : band F J = (outside n F Y).filter (fun p => rank p = k) := by
      ext p
      simp only [band, outside, mem_filter, J, Set.mem_ofPred_eq, rank, and_assoc]
    rw [eq]
    simpa using hk
  · intro p hp z hz
    simp only [band, mem_filter] at hp
    obtain ⟨hpf,hpj⟩ := hp
    by_contra! near
    exact (not_lt_of_ge (hpj.1 z.re (mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩)))
      (interval_transfer hn (hf hpf) ht z near)

theorem repair_clean {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hn : 4032 ≤ n) (ht : 4 ≤ cutoff n)
    (he₁ : budget n C ≤ (n:ℝ)^(1/2:ℝ)/4)
    (he₂ : ((deg n:ℝ)+1) * errorSize n C * (cutoff n)^(deg n) ≤ (n:ℝ)^(1/2:ℝ)/4)
    {F U : Finset ℕ} (hf : F ⊆ central n) (hb : F.Nonempty → CleanAt n F)
    (hw : Balanced n C U F) :
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ U → h p = 0) ∧
      ∀ j : Fin (deg n+1), (∑ p ∈ F, h p * basis (deg n) value p j) =
        ∑ p ∈ F, basis (deg n) value p j := by
  rcases F.eq_empty_or_nonempty with hF|hF
  · exact ⟨fun _ => 0, by simp [hF]⟩
  have ht0 : 0 < cutoff n := by linarith
  have he : 0 ≤ errorSize n C := by
    unfold errorSize budget
    have := Real.log_natCast_nonneg n
    positivity
  apply repair F U (basis (deg n) value) (errorSize n C) hw.2
  apply spread_of_mass F U value (errorSize n C) (2/cutoff n) he (by positivity)
    ((div_le_iff₀ ht0).mpr (by linarith))
  intro R hR
  obtain ⟨J,hJ,hsize,hgood⟩ := hb hF R hR
  let T := band F J ∩ U
  let S := (F ∩ U).filter (separated value (2 / cutoff n) R)
  have hts : T ⊆ S := by
    intro p hp
    obtain ⟨hpj,hpu⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hpj).1,hpu⟩,hgood p hpj⟩
  have hs : (n:ℝ)^(1/2:ℝ)/4 ≤ ∑ p ∈ S, Real.log p := by
    calc
      _ ≤ (T.card:ℝ) := by
        unfold T
        linarith [(abs_le.mp (hw.1 J hJ)).1, show 0 ≤ (n:ℝ)^(1/2:ℝ) by positivity]
      _ ≤ (S.card:ℝ) := by exact_mod_cast card_le_card hts
      _ = ∑ _p ∈ S, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have hpc := hf (mem_inter.mp (mem_filter.mp hp).1).1
        have hi := (mem_Icc.mp (mem_filter.mp hpc).1).1
        have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans h3)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  push_cast
  calc
    _ = ((deg n + 1:ℝ) * errorSize n C * (cutoff n)^(deg n)) * 2^(deg n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (he₂.trans hs) (by positivity)

theorem goal_of_clean : ∀ᶠ n : ℕ in atTop, Even n →
    (∀ a : Fin 30, (cls (central n) a).Nonempty → CleanAt n (cls (central n) a)) →
    GoalAt n := by
  obtain ⟨C,hC,hbal⟩ := both_bounds
  filter_upwards [hbal,eventual_budget C hC] with n hboth hb
  intro heven hclean
  obtain ⟨hn,ht,he₁,he₂⟩ := hb
  obtain ⟨U,hu,hr,hw⟩ := hboth heven
  choose h hh hs he using fun a => repair_clean hC hn ht he₁ he₂
    (F := cls (central n) a) (filter_subset _ _) (hclean a) (hw a)
  let tag := fun p : ℕ => (⟨p % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30)
  refine ⟨fun p => h (tag p) p, fun p => hh _ _, fun p hp => hs _ _ (mt (@hu p) hp), ?_, ?_⟩
  · intro p _
    by_cases hp : p ∈ U
    · exact mul_eq_zero_of_right _ (hs _ _ (hr p hp))
    · exact mul_eq_zero_of_left (hs _ _ hp) _
  · intro a k hk
    have eq := he a ⟨k, Nat.lt_succ_of_le hk⟩
    simp only [basis, ← mul_assoc] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro p hp
    have ht : tag p = a := Fin.ext (mem_filter.mp hp).2
    simp only [ht]

theorem from_bands (h : Bands) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h,goal_of_clean,eventual_budget 1 one_pos] with n hb hg ht
  intro he
  exact hg he fun a ha => clean_band ht.1 ht.2.1 (filter_subset _ _) (hb he a ha)

/-- An unconditional necessary condition for a failure of the shadow problem. -/
theorem failure_cover : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, (cls (central n) a).Nonempty ∧
      ∃ Y : Finset ℝ, Y.card ≤ deg n ∧
        ((outside n (cls (central n) a) Y).card:ℝ) <
          ((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ) := by
  filter_upwards [goal_of_clean,eventual_budget 1 one_pos] with n hg ht
  intro he hfail
  by_contra! hall
  exact hfail (hg he fun a ha => clean_of_escapes ht.1 ht.2.1 (filter_subset _ _) (hall a ha))

/-- Ordered pairs in the whole central interval, including the diagonal.
No congruence or additive constraint on p,q is imposed. -/
def closePairs (n : ℕ) : ℝ :=
  ∑ p ∈ central n,
    (((central n).filter fun q => |value q - value p| < 8 / cutoff n).card:ℝ)

theorem covered_square (n : ℕ) (F : Finset ℕ) (hf : F ⊆ central n) (Y : Finset ℝ) :
    ((F \ outside n F Y).card:ℝ)^2 ≤ Y.card * closePairs n := by
  let A := F \ outside n F Y
  have ha : A ⊆ central n := (sdiff_subset).trans hf
  have hit (p : ℕ) (hp : p ∈ A) : ∃ y ∈ Y, |value p - y| < 4 / cutoff n := by
    obtain ⟨hpF,ho⟩ := mem_sdiff.mp hp
    by_contra! away
    exact ho (mem_filter.mpr ⟨hpF,away⟩)
  choose! f hfy hclose using hit
  let m (y : ℝ) := ((A.filter fun p => f p = y).card:ℝ)
  have sum_m : ∑ y ∈ Y, m y = (A.card:ℝ) := by
    simpa [m] using sum_fiberwise_of_maps_to hfy (fun _ => (1:ℝ))
  have sum_sq : ∑ y ∈ Y, m y ^ 2 = ∑ p ∈ A, m (f p) := by
    rw [← sum_fiberwise_of_maps_to hfy (fun p => m (f p))]
    apply sum_congr rfl
    intro y _
    calc
      m y ^ 2 = ∑ _p ∈ A.filter (fun p => f p = y), m y := by simp [m, pow_two]
      _ = _ := sum_congr rfl fun p hp => congrArg m (mem_filter.mp hp).2.symm
  have he : ∑ p ∈ A, m (f p) ≤ closePairs n := by
    unfold closePairs
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.cast_nonneg _))
    refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
    intro q hq
    obtain ⟨hqA,heq⟩ := mem_filter.mp hq
    have hq' := abs_lt.mp (hclose q hqA)
    rw [heq] at hq'
    have hp' := abs_lt.mp (hclose p hp)
    refine mem_filter.mpr ⟨ha hqA, ?_⟩
    rw [show 8 / cutoff n = 4 / cutoff n + 4 / cutoff n by ring]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Y) (f := m)
  rw [sum_m,sum_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem outside_small : ∀ᶠ n : ℕ in atTop,
    128 * (((deg n:ℝ)+1) * (n:ℝ)^(1/2:ℝ)) * Real.log n ≤ n := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/384)
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually small] with n hlog h
  change 1 ≤ Real.log n at hlog
  have hd : (deg n:ℝ)+1 ≤ 3*Real.log n := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hlog (by norm_num : (1/8:ℝ) ≤ 1)]
  change ‖Real.log n ^ (2:ℝ)‖ ≤ 1/384 * ‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 128 * (3 * Real.log n * Real.sqrt n) * Real.log n := by
      have := Real.log_natCast_nonneg n
      gcongr
    _ = 384 * ((Real.log n)^2 * Real.sqrt n) := by ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n)]

theorem failure_pairs : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    (n:ℝ)^2 ≤ 16384 * deg n * (Real.log n)^2 * closePairs n := by
  filter_upwards [failure_cover, central_lower, outside_small] with n hfail hl hsmall
  intro he hn
  obtain ⟨a,ha,Y,hy,ho⟩ := hfail he hn
  let F := cls (central n) a
  have h₁ : (n:ℝ) ≤ 64 * F.card * Real.log n := (hl a ha).2
  have h₂ : ((F \ outside n F Y).card:ℝ) + (outside n F Y).card = F.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n F Y ⊆ F from filter_subset _ _)
  have hlog := Real.log_natCast_nonneg n
  have h₃ : (n:ℝ) ≤ 128 * (F \ outside n F Y).card * Real.log n := by
    change ((outside n F Y).card:ℝ) < _ at ho
    linarith [mul_le_mul_of_nonneg_right ho.le hlog, congrArg (· * Real.log n) h₂]
  have hp : 0 ≤ closePairs n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc
    (n:ℝ)^2 ≤ (128 * ((F \ outside n F Y).card:ℝ) * Real.log n)^2 := by gcongr
    _ = 16384 * (Real.log n)^2 * ((F \ outside n F Y).card:ℝ)^2 := by ring
    _ ≤ 16384 * (Real.log n)^2 * ((deg n:ℝ) * closePairs n) :=
      mul_le_mul_of_nonneg_left ((covered_square n F (filter_subset _ _) Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)) (by positivity)
    _ = _ := by ring

def PairSaving : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  16384 * deg n * (Real.log n)^2 * closePairs n < (n:ℝ)^2

theorem from_pairs (h : PairSaving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [h, failure_pairs] with n hs hf
  intro he
  exact of_not_not fun hn => (not_lt_of_ge (hf he hn)) (hs he)

end HeckeShadow

theorem HeckeShadow.frozen_of_bands (h : HeckeShadow.Bands) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_bands h

theorem HeckeShadow.frozen_of_pairs (h : HeckeShadow.PairSaving) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
      let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
      ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
        (∀ p ∈ P, h p * h (n-p) = 0) ∧
        ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
          let F := P.filter (fun p => p%30 = a.val)
          (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k) := by
  exact HeckeShadow.from_pairs h
