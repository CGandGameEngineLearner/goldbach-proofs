import Conjectures.Goldbach.PoleLong.PrimeSamples

/-! Signed interpolation on reflection-free samples. All moments, including
the constant moment, use the original logarithms and normalized labels. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial Partial Filter
open scoped Classical

theorem lagrange {S : Finset ℕ} (hi : Set.InjOn value S)
    {g : ℝ[X]} (hg : g.natDegree < S.card) (x : ℝ) :
    eval x g = ∑ p ∈ S, eval (value p) g * Radial.weight value x S p := by
  have hd : g.degree < ↑S.card := degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  have he := congrArg (eval x) (Lagrange.eq_interpolate hi hd)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,Radial.weight] using he

theorem match_subset {D : ℕ} {F S : Finset ℕ} (hs : S ⊆ F) (hc : D < S.card)
    (hi : Set.InjOn value S) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ h : ℕ → ℝ, (∀ p, p ∉ S → h p = 0) ∧ matched F D h := by
  let w (p : ℕ) := ∑ i ∈ F, Real.log i * Radial.weight value (value i) S p
  let h (p : ℕ) := if p ∈ S then w p / Real.log p else 0
  have hz : ∀ p, p ∉ S → h p = 0 := fun _ hn => ite_eq_right hn
  refine ⟨h,hz,fun k hk => ?_⟩
  have he (x : ℝ) : x^k = ∑ p ∈ S, value p^k * Radial.weight value x S p := by
    simpa only [eval_X_pow] using lagrange (g:=(X:ℝ[X])^k) hi
      (by rw [natDegree_X_pow]; omega) x
  calc
    _ = ∑ p ∈ S, h p * Real.log p * value p^k := by
      exact (sum_subset hs (fun p _ hnp => by rw [hz p hnp,zero_mul,zero_mul])).symm
    _ = ∑ p ∈ S, ∑ i ∈ F, Real.log i * (value p^k * Radial.weight value (value i) S p) := by
      refine sum_congr rfl fun p hps => ?_
      have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (hp p hps).one_lt)
      unfold h w
      rw [ite_eq_left hps,div_mul_cancel₀ _ hl.ne',sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum,← he]

def signedAt (n D : ℕ) (Z : Finset ℕ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ p, h p ≠ 0 → p ∈ central n ∧ 2*p < n ∧ p ∉ Z ∧ p%4=1) ∧
    (∀ p ∈ central n, h p * h (n-p) = 0) ∧
    ∀ a : Fin 30, matched (cls (central n) a) D h ∧
      ((cls (central n) a).filter fun p => h p ≠ 0).card ≤ D+1

theorem signed_of_count {n D : ℕ} {Z : Finset ℕ} (hn : 93 ≤ n)
    (hc : ∀ a : Fin 30, a.val.Coprime 30 → D+Z.card < (samples n a).card) :
    signedAt n D Z := by
  have step (a : Fin 30) :
      ∃ h : ℕ → ℝ, (∀ p, h p ≠ 0 → p ∈ central n ∧ 2*p < n ∧ p ∉ Z ∧ p%4=1) ∧
        matched (cls (central n) a) D h ∧
        ((cls (central n) a).filter fun p => h p ≠ 0).card ≤ D+1 := by
    by_cases ha : a.val.Coprime 30
    · have ht : D+1 ≤ (samples n a \ Z).card := by
        have hu : (samples n a).card ≤ (samples n a \ Z).card + Z.card := card_le_card_sdiff_add_card
        have := hc a ha
        omega
      obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq ht
      have ht' : S ⊆ samples n a := hs.trans sdiff_subset
      have hsf : S ⊆ cls (central n) a := fun _ h => (in_left ha (ht' h)).1
      obtain ⟨h,hz,hm⟩ := match_subset (D:=D) hsf (by omega)
        ((sample_inj ha).mono (coe_subset.mpr ht')) (fun _ h => (sample_info ha (ht' h)).2.2.1)
      have hm' (p : ℕ) (hp : h p ≠ 0) : p ∈ S := Classical.byContradiction fun hn => hp (hz p hn)
      refine ⟨h,?_,hm,?_⟩
      · intro p hp
        have hS := hm' p hp
        exact ⟨(mem_filter.mp (hsf hS)).1,(in_left ha (ht' hS)).2,(mem_sdiff.mp (hs hS)).2,
          (sample_info ha (ht' hS)).2.2.2.2⟩
      · exact (card_le_card (show _ ⊆ S from fun p hp => hm' p (mem_filter.mp hp).2)).trans hcard.le
    · have hF : cls (central n) a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact ha (by rw [← he]; exact reduced hn hp)
      exact ⟨fun _ => 0,by simp,by simp [matched,hF],by simp⟩
  choose g hs hm hc' using step
  let h p := g (tag p) p
  have ht (p : ℕ) (hp : h p ≠ 0) := hs (tag p) p hp
  refine ⟨h,ht,?_,?_⟩
  · intro p _
    by_cases hp : h p = 0
    · rw [hp,zero_mul]
    by_cases hq : h (n-p) = 0
    · rw [hq,mul_zero]
    have := (ht p hp).2.1
    have := (ht (n-p) hq).2.1
    omega
  · intro a
    have he (p : ℕ) (hp : p ∈ cls (central n) a) : h p = g a p := by
      have htag : tag p = a := Fin.ext (mem_filter.mp hp).2
      simp only [h,htag]
    constructor
    · intro k hk
      exact (sum_congr rfl (fun p hp => by rw [he p hp])).trans (hm a k hk)
    · rw [filter_congr (fun p hp => by rw [he p hp] : ∀ p ∈ cls (central n) a,
        (h p ≠ 0) ↔ (g a p ≠ 0))]
      exact hc' a

theorem signed_eventually : ∀ᶠ n : ℕ in atTop, signedAt n (deg n) ∅ := by
  filter_upwards [sample_degree,eventually_ge_atTop 93] with n hs hn
  exact signed_of_count hn (by simpa using hs)

/-- Even if negative weights are allowed, the cap alone forces wide support. -/
theorem support_lower {n : ℕ} (hn : 93 ≤ n) {F : Finset ℕ} (hs : F ⊆ central n)
    {h : ℕ → ℝ} {D : ℕ} (hm : matched F D h) (hb : ∀ i ∈ F, h i ≤ 3) :
    F.card ≤ 6 * (F.filter fun i => h i ≠ 0).card := by
  rcases eq_empty_or_nonempty F with rfl|hf
  · simp
  obtain ⟨p,hp,hmax⟩ := F.exists_max_image (fun i => Real.log i) hf
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast (mem_filter.mp (hs hp)).2.one_lt)
  let U := F.filter fun i => h i ≠ 0
  have he := hm 0 (Nat.zero_le D)
  simp only [pow_zero,mul_one] at he
  have ht : (F.card:ℝ) * (Real.log p/2) ≤ (U.card:ℝ) * (3*Real.log p) := by
    calc
      _ = ∑ _i ∈ F, Real.log p/2 := by simp
      _ ≤ ∑ i ∈ F, Real.log i := sum_le_sum fun _ hi => log_ratio hn (hs hp) (hs hi)
      _ = ∑ i ∈ U, h i * Real.log i := by
        rw [← he]
        symm
        refine sum_subset (filter_subset _ _) fun i hi hnot => ?_
        have hz : h i = 0 := Classical.byContradiction fun hne =>
          hnot (mem_filter.mpr ⟨hi,hne⟩)
        rw [hz,zero_mul]
      _ ≤ ∑ _i ∈ U, 3*Real.log p := sum_le_sum fun i hi =>
        mul_le_mul (hb i (mem_filter.mp hi).1) (hmax i (mem_filter.mp hi).1) (Real.log_natCast_nonneg _) (by norm_num)
      _ = _ := by simp
  have hc : (F.card:ℝ) ≤ 6*U.card := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  exact_mod_cast hc

theorem sparse_exceeds_cap : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30, a.val.Coprime 30 →
    ∀ h : ℕ → ℝ, matched (cls (central n) a) (deg n) h →
    ((cls (central n) a).filter fun i => h i ≠ 0).card ≤ deg n+1 → ∃ i ∈ cls (central n) a, 3 < h i := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [sample_lower,eventually_ge_atTop 93,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hs hn ht hl
  intro a ha h hm hc
  by_contra! hb
  have hu := (card_le_card (show samples n a ⊆ cls (central n) a from
    fun _ hp => (in_left ha hp).1)).trans (support_lower hn (filter_subset _ _) hm hb)
  have hv : ((samples n a).card:ℝ) ≤ 6*((deg n:ℝ)+1) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ hc)
  change 1 ≤ Real.log n at hl
  change ‖Real.log n‖ ≤ 1/32 * ‖(n:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  unfold deg at hv
  push_cast at hv
  linarith [(hs a ha).1, Nat.floor_le (by positivity : 0 ≤ (Real.log n)^(1/8:ℝ)),
    Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]

end HeckeShadow.Jacobi
