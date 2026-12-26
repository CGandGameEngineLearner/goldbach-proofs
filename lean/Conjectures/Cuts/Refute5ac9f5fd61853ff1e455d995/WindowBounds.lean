import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws

noncomputable section
open scoped Classical
open Finset
namespace BH01.Sh

variable {B : Blocks} {C H T D h : ℝ} {F I J R S : Finset ℕ} {z z' : ℕ → ℕ}

def wt (B : Blocks) (C : ℝ) (I : Finset ℕ) : ℝ :=
  C^I.card * ∏ i ∈ I, (B.y i : ℝ)^(-β)

def val (z : ℕ → ℕ) (I : Finset ℕ) : ℝ := ((∏ i ∈ I, z i : ℕ) : ℝ)

def mark (B : Blocks) (H T D h : ℝ) (I : Finset ℕ) : Prop :=
  ∃ z : ℕ → ℕ, Valid B z ∧ H ≤ val z I ∧ D ≤ val z I ∧ val z I ≤ (1+h)*D ∧
    (val z I ≤ T ∨ I.card = 1)

abbrev hit (z z' : ℕ → ℕ) (D h : ℝ) (I J : Finset ℕ) : Prop :=
  D ≤ (choiceProd z z' I J : ℝ) ∧ (choiceProd z z' I J : ℝ) ≤ (1+h)*D

theorem wt_single (B : Blocks) (C : ℝ) (i : ℕ) :
    wt B C {i} = C*(B.y i : ℝ)^(-β) := by simp [wt]

theorem wt_nn (B : Blocks) (hC : 0 ≤ C) (I : Finset ℕ) : 0 ≤ wt B C I := by
  unfold wt
  positivity

theorem wt_double (B : Blocks) (C : ℝ) (I : Finset ℕ) :
    wt B (2*C) I = (I.powerset.card : ℝ) * wt B C I := by
  rw [wt, wt, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc]

theorem wt_union (B : Blocks) (C : ℝ) (hu : Disjoint S R) :
    wt B C (S ∪ R) = wt B C S * wt B C R := by
  rw [wt, wt, wt, card_union_of_disjoint hu, pow_add, prod_union hu]
  ring

theorem val_pos (hz : Valid B z) (I : Finset ℕ) : 0 < val z I := by
  apply Nat.cast_pos.mpr
  exact prod_pos fun i _ => (mem_cell.mp (hz i)).2.pos

theorem val_union (z : ℕ → ℕ) (hu : Disjoint S R) :
    val z (S ∪ R) = val z S * val z R := by
  simp only [val, prod_union hu, Nat.cast_mul]

theorem choose_pos (hz : Valid B z) (hz' : Valid B z') (I J : Finset ℕ) :
    0 < (choiceProd z z' I J : ℝ) := by
  apply val_pos (B := B) (z := fun i => if i ∈ J then z i else z' i)
  intro i
  dsimp only
  split <;> [exact hz i; exact hz' i]

/- A selected product first crosses H either at one large prime or with
a subproduct at most H squared. -/
private theorem extract_part (z : ℕ → ℕ) (h1 : 1 ≤ T) (h2 : H*H ≤ T)
    (hI : H ≤ val z I) :
    ∃ S ⊆ I, H ≤ val z S ∧ (val z S ≤ T ∨ S.card = 1) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hI,Or.inl (by simpa [val] using h1)⟩
  | @insert i I hi ih =>
    by_cases hp : H ≤ (z i : ℝ)
    · exact ⟨{i}, singleton_subset_iff.mpr (mem_insert_self _ _), by simpa [val] using hp,
        Or.inr (card_singleton _)⟩
    by_cases hq : H ≤ val z I
    · obtain ⟨S,hS,hS',hS''⟩ := ih hq
      exact ⟨S,hS.trans (subset_insert _ _),hS',hS''⟩
    refine ⟨insert i I,Subset.rfl,hI,Or.inl ?_⟩
    rw [show val z (insert i I) = (z i : ℝ)*val z I by simp [val, prod_insert hi]]
    exact (mul_le_mul (le_of_not_ge hp) (le_of_not_ge hq)
      (show 0 ≤ val z I by unfold val; positivity)
      ((Nat.cast_nonneg _).trans (le_of_not_ge hp))).trans h2

private theorem extract_hit (hz : Valid B z) (hz' : Valid B z')
    (h1 : 1 ≤ T) (h2 : H*H ≤ T) (hD : H ≤ D) (hIF : I ⊆ F) (hhit : hit z z' D h I J) :
    ∃ R ∈ F.powerset, ∃ J₀ ∈ R.powerset, ∃ S ∈ F.powerset,
      I = S ∪ R ∧ Disjoint S R ∧
        mark B H T (D / (choiceProd z z' R J₀ : ℝ)) h S := by
  let a := fun i => if i ∈ J then z i else z' i
  have ha : Valid B a := by
    intro i
    unfold a
    split <;> [exact hz i; exact hz' i]
  have hval : D ≤ val a I ∧ val a I ≤ (1+h)*D := hhit
  obtain ⟨S,hS,hH,hsmall⟩ := extract_part a h1 h2 (hD.trans hval.1)
  let R := I \ S
  have hR : R ⊆ I := sdiff_subset
  have hdis : Disjoint S R := disjoint_sdiff
  have hu : I = S ∪ R := (union_sdiff_of_subset hS).symm
  refine ⟨R,mem_powerset.mpr (hR.trans hIF),J ∩ R,mem_powerset.mpr inter_subset_right,
    S,mem_powerset.mpr (hS.trans hIF), hu, hdis, a, ha, hH, ?_, ?_, hsmall⟩
  all_goals
    have he : (choiceProd z z' R (J ∩ R) : ℝ) = val a R := by
      unfold choiceProd val
      congr 1
      exact prod_congr rfl fun i hi => by simp [a,hi]
    rw [he]
    rw [hu, val_union a hdis] at hval
  · exact (div_le_iff₀ (val_pos ha R)).mpr hval.1
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ (val_pos ha R)).mpr hval.2

/- Charge the remainder and both possible choices there.  Only the
extracted part is restricted to the moving window. -/
theorem shift_convolution (hC : 0 ≤ C) (hz : Valid B z) (hz' : Valid B z')
    (h1 : 1 ≤ T) (h2 : H*H ≤ T) (hD : H ≤ D) (hd : 0 < D)
    {K : ℝ} (hk : ∀ d : ℝ, 0 < d →
      (∑ S ∈ F.powerset, if mark B H T d h S then wt B (2*C) S else 0) ≤ K) :
    (∑ I ∈ F.powerset, wt B C I *
      ∑ J ∈ I.powerset, if hit z z' D h I J then (1:ℝ) else 0) ≤
      (∑ R ∈ F.powerset, wt B (2*(2*C)) R) * K := by
  let a (R J S : Finset ℕ) := if mark B H T (D / (choiceProd z z' R J : ℝ)) h S
    then wt B (2*C) S else 0
  let f (I R J S : Finset ℕ) := if I = S ∪ R then wt B (2*C) R * a R J S else 0
  have hcc : 0 ≤ 2*C := by positivity
  have ha (R J S : Finset ℕ) : 0 ≤ a R J S := by
    unfold a
    split <;> [exact wt_nn B hcc S; exact le_rfl]
  have hf (I R J S : Finset ℕ) : 0 ≤ f I R J S := by
    unfold f
    split <;> [exact mul_nonneg (wt_nn B hcc R) (ha R J S); exact le_rfl]
  refine le_trans (b := ∑ I ∈ F.powerset, ∑ R ∈ F.powerset,
    ∑ J ∈ R.powerset, ∑ S ∈ F.powerset, f I R J S) ?_ ?_
  · refine sum_le_sum fun I hi => ?_
    by_cases hm : ∃ J ∈ I.powerset, hit z z' D h I J
    · obtain ⟨J,_,hj⟩ := hm
      obtain ⟨R,hr,J₀,hj₀,S,hs,hu,hdis,hmark⟩ :=
        extract_hit hz hz' h1 h2 hD (mem_powerset.mp hi) hj
      have hc : (∑ J ∈ I.powerset, if hit z z' D h I J then (1:ℝ) else 0) ≤
          I.powerset.card := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _
      refine (mul_le_mul_of_nonneg_left hc (wt_nn B hC I)).trans ?_
      rw [mul_comm, ← wt_double]
      apply le_trans _ (single_le_sum
        (fun R _ => sum_nonneg fun J _ => sum_nonneg fun S _ => hf I R J S) hr)
      apply le_trans _ (single_le_sum (fun J _ => sum_nonneg fun S _ => hf I R J S) hj₀)
      apply le_trans _ (single_le_sum (fun S _ => hf I R J₀ S) hs)
      rw [show f I R J₀ S = wt B (2*C) R * wt B (2*C) S from
        by simp only [f, a, ite_eq_left hu, ite_eq_left hmark]]
      rw [hu, wt_union B _ hdis, mul_comm]
    · have hzero : (∑ J ∈ I.powerset, if hit z z' D h I J then (1:ℝ) else 0) = 0 :=
        sum_eq_zero (fun J hJ => ite_eq_right (fun h => hm ⟨J,hJ,h⟩))
      rw [hzero,mul_zero]
      exact sum_nonneg fun R _ => sum_nonneg fun J _ => sum_nonneg fun S _ => hf I R J S
  · rw [sum_comm, sum_mul]
    refine sum_le_sum fun R hr => ?_
    rw [sum_comm, wt_double, mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun J hj => ?_
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hk _ (div_pos hd (choose_pos hz hz' R J))) (wt_nn B hcc R))
    rw [mul_sum]
    refine sum_le_sum fun S hs => ?_
    have hu := mem_powerset.mpr (union_subset (mem_powerset.mp hs) (mem_powerset.mp hr))
    simp [f, hu, a]

end BH01.Sh

end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01.Sh

variable {B : Blocks} {C H T D h : ℝ} {F I R S : Finset ℕ} {z z' : ℕ → ℕ}

private theorem val_prod (z : ℕ → ℕ) (I : Finset ℕ) (a : ℝ) :
    ∏ i ∈ I, (z i : ℝ)^a = (val z I)^a := by
  induction I using Finset.induction_on with
  | empty => simp [val]
  | @insert i I hi ih =>
    rw [prod_insert hi, ih, val, val, prod_insert hi, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]

private theorem support_val (hz : Valid B z) (I : Finset ℕ) :
    (∏ i ∈ I, z i).primeFactors = I.image z := by
  have he : ∏ p ∈ I.image z, p = ∏ i ∈ I, z i :=
    prod_image (f := fun p : ℕ => p) (valid_strictMono hz).injective.injOn
  rw [← he]
  refine Nat.primeFactors_prod ?_
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (mem_cell.mp (hz i)).2

private theorem val_sub (hz : Valid B z) (hz' : Valid B z')
    (he : val z I = val z' S) : I ⊆ S := by
  have h : (∏ i ∈ I, z i) = ∏ i ∈ S, z' i := Nat.cast_injective (R := ℝ) he
  have h' : I.image z = S.image z' := by
    rw [← support_val hz, ← support_val hz', h]
  intro i hi
  obtain ⟨j,hj,hji⟩ := mem_image.mp (h' ▸ mem_image_of_mem z hi : z i ∈ S.image z')
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (cell_disjoint B hn) (hz i) (hji ▸ hz' j)
  exact hij.symm ▸ hj

private theorem two_rpow {a x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≤ 2*x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    x^(-a) ≤ 2 * y^(-a) := by
  calc
    _ = (2:ℝ)^a * (2*x)^(-a) := by
      rw [Real.mul_rpow (by norm_num) hx.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2), add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha')
      (Real.rpow_le_rpow_of_nonpos hy hxy (neg_nonpos.mpr ha)) (by positivity) (by norm_num)

private theorem wt_saving (B : Blocks) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (z : ℕ → ℕ), Valid B z → ∀ S : Finset ℕ,
      wt B C S ≤ K * (val z S)^(-(β/2)) := by
  let g := fun i => 2*C*(B.y i : ℝ)^(-(β/2))
  have hg : Tendsto g atTop (𝓝 0) := by
    have ht : Tendsto (fun i => (B.y i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp B.mono.tendsto_atTop
    have ht' := (tendsto_rpow_neg_atTop (by norm_num [β] : 0 < β/2)).comp ht
    simpa [g, Function.comp_def] using ht'.const_mul (2*C)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hg.eventually (ge_mem_nhds zero_lt_one))
  let K := ∏ i ∈ range N, max 1 (g i)
  refine ⟨K, one_le_prod₀ (fun i _ => le_max_left 1 (g i)), fun z hz S => ?_⟩
  have hprod : (∏ i ∈ S, g i) ≤ K := by
    calc
      _ ≤ ∏ i ∈ S ∩ range N, g i := by
        refine prod_le_prod_of_subset_of_le_one₀ inter_subset_left
          (fun i _ => by unfold g; positivity) fun i hi hn => ?_
        exact hN i (le_of_not_gt fun h => hn (mem_inter.mpr ⟨hi,mem_range.mpr h⟩))
      _ ≤ ∏ i ∈ S ∩ range N, max 1 (g i) := prod_le_prod₀
        (fun i _ => by unfold g; positivity) (fun i _ => le_max_right _ _)
      _ ≤ K := prod_le_prod_of_subset_of_one_le₀ inter_subset_right
        (fun i _ => zero_le_one.trans (le_max_left _ _)) (fun i _ _ => le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprod (by unfold val; positivity :
    0 ≤ (val z S)^(-(β/2))))
  rw [← val_prod, ← prod_mul_distrib, wt, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hp : 0 < (z i : ℝ) := by exact_mod_cast (mem_cell.mp (hz i)).2.pos
  have hp' : (z i : ℝ) ≤ 2 * B.y i :=
    le_trans (by exact_mod_cast (mem_cell.mp (hz i)).1.2.le) (B.ratio i)
  have hv := two_rpow (cell_pos B i) hp hp' (by norm_num [β] : 0 ≤ β/2) (by norm_num [β])
  calc
    _ = C * (B.y i : ℝ)^(-(β/2)) * (B.y i : ℝ)^(-(β/2)) := by
      rw [mul_assoc, ← Real.rpow_add (cell_pos B i), show -(β/2) + -(β/2) = -β by ring]
    _ ≤ C * (B.y i : ℝ)^(-(β/2)) * (2 * (z i : ℝ)^(-(β/2))) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by unfold g; ring

theorem short_sum (hH : 0 < H) (hD : 0 < D) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hs : ∀ i ∈ S, ∃ p ∈ cell B i,
      H ≤ (p : ℝ) ∧ D ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1+h)*D) :
    (∑ i ∈ S, (B.y i : ℝ)^(-β)) ≤ 8*H^(-β) + 2*h := by
  by_cases hne : S.Nonempty
  · have hd : 1 ≤ D := by
      obtain ⟨i,hi⟩ := hne
      obtain ⟨p,hp,_,_,hp'⟩ := hs i hi
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).2.two_le
      nlinarith only [hp2,hp',hh',hD]
    have hcard : (S.card:ℝ) ≤ 4+h*D^β := by
      refine cell_short_bound B S hd hh fun i hi => ?_
      obtain ⟨p,hp,_,hpd,hp'⟩ := hs i hi
      exact ⟨hpd.trans (by exact_mod_cast (mem_cell.mp hp).1.2.le),
        le_trans (by exact_mod_cast (mem_cell.mp hp).1.1) hp'⟩
    let M := max H D
    have hM := hH.trans_le (le_max_left H D)
    have h1 : M^(-β) ≤ H^(-β) :=
      Real.rpow_le_rpow_of_nonpos hH (le_max_left _ _) (by norm_num [β])
    have h2 : D^β*M^(-β) ≤ 1 := by
      calc
        _ ≤ D^β*D^(-β) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hD (le_max_right _ _) (by norm_num [β])) (by positivity)
        _ = 1 := by rw [← Real.rpow_add hD, add_neg_cancel, Real.rpow_zero]
    calc
      _ ≤ ∑ _i ∈ S, 2*M^(-β) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨p,hp,hph,hpd,_⟩ := hs i hi
        have hMp : M ≤ (p:ℝ) := max_le hph hpd
        exact two_rpow (cell_pos B i) hM (hMp.trans
          (le_trans (by exact_mod_cast (mem_cell.mp hp).1.2.le) (B.ratio i)))
          (by norm_num [β]) (by norm_num [β])
      _ = (S.card : ℝ) * (2*M^(-β)) := by simp
      _ ≤ (4+h*D^β)*(2*M^(-β)) :=
        mul_le_mul_of_nonneg_right hcard (by unfold M; positivity)
      _ ≤ _ := by nlinarith only [h1, mul_le_mul_of_nonneg_left h2 hh]
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity

private def small (B : Blocks) (H T D h : ℝ) (I : Finset ℕ) : Prop :=
  ∃ z : ℕ → ℕ, Valid B z ∧ H ≤ val z I ∧ D ≤ val z I ∧ val z I ≤ (1+h)*D ∧ val z I ≤ T

private theorem val_le_of_lt (h : val z I < val z' R + 1) : val z I ≤ val z' R := by
  unfold val at *
  have h' : (∏ i ∈ I, z i) < (∏ i ∈ R, z' i) + 1 := by exact_mod_cast h
  exact_mod_cast Nat.le_of_lt_succ h'

private theorem small_card (B : Blocks) (F : Finset ℕ) (hh : 0 ≤ h) (ht : h*T < 1) :
    (F.powerset.filter (small B H T D h)).card ≤ 1 := by
  refine card_le_one.mpr fun I hI R hR => ?_
  obtain ⟨z,hz,_,hi,hi',hit⟩ := (mem_filter.mp hI).2
  obtain ⟨z',hz',_,hr,hr',_⟩ := (mem_filter.mp hR).2
  have hn : h*D < 1 := (mul_le_mul_of_nonneg_left (hi.trans hit) hh).trans_lt ht
  have he : val z I = val z' R := le_antisymm
    (val_le_of_lt (by linarith only [hn,hr,hi']))
    (val_le_of_lt (by linarith only [hn,hi,hr']))
  exact Subset.antisymm (val_sub hz hz' he) (val_sub hz' hz he.symm)

theorem mark_bound (B : Blocks) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ F : Finset ℕ, ∀ H T D h : ℝ,
      0 < H → 0 < D → 0 ≤ h → h ≤ 1/2 → h*T < 1 →
      (∑ S ∈ F.powerset, if mark B H T D h S then wt B C S else 0) ≤
        K*H^(-(β/2)) + C*(8*H^(-β)+2*h) := by
  obtain ⟨K,hK,hwt⟩ := wt_saving B hC
  refine ⟨K,hK,fun F H T D h hH hD hh hh' ht => ?_⟩
  let A := F.powerset.filter (small B H T D h)
  let b := F.filter fun i => ∃ p ∈ cell B i,
    H ≤ (p : ℝ) ∧ D ≤ (p : ℝ) ∧ (p : ℝ) ≤ (1+h)*D
  let U := b.image (fun i => ({i} : Finset ℕ))
  have hsm : (∑ S ∈ A, wt B C S) ≤ K*H^(-(β/2)) := by
    calc
      _ ≤ ∑ _S ∈ A, K*H^(-(β/2)) := by
        apply sum_le_sum
        intro S hS
        obtain ⟨z,hz,hz',_⟩ := (mem_filter.mp hS).2
        exact (hwt z hz S).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hH hz' (by norm_num [β])) (zero_le_one.trans hK))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hK) (by positivity))
          (by exact_mod_cast small_card (H := H) (D := D) B F hh ht)
  have hlg : (∑ S ∈ U, wt B C S) ≤ C*(8*H^(-β)+2*h) := by
    have hs := short_sum (B := B) (S := b) hH hD hh hh' (fun i hi => (mem_filter.mp hi).2)
    unfold U
    rw [sum_image]
    · simp only [wt_single, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hs hC
    · intro i hi j hj he
      simpa using he
  have hsub : F.powerset.filter (mark B H T D h) ⊆ A ∪ U := by
    intro S hs
    obtain ⟨hSF,z,hz,hzH,hzd,hzd',hpart⟩ := mem_filter.mp hs
    rw [mem_union]
    rcases hpart with hpart | hpart
    · exact Or.inl (mem_filter.mpr ⟨hSF,z,hz,hzH,hzd,hzd',hpart⟩)
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hpart
      simp only [val,prod_singleton] at hzH hzd hzd'
      exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨singleton_subset_iff.mp (mem_powerset.mp hSF),z i,hz i,hzH,hzd,hzd'⟩,rfl⟩)
  rw [← sum_filter]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => wt_nn B hC I))
  have hi : 0 ≤ ∑ S ∈ A ∩ U, wt B C S := sum_nonneg (fun S _ => wt_nn B hC S)
  apply le_trans (le_add_of_nonneg_right hi)
  rw [sum_union_inter]
  exact add_le_add hsm hlg

end BH01.Sh

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private theorem shift_logs {A ε : ℝ} (ha : 0 < A) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Y : ℝ, 2 ≤ Y →
      Real.exp (A*(1 + Real.log (Real.log (2+Y)))) ≤ K * Y^ε := by
  let r := ε / A
  have hr : 0 < r := div_pos he ha
  let c := ε * Real.log 2 - A * Real.log r
  refine ⟨Real.exp |c|,Real.one_le_exp (abs_nonneg _),fun Y hY => ?_⟩
  have hy : 0 < Y := by linarith
  have hl : 0 < Real.log (2+Y) := Real.log_pos (by linarith)
  have h := Real.log_le_sub_one_of_pos (mul_pos hr hl)
  rw [Real.log_mul hr.ne' hl.ne'] at h
  have hl' := Real.log_le_log (by linarith : 0 < 2+Y) (by linarith : 2+Y ≤ 2*Y)
  rw [Real.log_mul (by norm_num) hy.ne'] at hl'
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have har : A*r = ε := mul_div_cancel₀ ε ha.ne'
  have hA := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub, ← mul_assoc, har] at hA
  have hh := le_abs_self c
  unfold c at hh
  linarith only [hA,hh,mul_le_mul_of_nonneg_left hl' he.le]

theorem shift_all (B : Blocks) {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (F : Finset ℕ), 2 ≤ Y →
      (∀ i ∈ F, (B.y i : ℝ) ≤ 2*Y) →
      (∑ I ∈ F.powerset, C^I.card * ∏ i ∈ I, (B.y i : ℝ)^(-β)) ≤ K * Y^ε := by
  have hc := zero_lt_one.trans_le hC
  obtain ⟨A,ha,harm⟩ := cell_harmonic
  obtain ⟨K,hK,hlog⟩ := shift_logs (mul_pos hc ha) he
  refine ⟨K,hK,fun Y F hY hF => ?_⟩
  calc
    _ = ∏ i ∈ F, (1 + C * (B.y i : ℝ)^(-β)) := by
      rw [prod_one_add]
      simp only [prod_mul_distrib, prod_const]
    _ ≤ ∏ i ∈ F, Real.exp (C * (B.y i : ℝ)^(-β)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp ((C*A)*(1 + Real.log (Real.log (2+Y)))) := by
      rw [← Real.exp_sum, ← mul_sum, mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (harm B F Y (by linarith) hF) hc.le)
    _ ≤ _ := hlog Y hY

private theorem shift_scales {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/2) :
    let H := (1/2:ℝ)*h^(-(1/4:ℝ))
    let T := h^(-(1/2:ℝ))
    1 ≤ T ∧ H*H ≤ T ∧ H ≤ (1/2:ℝ)*T ∧ h*T < 1 ∧
      H^(-(β/2)) ≤ 2*h^(β/8) ∧ H^(-β) ≤ 2*h^(β/8) ∧ h ≤ h^(β/8) := by
  intro H T
  have hu : h < 1 := by linarith
  have hs (a : ℝ) (ha : a ≤ 1) (hb : β/8 ≤ a/4) : H^(-a) ≤ 2*h^(β/8) := by
    unfold H
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hh.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge hh hu.le
      (by linarith only [hb])) (by positivity) (by norm_num)
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hu.le (by norm_num),
    ?_, ?_, ?_, hs _ (by norm_num [β]) (by norm_num [β]), hs _ (by norm_num [β])
      (by norm_num [β]), Real.self_le_rpow_of_le_one hh.le hu.le (by norm_num [β])⟩
  · unfold H T
    rw [mul_mul_mul_comm, ← Real.rpow_add hh, show -(1/4:ℝ) + -(1/4) = -(1/2) by norm_num]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hu.le (by norm_num)) (by norm_num)
  · unfold T
    rw [← Real.rpow_one h, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    exact Real.rpow_lt_one hh.le hu (by norm_num)

theorem shift_short (B : Blocks) {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Y : ℝ) (F : Finset ℕ), 2 ≤ Y →
      (∀ i ∈ F, (B.y i : ℝ) ≤ 2*Y) →
      ∀ (z z' : ℕ → ℕ), Valid B z → Valid B z' →
      ∀ h V : ℝ, 0 < h → h ≤ 1/2 → (1/2:ℝ)*h^(-(1/2:ℝ)) ≤ V →
      (∑ I ∈ F.powerset, C^I.card * (∏ i ∈ I, (B.y i : ℝ)^(-β)) *
        ∑ J ∈ I.powerset,
          if V ≤ (choiceProd z z' I J : ℝ) ∧ (choiceProd z z' I J : ℝ) ≤ (1+h)*V
          then (1:ℝ) else 0) ≤ K * Y^ε * h^(β/8) := by
  have hc := zero_le_one.trans hC
  obtain ⟨K,hK,hall⟩ := shift_all B (by linarith : 1 ≤ 2*(2*C)) he
  obtain ⟨A,hA,hm⟩ := Sh.mark_bound B (by positivity : 0 ≤ 2*C)
  refine ⟨K*(2*A+36*C),one_le_mul_of_one_le_of_one_le hK (by linarith),?_⟩
  intro Y F hY hF z z' hz hz' h V hh hh' hV
  let H := (1/2:ℝ)*h^(-(1/4:ℝ))
  let T := h^(-(1/2:ℝ))
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := shift_scales hh hh'
  have hlocal (D : ℝ) (hD : 0 < D) :
      (∑ S ∈ F.powerset, if Sh.mark B H T D h S then Sh.wt B (2*C) S else 0)
        ≤ (2*A+36*C)*h^(β/8) := by
    apply (hm F H T D h hH hD hh.le hh' h4).trans
    nlinarith only [mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hA),
      mul_le_mul_of_nonneg_left h6 hc, mul_le_mul_of_nonneg_left h7 hc]
  have hs := Sh.shift_convolution hc hz hz' h1 h2 (h3.trans hV)
    (hH.trans_le (h3.trans hV)) hlocal
  have hnn : 0 ≤ (2*A+36*C)*h^(β/8) := by
    have := zero_le_one.trans hA
    positivity
  have hb := (mul_le_mul_of_nonneg_right (hall Y F hY hF) hnn)
  have hu : K * Y^ε * ((2*A+36*C)*h^(β/8)) = K*(2*A+36*C)*Y^ε*h^(β/8) := by ring
  exact hs.trans (hb.trans_eq hu)

theorem shift_cell (B : Blocks) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y V h : ℝ, 2 ≤ Y → 0 < V → 0 < h → h ≤ 1/2 →
      ∀ F : Finset ℕ, (∀ i ∈ F, Y ≤ (B.y i : ℝ) ∧ (B.y i : ℝ) < 2*Y) →
      (∑ i ∈ F, if ∃ p ∈ cell B i, V ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1+h)*V
        then (B.y i : ℝ)^(-β) else 0) ≤ C * (h + Y^(-β)) := by
  refine ⟨8,by norm_num,fun Y V h hY hV hh hh' F hF => ?_⟩
  rw [← sum_filter]
  refine le_trans (Sh.short_sum (H := Y) (by linarith) hV hh.le hh' ?_) (by linarith only [hh])
  intro i hi
  obtain ⟨hi,p,hp,hp',hp''⟩ := mem_filter.mp hi
  exact ⟨p,hp,(hF i hi).1.trans (by exact_mod_cast (mem_cell.mp hp).1.1),hp',hp''⟩

theorem shift_long (B : Blocks) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y h : ℝ, 2 ≤ Y → 0 < h → h ≤ 1/2 →
      ∀ F : Finset ℕ, (∀ i ∈ F, Y ≤ (B.y i : ℝ) ∧ (B.y i : ℝ) < 2*Y) →
      (∑ i ∈ F, if (B.y i : ℝ)*(1+h) < (B.y (i+1) : ℝ)
        then (B.y i : ℝ)^(-β) else 0) ≤ C * Y^(-β) / h := by
  refine ⟨4,by norm_num,fun Y h hY hh _ F hF => ?_⟩
  rw [← sum_filter]
  let S := F.filter fun i => (B.y i : ℝ)*(1+h) < (B.y (i+1) : ℝ)
  have hy : 0 < Y := by linarith
  have hcard : (S.card:ℝ)*h ≤ 4 := by
    by_cases hs : S.Nonempty
    · let j := S.max' hs
      have hj : (B.y j : ℝ) < 2*Y := (hF j (mem_filter.mp (S.max'_mem hs)).1).2
      apply le_of_mul_le_mul_right _ hy
      calc
        _ = ∑ _i ∈ S, h*Y := by simp [mul_assoc]
        _ ≤ ∑ i ∈ S, ((B.y (i+1):ℝ) - B.y i) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hif,hgap⟩ := mem_filter.mp hi
          linarith only [hgap,mul_le_mul_of_nonneg_left (hF i hif).1 hh.le]
        _ ≤ ∑ i ∈ range (j+1), ((B.y (i+1):ℝ) - B.y i) := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi =>
            mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))) ?_
          exact fun i _ _ => sub_nonneg.mpr (by exact_mod_cast (B.mono (Nat.lt_succ_self i)).le)
        _ = (B.y (j+1) : ℝ) - B.y 0 := sum_range_sub (fun i => (B.y i:ℝ)) _
        _ ≤ _ := by linarith only [hj,B.ratio j,cell_pos B 0]
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,zero_mul]
      norm_num
  calc
    _ ≤ ∑ _i ∈ S, Y^(-β) := sum_le_sum fun i hi =>
      Real.rpow_le_rpow_of_nonpos hy (hF i (mem_filter.mp hi).1).1 (by norm_num [β])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,le_div_iff₀ hh,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def roughFee (B : Blocks) (b h T : ℝ) (i : ℕ) : ℝ :=
  (B.y i:ℝ)^(-β) * (h^b +
    (if (B.y i:ℝ)*(1+h) < (B.y (i+1):ℝ) then 1 else 0) +
    ∑ n ∈ jumpList h, if ∃ p ∈ cell B i, T/n ≤ (p:ℝ) ∧ (p:ℝ) ≤ (1+h)*(T/n)
      then (1:ℝ) else 0)

theorem roughFee_nonneg (B : Blocks) (b h T : ℝ) (i : ℕ) (hh : 0 < h) :
    0 ≤ roughFee B b h T i := by
  unfold roughFee
  refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (by positivity) ?_) ?_)
  · split <;> norm_num
  · exact sum_nonneg fun _ _ => by split <;> norm_num

private theorem rough_band (B : Blocks) {Y : ℝ} {F : Finset ℕ} (hY : 2 ≤ Y)
    (hF : ∀ i ∈ F, Y ≤ (B.y i:ℝ) ∧ (B.y i:ℝ) < 2*Y) :
    (∑ i ∈ F, (B.y i:ℝ)^(-β)) ≤ 5 := by
  have hy : 1 ≤ Y := by linarith
  have hp := zero_lt_one.trans_le hy
  have hc : (F.card : ℝ) ≤ 4 + 1*Y^β := by
    apply cell_short_bound B F hy zero_le_one
    intro i hi
    exact ⟨(hF i hi).1.trans (by exact_mod_cast (B.mono (Nat.lt_succ_self i)).le),
      by linarith only [(hF i hi).2]⟩
  calc
    _ ≤ ∑ _i ∈ F, Y^(-β) := sum_le_sum fun i hi =>
      Real.rpow_le_rpow_of_nonpos hp (hF i hi).1 (by norm_num [β])
    _ = (F.card : ℝ)*Y^(-β) := by simp
    _ ≤ (4+1*Y^β)*Y^(-β) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [one_mul,add_mul,← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero]
      linarith only [Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num [β] : -β ≤ 0)]

theorem roughFee_sum (B : Blocks) {b : ℝ} (hb : 0 < b) (hb' : b ≤ β/32) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y T : ℝ, 2 ≤ Y → 0 < T →
      ∀ F : Finset ℕ, (∀ i ∈ F, Y ≤ (B.y i:ℝ) ∧ (B.y i:ℝ) < 2*Y) →
      (∑ i ∈ F, roughFee B b (Y^(-θ)/2) T i) ≤ C*Y^(-(θ*b)) := by
  obtain ⟨A,hA,hcell⟩ := shift_cell B
  obtain ⟨R,hR,hlong⟩ := shift_long B
  refine ⟨5+4*R+6*A,by linarith,fun Y T hY hT F hF => ?_⟩
  let h := Y^(-θ)/2
  have hy : 0 < Y := by linarith
  have ha := zero_le_one.trans hA
  have hr := zero_le_one.trans hR
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/2 := div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ Y)
      (by norm_num [θ] : -θ ≤ 0)) (by norm_num)
  have hh1 : h ≤ 1 := by linarith
  have hyh : Y^(-β) = 4*h^2 := by
    rw [show -β = -θ * (2:ℕ) by norm_num [θ,β], Real.rpow_mul_natCast hy.le]
    unfold h
    ring
  have hs : h^b ≤ Y^(-(θ*b)) := by
    rw [← neg_mul, Real.rpow_mul hy.le]
    exact Real.rpow_le_rpow hh.le (by unfold h; linarith only [Real.rpow_pos_of_pos hy (-θ)]) hb.le
  have hl : R*Y^(-β)/h ≤ 4*R*h^b := by
    rw [hyh, show R*(4*h^2)/h = 4*R*h by field_simp]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hh.le hh1
      (by unfold β at hb'; linarith)) (by positivity)
  have hj : ((jumpList h).card:ℝ) * (A*(h+Y^(-β))) ≤ 6*A*h^b := by
    have hm : h+Y^(-β) ≤ 3*h := by rw [hyh]; nlinarith only [hh, hu]
    calc
      _ ≤ (2*h^(-(1/1600:ℝ))) * (A*(3*h)) := mul_le_mul (jump_card hh)
        (mul_le_mul_of_nonneg_left hm ha) (by positivity) (by positivity)
      _ = 6*A*h^(-(1/1600:ℝ)+1) := by rw [Real.rpow_add hh,Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1
        (by unfold β at hb'; linarith)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5+4*R+6*A))
  change (∑ i ∈ F, roughFee B b h T i) ≤ _
  simp only [roughFee, mul_add, mul_sum, mul_ite, mul_one, mul_zero, sum_add_distrib]
  rw [← sum_mul, sum_comm (s := F) (t := jumpList h)]
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (rough_band B hY hF)
    (by positivity)) (by simpa only [mul_add, mul_one] using (hlong Y h hY hh hu F hF).trans hl)) ?_
  apply le_trans _ hj
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  exact hcell Y _ h hY (div_pos hT hn') hh hu F hF

end BH01

end
