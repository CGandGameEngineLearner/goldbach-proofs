import Conjectures.Goldbach.PoleLong.Partial

/-! Delete one low-influence endpoint of each residual pair. Preserving twice the
degree in the first step lets us use the entire retained support for correction. -/
noncomputable section
namespace HeckeShadow.Partial
open Finset
open scoped Classical

def row (D : ℕ) (p : ℕ) (j : Fin (D+1)) := value p ^ j.val

def sqMass (F : Finset ℕ) (f : ℕ → ℝ) := ∑ p ∈ F, Real.log p * (f p)^2

def light (F : Finset ℕ) (D r p : ℕ) : Prop :=
  ∀ L : (Fin (D+1) → ℝ) →L[ℝ] ℝ, ∀ q ∈ F,
    6 * r * |Real.log p * L (row D p)| * |L (row D q)| ≤
      sqMass F (fun i => L (row D i))

def matched (F : Finset ℕ) (d : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, k ≤ d →
    (∑ p ∈ F, h p * Real.log p * value p^k) =
      ∑ p ∈ F, Real.log p * value p^k

theorem squares {F : Finset ℕ} {D : ℕ} {h : ℕ → ℝ} (hm : matched F (2*D) h)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    (∑ p ∈ F, h p * Real.log p * (L (row D p))^2) =
      sqMass F (fun i => L (row D i)) := by
  have rep (p : ℕ) : L (row D p) = ∑ j : Fin (D+1), value p ^ j.val * L (Pi.single j 1) := by
    have eq : row D p = ∑ j : Fin (D+1), value p ^ j.val • (Pi.single j 1 : Fin (D+1) → ℝ) := by
      ext k
      simp [Pi.single_apply, row]
    rw [eq]
    simp [map_sum]
  have swap (g : ℕ → Fin (D+1) → ℝ) :
      (∑ p ∈ F, ∑ j, g p j) = ∑ j, ∑ p ∈ F, g p j := sum_comm
  unfold sqMass
  simp only [rep, pow_two, Finset.sum_mul_sum]
  simp only [mul_sum]
  simp_rw [swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have e := congrArg (fun t : ℝ => t * (L (Pi.single i 1) * L (Pi.single j 1)))
    (hm (i.val + j.val) (by omega))
  simp only [sum_mul, pow_add] at e
  convert e using 1 <;> apply sum_congr rfl <;> intros <;> ring

private theorem point_mass {F : Finset ℕ} {D r p : ℕ} {h : ℕ → ℝ}
    (hp : p ∈ F) (hl : light F D r p) (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2)
    (hm : matched F (2*D) h) (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    3 * r * (h p * |Real.log p * L (row D p)|) ≤
      ∑ i ∈ F, h i * |Real.log i * L (row D i)| := by
  obtain ⟨q,hq,hmax⟩ := F.exists_max_image (fun i => |L (row D i)|) ⟨p,hp⟩
  have h₀ (i : ℕ) : 0 ≤ h i * |Real.log i * L (row D i)| :=
    mul_nonneg (hb i).1 (abs_nonneg _)
  by_cases hz : |L (row D q)| = 0
  · have he := abs_eq_zero.mp (le_antisymm ((hmax p hp).trans_eq hz) (abs_nonneg _))
    rw [he, mul_zero, abs_zero, mul_zero, mul_zero]
    exact sum_nonneg fun i _ => h₀ i
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))
  calc
    _ ≤ 6 * r * |Real.log p * L (row D p)| * |L (row D q)| := by
      have hv := mul_le_mul_of_nonneg_left (hb p).2
        (show 0 ≤ 3 * (r:ℝ) * |Real.log p * L (row D p)| * |L (row D q)| by positivity)
      linarith
    _ ≤ _ := hl L q hq
    _ = ∑ i ∈ F, h i * Real.log i * (L (row D i))^2 := (squares hm L).symm
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmax i hi) (h₀ i))
      simp only [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg i), mul_assoc,
        ← pow_two, sq_abs, le_refl]

private theorem deletion_budget {F Z : Finset ℕ} {D r : ℕ} {h : ℕ → ℝ}
    (hr : 0 < r) (hz : Z.card ≤ r) (hl : ∀ p ∈ F ∩ Z, light F D r p)
    (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2) (hm : matched F (2*D) h)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    2 * (∑ p ∈ F ∩ Z, h p * |Real.log p * L (row D p)|) ≤
      ∑ p ∈ F \ Z, h p * |Real.log p * L (row D p)| := by
  let g (i : ℕ) := h i * |Real.log i * L (row D i)|
  have hn : 0 ≤ ∑ p ∈ F, g p := sum_nonneg fun i _ => mul_nonneg (hb i).1 (abs_nonneg _)
  have hs : 3 * (r:ℝ) * (∑ p ∈ F ∩ Z, g p) ≤ (r:ℝ) * ∑ p ∈ F, g p := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ F ∩ Z, ∑ i ∈ F, g i := sum_le_sum fun p hp =>
        point_mass (mem_inter.mp hp).1 (hl p hp) hb hm L
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right |>.trans hz)) hn
  change 2 * (∑ p ∈ F ∩ Z, g p) ≤ ∑ p ∈ F \ Z, g p
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  rw [← sum_inter_add_sum_sdiff F Z g] at hs
  linarith

theorem repair_light {F Z : Finset ℕ} {D r : ℕ} {h : ℕ → ℝ}
    (hr : 0 < r) (hz : Z.card ≤ r) (hl : ∀ p ∈ F ∩ Z, light F D r p)
    (hb : ∀ i, 0 ≤ h i ∧ h i ≤ 2) (hm : matched F (2*D) h) :
    ∃ g : ℕ → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 3) ∧ (∀ i, h i = 0 → g i = 0) ∧
      (∀ i ∈ Z, g i = 0) ∧ matched F D g := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (Fin (D+1) → ℝ) :=
    { toFun := fun b => ∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p
      map_add' := by intro x y; simp [add_mul, add_smul, sum_add_distrib]
      map_smul' := by intro t x; simp [mul_assoc, smul_sum, mul_smul] }
  have hc : Continuous T := by
    change Continuous (fun b : ℕ → ℝ => ∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p)
    fun_prop
  let K := Set.Icc (fun _ : ℕ => (-1:ℝ)) (fun _ => (1:ℝ))
  let y := (2:ℝ) • ∑ p ∈ F ∩ Z, (h p * Real.log p) • row D p
  have hy : y ∈ T '' K := by
    by_contra hn
    obtain ⟨L,u,hu,hu'⟩ := geometric_hahn_banach_closed_point
      ((convex_Icc (𝕜 := ℝ) _ _).linear_image T) (isCompact_Icc.image hc).isClosed hn
    let b := fun p : ℕ => if 0 ≤ Real.log p * L (row D p) then (1:ℝ) else -1
    have hb' : b ∈ K := by
      constructor <;> intro p <;> simp only [b] <;> split <;> norm_num
    have hle : L y ≤ L (T b) := by
      calc
        L y ≤ 2 * ∑ p ∈ F ∩ Z, h p * |Real.log p * L (row D p)| := by
          simp only [y,map_smul,map_sum,smul_eq_mul]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro p _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (hb p).1
        _ ≤ _ := deletion_budget hr hz hl hb hm L
        _ = L (T b) := by
          change _ = L (∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p)
          rw [map_sum]
          apply sum_congr rfl
          intro p _
          rw [map_smul,smul_eq_mul]
          unfold b
          split
          · rw [abs_of_nonneg (by assumption)]; ring
          · rw [abs_of_neg (by linarith)]; ring
    exact (not_lt_of_ge hle) ((hu _ ⟨b,hb',rfl⟩).trans hu')
  obtain ⟨b,hb',he⟩ := hy
  let g (p : ℕ) := if p ∈ Z then 0 else h p + b p * h p / 2
  refine ⟨g,?_,fun i hi => by simp [g,hi],fun i hi => by simp [g,hi],?_⟩
  · intro i
    have hlb : -1 ≤ b i := hb'.1 i
    have hub : b i ≤ 1 := hb'.2 i
    have low := mul_le_mul_of_nonneg_right hlb (hb i).1
    have high := mul_le_mul_of_nonneg_right hub (hb i).1
    unfold g
    split <;> constructor <;> linarith [(hb i).1,(hb i).2]
  · intro k hk
    have heq := congrFun he ⟨k,Nat.lt_succ_of_le hk⟩
    change (∑ p ∈ F \ Z, (b p * h p * Real.log p) • row D p) _ = _ at heq
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row] at heq
    rw [← hm k (by omega), ← sum_inter_add_sum_sdiff F Z, ← sum_inter_add_sum_sdiff F Z
      (fun p => h p * Real.log p * value p^k)]
    have hzero : (∑ p ∈ F ∩ Z, g p * Real.log p * value p^k) = 0 :=
      sum_eq_zero fun p hp => by simp [g,(mem_inter.mp hp).2]
    have hrest : (∑ p ∈ F \ Z, g p * Real.log p * value p^k) =
        (∑ p ∈ F \ Z, h p * Real.log p * value p^k) +
        (∑ p ∈ F \ Z, b p * h p * Real.log p * value p^k) / 2 := by
      rw [sum_div, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [show g p = h p + b p * h p / 2 from ite_eq_right (mem_sdiff.mp hp).2]
      ring
    linarith

def tag (p : ℕ) : Fin 30 := ⟨p % 30, Nat.mod_lt _ (by decide)⟩

def canDrop (n p : ℕ) : Prop :=
  light (cls (central n) (tag p)) (deg n) (8*(2*deg n+1)) p

/-- Every reflected edge (including a loop) has an endpoint of low influence. -/
def edgeTest (n : ℕ) : Prop :=
  ∀ p ∈ central n, n-p ∈ central n → canDrop n p ∨ canDrop n (n-p)

theorem goal_of_edgeTest {n : ℕ} (hn : 93 ≤ n) (ht : edgeTest n) : GoalAt n := by
  let r := 8*(2*deg n+1)
  have hr : 0 < r := by unfold r; omega
  obtain ⟨h,hb,hs,_,_,hc,hm⟩ :=
    partial_shadow n (2*deg n) hn (fun p => Real.log p) value
  let pick (p : ℕ) := if canDrop n p then p else n-p
  let Z := (leftover n h).image pick
  have hz : Z.card ≤ r := card_image_le.trans (hc.trans (allowance_le _ _))
  have hsmall (p : ℕ) (hp : p ∈ Z) : canDrop n p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hip,_,hne⟩ := mem_filter.mp hi
    have hq : n-i ∈ central n := by
      by_contra hu
      exact hne (mul_eq_zero_of_right _ (hs _ hu))
    unfold pick
    split
    · assumption
    · exact (ht i hip hq).resolve_left (by assumption)
  have hall (a : Fin 30) (p : ℕ) (hp : p ∈ cls (central n) a ∩ Z) :
      light (cls (central n) a) (deg n) r p := by
    obtain ⟨hpa,hpz⟩ := mem_inter.mp hp
    have ha : tag p = a := Fin.ext (mem_filter.mp hpa).2
    have hlight := hsmall p hpz
    unfold canDrop at hlight
    rw [ha] at hlight
    exact hlight
  choose g hg hsub hdel hmatch using fun a => repair_light hr hz (hall a) hb (hm a)
  let H (p : ℕ) := g (tag p) p
  have support (p : ℕ) (hp : p ∉ central n) : H p = 0 := hsub _ p (hs p hp)
  have ordered (p : ℕ) (hp : p ∈ central n) (hle : p ≤ n-p) :
      H p * H (n-p) = 0 := by
    by_cases hzero : h p * h (n-p) = 0
    · rcases mul_eq_zero.mp hzero with hv|hv
      · exact mul_eq_zero_of_left (hsub _ _ hv) _
      · exact mul_eq_zero_of_right _ (hsub _ _ hv)
    have hz' : pick p ∈ Z := mem_image_of_mem pick (mem_filter.mpr ⟨hp,hle,hzero⟩)
    unfold pick at hz'
    split at hz'
    · exact mul_eq_zero_of_left (hdel _ _ hz') _
    · exact mul_eq_zero_of_right _ (hdel _ _ hz')
  refine ⟨H,fun p => hg _ p,support,?_,?_⟩
  · intro p hp
    by_cases hq : n-p ∈ central n
    · rcases le_total p (n-p) with hle|hle
      · exact ordered p hp hle
      have hpn := (mem_Icc.mp (mem_filter.mp hp).1).2
      have eq : n-(n-p) = p := by omega
      have hprod := ordered (n-p) hq (by omega)
      rw [eq,mul_comm] at hprod
      exact hprod
    · rw [support _ hq,mul_zero]
  · intro a k hk
    refine Eq.trans (sum_congr rfl ?_) (hmatch a k hk)
    intro p hp
    have ha : tag p = a := Fin.ext (mem_filter.mp hp).2
    simp only [H,ha]

theorem failure_heavy_pair {n : ℕ} (hn : 93 ≤ n) (hf : ¬ GoalAt n) :
    ∃ p ∈ central n, n-p ∈ central n ∧ ¬ canDrop n p ∧ ¬ canDrop n (n-p) := by
  have he : ¬ edgeTest n := fun h => hf (goal_of_edgeTest hn h)
  unfold edgeTest at he
  push Not at he
  exact he

end HeckeShadow.Partial
