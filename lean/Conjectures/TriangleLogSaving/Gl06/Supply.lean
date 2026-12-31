import Conjectures.TriangleLogSaving.Gl06.Harvest
import Conjectures.TriangleLogSaving.Gl06.Ready

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

-- Maximal separation adapts our verified GR05 Thin.
private theorem thinExtend (D : Finset ℤ) (hd : D.card ≤ 10)
    (S A : Finset ℕ) (ha : A ⊆ S) (hs : spaced A D) :
    ∃ B ⊆ S, A ⊆ B ∧ spaced B D ∧ S.card ≤ 101*B.card := by
  let F := S.powerset.filter fun B => A ⊆ B ∧ spaced B D
  have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.rfl,hs⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image F card ⟨A,hA⟩
  obtain ⟨hb,hab,hsep⟩ := mem_filter.mp hB
  have hbs := mem_powerset.mp hb
  refine ⟨B,hbs,hab,hsep,?_⟩
  let g := fun t : ℕ × (ℤ × ℤ) => ((t.1:ℤ)+t.2.2-t.2.1).toNat
  let W := B ×ˢ (D ×ˢ D)
  have hc : S ⊆ B ∪ W.image g := by
    intro x hx
    by_contra h
    have hxB : x ∉ B := fun h' => h (mem_union_left _ h')
    have he (y : ℕ) (hy : y ∈ B) (a : ℤ) (ha : a ∈ D) (b : ℤ) (hb : b ∈ D)
        (e : (x:ℤ)+a = y+b) : False := by
      apply h
      apply mem_union_right
      refine mem_image.mpr ⟨(y,a,b),mem_product.mpr ⟨hy,mem_product.mpr ⟨ha,hb⟩⟩,?_⟩
      change ((y:ℤ)+b-a).toNat = x
      rw [← e,add_sub_cancel_right,Int.toNat_natCast]
    have hi : spaced (insert x B) D := by
      intro y hy z hz a ha b hb e
      rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
      · rfl
      · exact (he z hz' a ha b hb e).elim
      · exact (he y hy' b hb a ha e.symm).elim
      · exact hsep y hy' z hz' a ha b hb e
    have h' := hmax (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hbs),
      hab.trans (subset_insert _ _),hi⟩)
    rw [card_insert_of_notMem hxB] at h'
    omega
  calc
    _ ≤ (B ∪ W.image g).card := card_le_card hc
    _ ≤ B.card + (W.image g).card := card_union_le _ _
    _ ≤ B.card + W.card := Nat.add_le_add_left card_image_le _
    _ = B.card + B.card*(D.card*D.card) := by unfold W; rw [card_product,card_product]
    _ ≤ B.card + B.card*(10*10) := by gcongr
    _ = _ := by ring

private theorem enough (k : ℝ) (hk : 0 < k) : ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, k*N ≤ (m:ℝ) * (root N^21*root N^(1/4:ℝ)) →
      200 ≤ m ∧ k*N ≤ (m:ℝ) * (Real.log N)^11 := by
  have b := (isLittleO_log_rpow_rpow_atTop (11:ℕ) (by norm_num : (0:ℝ)<1)).bound
    (show 0 < k/200 by positivity)
  filter_upwards [rootInf.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually b]
    with N h a m hm
  have hl := log_natCast_nonneg N
  rw [rpow_natCast, norm_of_nonneg (pow_nonneg hl 11), rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _)] at a
  have ht : root N ^ 21 * root N ^ (1/4:ℝ) ≤ (Real.log N)^11 := by
    calc
      _ ≤ root N ^ 21 * root N :=
        mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le h (by norm_num)) (pow_nonneg (by linarith) _)
      _ = _ := by
        rw [← pow_succ,show 21+1 = 2*11 by decide,pow_mul]
        unfold root level
        rw [sq_sqrt hl]
  have hw := hm.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m))
  refine ⟨?_,hw⟩
  have hh : 0 < Real.log N := by
    have hb : 0 < root N := by linarith
    exact Real.sqrt_pos.mp hb
  have he : (200:ℝ) ≤ m := le_of_mul_le_mul_right
    (show 200 * Real.log N ^ 11 ≤ (m:ℝ) * Real.log N ^ 11 by linarith) (by positivity)
  exact_mod_cast he

def gain : ℝ := 1/(factor*101)
theorem gain_pos : 0 < gain := by
  have : 0 < factor := by linarith [factor1]
  unfold gain
  positivity

theorem supply : ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ v U, Ready N v U ∧ gain * N ≤ (U.card:ℝ) * (Real.log N)^11 := by
  filter_upwards [harvest,atScale.eventually (enough gain gain_pos),eventually_ge_atTop 1,
    atScale.eventually (banExtra gain gain_pos)] with T hh hf ht hb hw
  let N := scale*T
  have hp := fun z => @play T z ht hw
  have hr := fun z => @ready T z ht hw
  have hd := fun z => @place T wheel ht z
  specialize hh hw
  generalize grid Var T wheel = G at hp hr hd hh
  obtain ⟨z,hz,hw',hg⟩ := hh
  let v := sample (model T) z
  have h10 : (rest v).card ≤ 10 := by
    have ha : (arms v).card ≤ 8 := by
      refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      simp
    unfold rest
    exact (card_insert_le _ _).trans (by have := card_insert_le (-S v) (arms v); omega)
  obtain ⟨U,hu,_,hsep,hsize⟩ := thinExtend (rest v) h10 (pool T z 0) ∅ (empty_subset _)
    (by intro x hx; simp at hx)
  have hh : gain * N ≤ (U.card:ℝ) * (root N^21*root N^(1/4:ℝ)) := by
    have hv : 0 < factor := by linarith [factor1]
    have hr' : 0 ≤ root N := Real.sqrt_nonneg _
    rw [gain,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    refine le_trans hg ?_
    rw [show (U.card:ℝ) * (root N ^ 21 * root N ^ (1 / 4 : ℝ)) * (factor * 101) =
      factor * (101 * U.card) * (root N ^ 21 * root N ^ (1 / 4 : ℝ)) by ring]
    change factor * (pool T z 0).card * (root N^21*root N^(1/4:ℝ)) ≤ _
    gcongr
    exact_mod_cast hsize
  obtain ⟨hu',hf'⟩ := hf _ hh
  refine ⟨v,U,hr z hz hw' U hu hu' hsep (hb v (hd z hz) U ?_ hh),hf'⟩
  intro x hx
  obtain ⟨a,b,c,_⟩ := hp z hz 0 x (hu hx)
  exact ⟨a,b,c⟩

end SpanG
