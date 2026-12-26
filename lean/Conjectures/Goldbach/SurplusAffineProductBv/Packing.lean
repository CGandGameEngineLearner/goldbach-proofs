import Conjectures.Goldbach.SurplusAffineProductBv.Grid
import Conjectures.Goldbach.SurplusAffineProductBv.Rectangle

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

def block (N : ℕ) (c : ℝ) (j : ℕ) := A N c j ×ˢ Z N j
lemma disj (N : ℕ) (c : ℝ) :
    (J N : Set ℕ).PairwiseDisjoint (block N c) := by
  intro i hi j hj h
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact h (((mem_filter.mp (mem_product.mp hz).1).2).symm.trans
    (mem_filter.mp (mem_product.mp hz').1).2)

lemma hits_sum (N : ℕ) (c : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    hits (pairs N c) P = ∑ j ∈ J N, hits (block N c j) P := by
  have he (T : Finset (ℕ × ℕ)) : hits T P =
      ∑ z ∈ T, if P (z.1*z.2) then (1:ℝ) else 0 := by simp [hits]
  simp only [he]
  exact sum_biUnion (disj N c)

lemma card_pairs {N : ℕ} {c : ℝ} (hl : 1 ≤ L N) :
    ((pairs N c).card:ℝ) = ∑ p ∈ R N c, ((Z N (bin N p)).card:ℝ) := by
  change (((J N).biUnion (block N c)).card : ℝ) = _
  rw [card_biUnion (disj N c), Nat.cast_sum]
  symm
  rw [← sum_fiberwise_of_maps_to (show ∀ p ∈ R N c, bin N p ∈ J N from
    fun p hp => bin_mem hl (memR hp).1.1 (memR hp).1.2)]
  refine sum_congr rfl fun j _ => ?_
  change (∑ p ∈ A N c j, _) = ((A N c j ×ˢ Z N j).card : ℝ)
  rw [card_product, Nat.cast_mul]
  calc
    _ = ∑ _ ∈ A N c j, ((Z N j).card : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = _ := by simp

lemma ind_good (s : Finset ℕ) {x : ℝ} (h : ∀ k ∈ s, (k:ℝ) ≤ x) (hx : 0 ≤ x) :
    TB.Coeff 1 0 0 (ind s) ∧ TB.Located 0 2 (ind s) x := by
  constructor
  · intro n hn
    by_cases hh : n ∈ s <;> simp [ind,hh]
  · intro n hn hi
    have hm : n ∈ s := by by_contra hh; simp [ind,hh] at hi
    exact ⟨by simp,by linarith [h _ hm]⟩

lemma memJ_bound {N p : ℕ} {c : ℝ} (hN : 1 ≤ N) (hl : 2 ≤ L N)
    (hc : c ≤ 1/2) (hp : p ∈ R N c) :
    (N:ℝ)^((1:ℝ)/3) ≤ U N (bin N p) ∧
    U N (bin N p) ≤ 2 * Real.sqrt N := by
  obtain ⟨⟨hp1,_⟩,⟨_,hp3,hpc⟩,_⟩ := memR hp
  obtain ⟨ha,hb⟩ := bin_bounds hl hp1
  refine ⟨(cube_lower hp3).trans ha,hb.trans ?_⟩
  have h1 : 2 ≤ L N ^ 8 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have h2 : 2 / L N ^ 8 ≤ 1 := (div_le_one (by linarith)).mpr h1
  rw [mul_comm (2:ℝ),Real.sqrt_eq_rpow]
  exact mul_le_mul (hpc.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hc))
    (by linarith) (by positivity) (by positivity)

lemma two_sqrt {x : ℝ} (hx : 64 ≤ x) : x ^ ((1:ℝ)/3) * (2 * Real.sqrt x) ≤ x := by
  have hx0 : 0 < x := by linarith
  have ht : 2 ≤ x ^ ((1:ℝ)/6) := by
    have h : (2:ℝ)^6 ≤ x := by norm_num; exact hx
    have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
    norm_num at hh
    exact hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
    (by positivity : 0 ≤ x^((1:ℝ)/3))).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hx0,← Real.rpow_add hx0]
  norm_num

def PSW := ∃ (S : ℝ → ℝ) (E : ℝ → ℕ), ∀ (M : ℝ) (u v : ℕ) (D : Finset ℕ),
  1 ≤ M → (v:ℝ) ≤ 2*M → D.card ≤ 2 →
  TB.SW S E (fun n => if n ∈ ((Ioc u v).filter Nat.Prime) \ D then (1:ℂ) else 0) M

lemma loss_block {S : ℝ → ℝ} {E : ℝ → ℕ} {N j : ℕ} {c : ℝ}
    (hn : 64 ≤ N) (hl : 2 ≤ L N) (hc : c ≤ 1/2) (hd : (D N).card ≤ 2)
    (hs : ∀ (M : ℝ) (u v : ℕ) (D : Finset ℕ), 1 ≤ M → (v:ℝ) ≤ 2*M → D.card ≤ 2 →
      TB.SW S E (fun n => if n ∈ ((Ioc u v).filter Nat.Prime) \ D then (1:ℂ) else 0) M)
    (hb : TB.BV 1 0 0 0 2 1 S E (1/3) 15 ⌊Y N⌋₊ N) :
    ∑ d ∈ F N, |hits (block N c j) (fun x => x ≡ N [MOD d]) -
      hits (block N c j) (fun x => x.Coprime d) / d.totient| ≤ (N:ℝ) / L N ^ 15 := by
  have hn1 : 1 ≤ N := by omega
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn1
  by_cases h : (A N c j).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hpr,rfl⟩ := mem_filter.mp hp
    let m := U N (bin N p)
    let v := (N:ℝ) / m
    have hm : 0 < m := Real.exp_pos _
    have hv : 0 < v := by unfold v; positivity
    have hx := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/3)
    obtain ⟨he,hf⟩ := memJ_bound hn1 hl hc hpr
    have hg : (N:ℝ)^((1:ℝ)/3) ≤ v := (le_div_iff₀ hm).mpr
      ((mul_le_mul_of_nonneg_left hf (by positivity)).trans (two_sqrt (by exact_mod_cast hn)))
    have hA : ∀ k ∈ A N c (bin N p), (k:ℝ) ≤ m := by
      intro k hk
      obtain ⟨hkr,hk'⟩ := mem_filter.mp hk
      unfold m; rw [← hk']
      exact (bin_bounds hl (memR hkr).1.1).1
    have hZ : ∀ k ∈ Z N (bin N p), (k:ℝ) ≤ v := fun k hk =>
      ((q_iff hn1 hv.le).mp hk).2.1
    obtain ⟨h1,h2⟩ := ind_good _ hA hm.le
    obtain ⟨h3,h4⟩ := ind_good _ hZ hv.le
    have hv' : (⌊v⌋₊ : ℝ) ≤ 2 * v := (Nat.floor_le hv.le).trans (by linarith)
    have hvv : m * v ≤ 1 * (N:ℝ) := by unfold v; rw [mul_div_cancel₀ _ hm.ne',one_mul]
    have hh := hb _ _ m (hx.trans he) v (hx.trans hg) h1 h3 h2 h4 hvv he hg
      (Or.inr (hs v ⌊Real.sqrt N⌋₊ ⌊v⌋₊ (D N) (hx.trans hg) hv' hd))
    rw [show (15:ℝ) = ((15:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
    refine le_trans (sum_le_sum ?_) (le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hh)
    · intro d hd'
      obtain ⟨hi,_,hcop⟩ := mem_filter.mp hd'
      exact rectangle (s := A N c (bin N p)) (t := Z N (bin N p))
        (fun k hk => (memR (mem_filter.mp hk).1).1.1)
        (fun k hk => ((q_iff hn1 hv.le).mp hk).2.2.1.pos) (mem_Icc.mp hi).1 hcop
    · intro d hd'
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd').1).1,
        Nat.le_floor (mem_filter.mp hd').2.1⟩
    · intro d _ _
      exact NNReal.coe_nonneg _
  · simp [block,not_nonempty_iff_eq_empty.mp h,hits]
    positivity
end SAPB
