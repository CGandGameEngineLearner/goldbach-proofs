import Conjectures.TriangleLogSaving.Dc09.Caps
import Conjectures.TriangleLogSaving.Dc09.Assess
import Conjectures.TriangleLogSaving.Dc09.Unambig
import Conjectures.TriangleLogSaving.Dc09.Factor

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology
open Wdg Lanes
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem chargeCard (g : Region K Z N D X V d δ u) (U : ℕ → Set ℕ)
    {i : ℕ} (hi : i ≤ 2*K) :
    ((arcs K Z N V d δ u i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card =
      ∑ e ∈ nets K (edgeN K δ) i, (payment K Z N V d u U i e.1 e.2 true +
        payment K Z N V d u U i e.1 e.2 false) := by
  rw [arcs, filter_biUnion, card_biUnion]
  · rw [lanes, sum_product]
    exact sum_congr rfl fun e _ => Fintype.sum_bool _
  · intro c hc e he hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨p,q⟩ ha hb
    exact hne (block_unique g hi hi hc he (mem_filter.mp ha).1 (mem_filter.mp hb).1 rfl).2.1

private theorem chargeNum {p a ε x y s t z w : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : a ≤ 5) (he : 0 ≤ ε)
    (h : 2*(x-y) ≤ s+t+2*ε)
    (hz : p*a*(max s 0 - ε) ≤ z) (hw : p*a*(max t 0 - ε) ≤ w) :
    p*(2*(a*max (x-y) 0) - 20*ε) ≤ z+w := by
  have H : 2*max (x-y) 0 ≤ max s 0 + max t 0 + 2*ε := by
    rcases le_total (x-y) 0 with h' | h'
    · rw [max_eq_right h']
      linarith [le_max_right s 0, le_max_right t 0]
    · rw [max_eq_left h']
      linarith [le_max_left s 0, le_max_left t 0]
  linarith only [hz, hw, mul_le_mul_of_nonneg_left H (mul_nonneg hp ha),
    mul_le_mul_of_nonneg_right hb (mul_nonneg hp he)]

private theorem chargeErr (g : Region K Z N D X V d δ u) :
    (∑ i ∈ range (2*K+1), ∑ _e ∈ nets K (edgeN K δ) i, 20*(1/(log Z)^3)) ≤
      100*(K:ℝ)^2 := by
  have hl : 0 < log Z := by linarith [g.large]
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := g.k; omega)
  calc
    _ ≤ ∑ _i ∈ range (2*K+1), (K:ℝ)^4 * (20*(1/(log Z)^3)) := by
      apply sum_le_sum
      intro i _
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := card_filter_le (range (K^2) ×ˢ range (K^2))
        (fun e => Permit K (edgeN K δ) i e.1 e.2 ∧ avoid K i e.1 e.2)
      rw [card_product, card_range, ← pow_add] at h
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg K) g.l 3, pow_le_pow_right₀ hk
        (show 2 ≤ 3 by decide)]

theorem charge (g : Region K Z N D X V d δ u) (U : ℕ → Set ℕ)
    (h0 : U 0 = Set.univ) (hn : U (2*K+1) = ∅)
    (hl : 1000*K ≤ u^2*edgeN K δ) (hm : (edgeN K δ:ℝ) ≤ u*(K:ℝ)^2)
    (ho : ∀ i ≤ 2*K+1, ∀ x < K^2, ∀ b, ok Z (spanH (wid K u)) (baseP K V d u i x b))
    (hp : ∀ i ≤ 2*K, ∀ x y, Permit K (edgeN K δ) i x y → ∀ b,
       price K N X u * rateR K i x y *
         (max (F K Z V d u U i x b - F K Z V d u U (i+1) y (peer K i x y b)) 0 - 1/(log Z)^3) ≤
             (payment K Z N V d u U i x y b : ℝ)) :
    flowAsk K N X δ u ≤ ∑ i ∈ range (2*K+1), ((arcs K Z N V d δ u i).filter fun e => e.1 ∈ U i ∧ e.2 ∉ U (i+1)).card := by
  let f := fun i x => if i ≤ 2*K+1 then mean K Z V d u U i x else 0
  let ε := 1/(log Z)^3
  have hz : 0 < log Z := by linarith [g.large]
  have he : 0 ≤ ε := by unfold ε; positivity
  have p0 : 0 ≤ price K N X u := by
    have hs : 0 ≤ sg N := zero_le_one.trans g.one
    have hx := g.posX
    have hu : 0 ≤ 1-30*u := by linarith [g.us]
    unfold price normC lengthL
    rw [← g.base]
    positivity
  have facts (i : ℕ) (hi : i ≤ 2*K+1) (x : ℕ) (hx : x < K^2) :
      (0 ≤ f i x ∧ f i x ≤ 1) ∧
      F K Z V d u U i x true + F K Z V d u U i x false ≤ 2*f i x ∧
      2*f i x ≤ F K Z V d u U i x true + F K Z V d u U i x false + 2*ε := by
    obtain ⟨a,b,c,d'⟩ := fracs g.toSite (ho i hi x hx true) (U i)
    obtain ⟨e,l,m,n⟩ := fracs g.toSite (ho i hi x hx false) (U i)
    simp only [f, ite_eq_left hi, mean, ite_eq_left hx, F]
    by_cases h : i = 0
    · subst i
      simp only [h0, ite_true, ε]
      rw [h0] at b l
      exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith⟩
    rw [ite_eq_right h]
    by_cases h' : i = 2*K+1
    · subst i
      simp only [hn, ite_true, d', n]
      exact ⟨⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
    rw [ite_eq_right h']
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hf (i x : ℕ) : 0 ≤ f i x ∧ f i x ≤ 1 := by
    by_cases hi : i ≤ 2*K+1
    · by_cases hx : x < K^2
      · exact (facts i hi x hx).1
      simp only [f, ite_eq_left hi, mean, ite_eq_right hx]
      split_ifs <;> norm_num
    simp [f, hi]
  have ha := assess g.k g.up g.us hl hm f hf (by simp [f, mean]) (by simp [f, mean])
  have rel (i : ℕ) (hi : i ≤ 2*K) (x y : ℕ) (hx : x < K^2) (hy : y < K^2) :
      2*(f i x - f (i+1) y) ≤
        (F K Z V d u U i x true - F K Z V d u U (i+1) y (peer K i x y true)) +
        (F K Z V d u U i x false - F K Z V d u U (i+1) y (peer K i x y false)) + 2*ε := by
    have h₁ := (facts i (by omega) x hx).2.2
    have h₂ := (facts (i+1) (by omega) y hy).2.1
    unfold peer
    split <;> norm_num <;> linarith only [h₁,h₂]
  unfold flowAsk
  apply Nat.floor_le_of_le
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left ha (by norm_num)) (chargeErr g)) p0) ?_
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [chargeCard g U hi', feesR, mul_sum, ← sum_sub_distrib, mul_sum, Nat.cast_sum]
  refine sum_le_sum fun e he' => ?_
  obtain ⟨hxy, hp', _⟩ := mem_filter.mp he'
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hr := (ar (show 1 ≤ K by have := g.k; omega) hi').2.2.1
  have hr' : 0 < r K i := by linarith
  have hb : 0 ≤ rateR K i e.1 e.2 ∧ rateR K i e.1 e.2 ≤ 5 := by
    unfold rateR
    split
    · exact ⟨by positivity, (div_le_iff₀ hr').mpr (by linarith)⟩
    norm_num
  rw [Nat.cast_add]
  exact chargeNum p0 hb.1 hb.2 he (rel i hi' e.1 e.2 (mem_range.mp hx) (mem_range.mp hy))
    (hp i hi' _ _ hp' true) (hp i hi' _ _ hp' false)

end Dike
