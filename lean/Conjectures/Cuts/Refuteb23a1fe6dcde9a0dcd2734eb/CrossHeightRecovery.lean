import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossHeightCore

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.FirstDoubling, UniformPlaces and ScaleTuple.
Comparison counts use the full motion estimates and only charge cross edges.
Two separately chosen stars supply recoverable labels of both colors.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive Growth

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment}
    {C H X a b ρ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cross_by_comparisons (co : Scale.CrossData P) (h : D ⊆ P.offDiag) (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ht : ∀ S ⊆ comparisons D lengthOf, (∀ c ∈ S, Middle P H (ofPair c)) → (S.card:ℝ) ≤ X) :
    ((co.pick D).card:ℝ)^2 ≤ co.bill * (64*C*P.card^3*log H + X) := by
  let T := comparisons D lengthOf
  let f := fun c => Middle P H (ofPair c)
  have h₁ := hC.outside hc hh (S := T.filter (fun c => ¬ f c))
    ((filter_subset ..).trans (comparisons_mono h _)) (fun c he => (mem_filter.mp he).2)
  have h₂ := ht (T.filter f) (filter_subset ..) (fun _ he => (mem_filter.mp he).2)
  apply le_trans (co.cs D)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := T) f)
  rw [Nat.cast_add] at hu
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cross_root_price (co : Scale.CrossData P) (hn : 1 ≤ P.card)
    {p : ℝ} (hc : p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw : 0 ≤ W P.card) (h : a-0.5 ≤ -2*b) :
    √((co.bill:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2 := by
  have hco : (co.bill : ℝ) ≤ P.card / exp (0.5 * W P.card) := by
    rw [le_div_iff₀ (exp_pos _), ← sqrtL hn]
    exact co.small
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.5*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right hco (by positivity))
    _ = exp ((a-0.5)*W P.card)*(P.card:ℝ)^4 := by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4 := by gcongr
    _ = _ := by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cross_lost_sq (co : Scale.CrossData P) (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ha : (a.A.card:ℝ)^2 ≤ H) :
    ((co.pick (a.lost H)).card:ℝ)^2 ≤ co.bill * (64*C*P.card^3*log H + P.card^3) := by
  apply cross_by_comparisons co (a.lost_off) hC hc hh
  intro T ht hm
  have h : T ⊆ Motion.all P := ht.trans (comparisons_mono a.lost_off _)
  have hu (c) (hc : c ∈ T) (d) (hd : d ∈ T) (he : a.code c = a.code d) :
      (ofPair c).u = (ofPair d).u := by
    by_contra hn
    exact (mem_filter.mp (mem_comparisons.mp (ht hc)).1).2
      (.inr ⟨c,h hc,d,h hd,rfl,he,hm c hc,hm d hd,hn⟩)
  apply le_trans (few_rotations a.code h hm (fun _ he => a.code_mem (h he)) hu)
  have hm : ((a.A-a.A).card:ℝ) ≤ H :=
    le_trans (Nat.cast_le.mpr card_sub_le) (by rw [Nat.cast_mul,← sq]; exact ha)
  rw [card_product,Nat.cast_mul,← sq]
  calc
    _ ≤ H^2 * P.card^2 * (P.card / H^2) := by gcongr
    _ = _ := by
      have : 0 < H := by linarith
      field_simp


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem cross_plenty (hA : A ⊆ P) (hB : B ⊆ P) (ha : A.Nonempty)
    (h : 2 * (a.lost H ∩ (A ×ˢ B)).card ≤ A.card * B.card) :
    ∃ x ∈ A, ∃ R ⊆ B, B.card ≤ 2 * R.card ∧
      ∀ z ∈ R, a.Recovers H (a.label z - a.label x) := by
  let bad := fun x => B.filter (fun z => ¬a.Recovers H (a.label z - a.label x))
  have hrect : a.lost H ∩ (A ×ˢ B) =
      (A ×ˢ B).filter (fun s => ¬a.Recovers H (a.shift s)) := by
    ext s
    rw [mem_inter, lost, mem_filter, mem_filter]
    exact ⟨fun t => ⟨t.2, t.1.2⟩, fun t => ⟨⟨product_subset_product hA hB t.1, t.2⟩, t.1⟩⟩
  have he : ∑ x ∈ A, (bad x).card = (a.lost H ∩ (A ×ˢ B)).card := by
    rw [hrect, card_filter, sum_product]
    simp only [bad, card_filter, shift]
    rfl
  have ht : ∑ x ∈ A, 2 * (bad x).card ≤ ∑ _x ∈ A, B.card := by
    rw [← mul_sum, he, sum_const, nsmul_eq_mul]
    exact h
  obtain ⟨x, hx, hs⟩ := exists_le_of_sum_le ha ht
  refine ⟨x, hx, B \ bad x, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card (show bad x ⊆ B from filter_subset ..)
    omega
  · intro z hz
    exact of_not_not fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h⟩)

end Chart

namespace CrossHeight

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem two_stars (a : Chart P ι) (c : Colored P A B) (hn : 0 < P.card)
    (hp : score P A B ≤ 1)
    (hl : (((c.data hn hp).pick (a.lost H)).card : ℝ) ≤ 1 / 8 * (P.card : ℝ)^2) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ Q ⊆ A, ∃ R ⊆ B, x ∈ Q ∧ Colored (Q ∪ R) Q R ∧
      P.card ≤ 2 * (Q ∪ R).card ∧ ∀ z ∈ Q ∪ R,
        a.Recovers H (a.label z - a.label x) ∨ a.Recovers H (a.label z - a.label y) := by
  have hcard := c.card
  have heq := c.balance
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hB : B.Nonempty := card_pos.mp (by omega)
  have hc : (P.card : ℝ)^2 = 4 * (A.card : ℝ) * B.card := by
    rw [hcard, Nat.cast_add, heq]
    ring
  let co := c.data hn hp
  have hhalf : 2 * (co.pick (a.lost H)).card ≤ A.card * B.card := by
    exact_mod_cast (show 2 * ((co.pick (a.lost H)).card : ℝ) ≤ (A.card : ℝ) * B.card by
      linarith only [hl, hc])
  have hAB : a.lost H ∩ (A ×ˢ B) ⊆ co.pick (a.lost H) :=
    inter_subset_inter (Subset.refl _) (show A ×ˢ B ⊆ co.edges from subset_union_left)
  have hBA : a.lost H ∩ (B ×ˢ A) ⊆ co.pick (a.lost H) :=
    inter_subset_inter (Subset.refl _) (show B ×ˢ A ⊆ co.edges from subset_union_right)
  obtain ⟨x, hx, R, hR, hRn, hr⟩ := a.cross_plenty c.subA c.subB hA
    ((Nat.mul_le_mul_left 2 (card_le_card hAB)).trans hhalf)
  obtain ⟨y, hy, Q, hQ, hQn, hq⟩ := a.cross_plenty c.subB c.subA hB
    ((Nat.mul_le_mul_left 2 (card_le_card hBA)).trans (hhalf.trans_eq (Nat.mul_comm ..)))
  let m := min Q.card R.card
  have hm : 0 < m := by unfold m; omega
  obtain ⟨Q', hQ', hx', hQn', hq'⟩ := trim_at hQ hx hm (min_le_left ..)
  obtain ⟨R', hR', hRn'⟩ := exists_subset_card_eq (show m ≤ R.card from min_le_right ..)
  have hc' := c.restrict hQ' (hR'.trans hR) (hQn'.trans hRn'.symm)
  refine ⟨x, hx, y, hy, Q', hQ', R', hR'.trans hR, hx', hc', ?_, ?_⟩
  · rw [hc'.card, hQn', hRn']
    unfold m
    omega
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · rcases mem_insert.mp (hq' hz) with rfl|hz
      · exact Or.inl (Or.inl (sub_self _))
      · exact Or.inr (hq _ hz)
    · exact Or.inl (hr _ (hR' hz))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem recovery (hdegree : Erdos89.BiDegree) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ m in atTop, ∀ (V A B : Finset ℂ), V.card = m → Colored V A B → score V A B ≤ 1/2 →
      ∀ {r : ℕ} (a : Chart V (Fin r)), (a.A.card : ℝ)^2 ≤ big 0.1 (W m) →
      ∃ Q ⊆ A, ∃ R ⊆ B, Colored (Q ∪ R) Q R ∧ V.card ≤ 2 * (Q ∪ R).card ∧
        score (Q ∪ R) Q R ≤ 2 * score V A B ∧
        Low (Q ∪ R) (chartHeight (Fintype.card (Chart.Params (Fin r))) (Q ∪ R).card
          V.card a.A.card) := by
  have ht : ∀ᶠ x : ℝ in atTop, exp (-0.1*x) ≤ 1/8 :=
    (Rate.power _).small (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 4, large_fraction (ready hdegree) 2,
    tendsto_W.eventually (eventually_ge_atTop 0), tendsto_W.eventually ht,
    tendsto_W.eventually (big_ge (by norm_num : (0:ℝ)<0.1) 2),
    tendsto_W.eventually (lost_price C)] with m hm hd hw hs h₂ hc'
  rintro V A B rfl c hp r a ha
  let H := big 0.1 (W V.card)
  have hprice : 64 * C * (V.card:ℝ)^3 * log H + (V.card:ℝ)^3 ≤
      exp (0.2 * W V.card) * (V.card:ℝ)^3 := by
    rw [show log H = exp (0.1*W V.card) by exact log_exp _]
    linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg V.card) 3)]
  have hn : 0 < V.card := by omega
  have hp' : score V A B ≤ 1 := by linarith only [hp]
  let co := c.data hn hp'
  have h₃ := (Real.sqrt_le_sqrt (a.cross_lost_sq co hC hc h₂ ha)).trans
    (cross_root_price co hn hprice hw (show (0.2:ℝ)-0.5 ≤ -2*0.1 by norm_num))
  rw [Real.sqrt_sq (by positivity)] at h₃
  obtain ⟨x, hx, y, hy, Q, hQ, R, hR, hxQ, c', hhalf, hr⟩ :=
    two_stars a c hn hp' (h₃.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have hscore := c.score_half hQ hR hn hhalf
  have hf : score (Q ∪ R) Q R ≤ 1 := by linarith only [hp, hscore]
  have hqr : 0 < (Q ∪ R).card := by omega
  have hu := hd _ hhalf
  have hctrl := controlled c' hqr hf hu
  have hmodel := hu _ rfl (c'.bip hqr hf)
  have hsub := union_subset (hQ.trans c.subA) (hR.trans c.subB)
  exact ⟨Q, hQ, R, hR, c', hhalf, hscore, a.low_two hsub (mem_union_left _ hxQ)
    (c.subB hy) ha h₂ hr (by omega) hctrl hmodel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem height_pass (hdegree : Erdos89.BiDegree) (hb : 0 < b) (hb' : b < 0.001)
    (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ V A B : Finset ℂ, V.card ≤ n → n ≤ 2*V.card →
      Colored V A B → score V A B ≤ 1/2 → ((V-V).card:ℝ) ≤ n*big b (W n) →
      ∃ Q ⊆ A, ∃ R ⊆ B, Colored (Q ∪ R) Q R ∧ n ≤ 4 * (Q ∪ R).card ∧
        score (Q ∪ R) Q R ≤ 2 * score V A B ∧ Low (Q ∪ R) (exp (big ρ (W n))) := by
  obtain ⟨C, hc, hC⟩ := Motion.sparse_count
  filter_upwards [eventually_gt_atTop 0, large_fraction (recovery hdegree hC (by linarith)) 2,
    offset_limit hb hb', tendsto_W.eventually (market hb hρ),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith))]
    with n hn hr ho hp hs V A B hv hv' c hq hd
  have h₀ : 0 < V.card := by omega
  have hm := spread_small h₀ hv' hd
  obtain ⟨r, hr', a, _, ha⟩ := proper_cover hm
  have hl : (a.A.card : ℝ) ≤ big (10*b) (W n) := ha.trans (exp_le_exp.mpr hs)
  have ht := (pow_le_pow_left₀ (by positivity) hl 2).trans (ho _ hv')
  obtain ⟨Q, hQ, R, hR, c', hQR, hs', h⟩ := hr _ hv' _ _ _ rfl c hq a ht
  have hsub := union_subset (hQ.trans c.subA) (hR.trans c.subB)
  exact ⟨Q, hQ, R, hR, c', by omega, hs', h.mono (hp r (Q ∪ R).card V.card a.A.card hr'
    (card_cap hn ((card_le_card hsub).trans hv)) (card_cap hn hv) hl)⟩

end CrossHeight
end Erdos89.Progress
end
