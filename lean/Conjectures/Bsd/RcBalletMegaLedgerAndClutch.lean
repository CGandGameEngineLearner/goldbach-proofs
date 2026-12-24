import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Window
open Filter

set_option maxHeartbeats 2400000 in
theorem Conjectures.Bsd.RcBalletMegaLedgerAndClutch : (
Conjectures.Bsd.RcBalletMega.Targets.AssemblyLedgerAndClutch
) := by
  classical
  have capAdd {x y : HReal} {a b : ℝ} (h : Capped x a) (k : Capped y b) :
      Capped (fun n => x n + y n) (a+b) := by
    intro ε he
    obtain ⟨u,hu⟩ := h (ε/2) (by positivity)
    obtain ⟨v,hv⟩ := k (ε/2) (by positivity)
    refine ⟨max u v,fun n hn => ?_⟩
    specialize hu n ((le_max_left _ _).trans hn)
    specialize hv n ((le_max_right _ _).trans hn)
    simp only [std,abs_one,mul_one] at hu hv ⊢
    linarith only [hu,hv]
  have capSum {ι : Type} [Fintype ι] (x : ι → HReal) (a : ι → ℝ)
      (hx : ∀ i, Capped (x i) (a i)) :
      Capped (fun n => ∑ i, x i n) (∑ i, a i) := by
    intro ε he
    let m : ℝ := Fintype.card ι
    have hm : 0 ≤ m := Nat.cast_nonneg _
    let δ := ε / (m+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i, x i n ≤ a i + δ := by
      apply eventually_all.mpr
      intro i
      obtain ⟨k,hk⟩ := hx i δ hδ
      exact eventually_atTop.mpr ⟨k,fun n hn => by simpa [std] using hk n hn⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp hall
    refine ⟨k,fun n hn => ?_⟩
    simp only [std, abs_one,mul_one]
    have hδ' : (m+1)*δ = ε := mul_div_cancel₀ _ (by positivity : m+1 ≠ 0)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk n hn i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    exact hs.trans (add_le_add_right (by change m * δ ≤ ε; linarith only [hδ',hδ]) _)
  have bound : ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
      {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
      (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)
      (scores : I × Bool → L.d.Reg → HReal),
      0 < r → G.charge ≤ K → Ledger L G R χ K scores → L.Bound G R χ (1024 * K) := by
    intro I E _ _ L r S θ G R χ K scores hr hK H
    have hg : 0 ≤ G.charge := by
      have hm : 0 < G.m := zero_lt_one.trans_le G.hm
      have he : 1 ≤ Real.exp (2/G.m) := Real.one_le_exp (by positivity)
      exact mul_nonneg (mul_nonneg hm.le hr.le) (sub_nonneg.mpr he)
    have hk := hg.trans hK
    have hfee : 0 ≤ L.d.fee := by unfold Recipe.fee; split <;> positivity
    let pay : I × Bool → L.d.RunIdx → ℕ → ℝ :=
      fun i j n => (L.slot i).buy * scores i (some j) n
    have per (i : I × Bool) :
        Capped (fun n => -∑ j, pay i j n)
          (208*K*(L.slot i).cost L.d - L.d.edge G * StripProfile.mass (L.slot i)) := by
      let q := L.slot i
      have hb : 0 < q.buy :=
        mul_pos q.weight (by linarith only [q.clip,q.bank])
      have hnet : Capped (fun n => q.buy * -(∑ j, scores i j n))
          (q.buy * (K * q.loss L.d)) := by
        intro ε he
        obtain ⟨k,hk'⟩ := H.net i (ε/q.buy) (by positivity)
        refine ⟨k,fun n hn => ?_⟩
        have hn' := hk' n hn
        simp only [hneg,std,abs_one,mul_one] at hn' ⊢
        have hmul' := mul_le_mul_of_nonneg_left hn' hb.le
        rw [mul_add, mul_div_cancel₀ _ hb.ne'] at hmul'
        exact hmul'
      have hpair := capAdd (H.bank i) hnet
      have hc : G.charge * (16 * L.d.fee) +
          K * (q.blemish + q.buy * q.loss L.d) + q.buy * (K * q.loss L.d) ≤
          208*K*q.cost L.d := by
        have h1 := mul_le_mul_of_nonneg_right hK hfee
        have h2 := mul_le_mul_of_nonneg_left (H.fee_le_cost i) hk
        have h3 := mul_le_mul_of_nonneg_left (H.blemish_le_cost i) hk
        have h4 := mul_le_mul_of_nonneg_left (H.loss_le_cost i) hk
        dsimp [q]
        linarith only [h1,h2,h3,h4]
      intro ε he
      obtain ⟨k,h⟩ := hpair ε he
      refine ⟨k,fun n hn => ?_⟩
      specialize h n hn
      simp only [hmul,std,abs_one,mul_one,Recipe.Reg,Fintype.sum_option] at h
      simp only [std,abs_one,mul_one,pay,← Finset.mul_sum]
      dsimp [q] at h hc
      linarith only [h,hc]
    let W := G.charge * (1 + 30 / (L.d.N : ℝ)) + K * L.blemish / 4 +
        (L.cover + K * L.error θ - L.reward R χ)
    have low := capSum _ _ per
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_neg_distrib] at low
    change Capped (fun n => -(∑ i, ∑ j, pay i j n))
      (208*K*L.cost - L.d.edge G*L.mass) at low
    have up := capSum _ _ H.pay
    have hN : (0:ℝ) < L.d.N := by exact_mod_cast L.d.pos
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin] at up
    change Capped (fun n => ∑ j, ∑ i, pay i j n) (L.d.N * (W / (2 * L.d.N))) at up
    rw [show (L.d.N:ℝ) * (W / (2 * L.d.N)) = W / 2 by field_simp] at up
    have hc : 0 ≤ 208*K*L.cost - L.d.edge G*L.mass + W/2 := by
      apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨k,hk'⟩ := capAdd low up ε he
      specialize hk' k le_rfl
      simp only [std,abs_one,mul_one] at hk'
      rwa [Finset.sum_comm (f := fun j i => pay i j k),neg_add_cancel] at hk'
    have hbl : L.blemish ≤ 64 * L.cost := by
      unfold Layout.blemish Layout.cost
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => H.blemish_le_cost i
    have hd : L.debit G ≤ 2 * L.d.edge G * L.mass := by
      unfold Layout.debit Recipe.edge
      split
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) G.hg.le) H.mass_nonneg
      · simp
    unfold Layout.Bound
    dsimp [W] at hc
    linarith only [hc,hd,mul_le_mul_of_nonneg_left hbl hk,
      mul_nonneg hk H.cost_nonneg,mul_nonneg hk H.error_nonneg]
  refine ⟨bound,?_⟩
  intro z F G ε ξ K c M χ _ hχ I E _ _ L hL _
  obtain ⟨scores,h⟩ := c.ledger_for L M χ hL hχ
  exact bound L G M.tracks χ K scores z.rankR_pos c.fuel_le h
