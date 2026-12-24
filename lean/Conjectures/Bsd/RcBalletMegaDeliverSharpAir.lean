import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.Window
open Filter

set_option maxHeartbeats 1300000 in
theorem Conjectures.Bsd.RcBalletMegaDeliverSharpAir : (
Conjectures.Bsd.RcBalletMega.Targets.AssemblyDeliverAndSharpAir
) := by
  have divert : ∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℝ),
      S ⊆ T → Budgets T θ χ r → Budgets S θ χ r := by
    intro S T θ χ r hst h G
    obtain ⟨R,K,hK,h₁,h₂⟩ := h G
    let R' : Tracks S θ :=
      ⟨fun p hp => R.rail p (hst hp), fun p hp => R.nonneg p (hst hp),
       R.stripMass, R.stripMass_nonneg⟩
    have liftB : ∀ γ : Color, Budget G R γ K → Budget G R' γ K := by
      intro γ hγ I E _ _ L hl hr
      exact hγ L ⟨hst hl.prime,hl.pairs,hl.rank,hl.separate,hl.span,
        fun a => ⟨hst (hl.edges a).1,(hl.edges a).2⟩,hl.injective,hl.route⟩ hr
    exact ⟨R',K,hK,liftB clear h₁,liftB χ h₂⟩
  refine ⟨?_,divert,?_⟩
  · intro z p hp hs
    have he := Real.sin_sq_add_cos_sq (z.E.θ p)
    rw [hs, zero_pow (by decide : 2 ≠ 0), zero_add] at he
    have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    have hc := (eq_div_iff (by positivity : 2 * Real.sqrt (p.val : ℝ) ≠ 0)).mp
      (z.E.hasse_cos p hp)
    rcases eq_or_eq_neg_of_sq_eq_sq (Real.cos (z.E.θ p)) (1:ℝ) (by simpa using he) with h|h
    · rw [h] at hc
      apply p.property.irrational_sqrt.ne_rat ((z.E.tr p : ℚ) / 2)
      push_cast
      linarith
    · rw [h] at hc
      apply p.property.irrational_sqrt.ne_rat (-(z.E.tr p : ℚ) / 2)
      push_cast
      linarith
  · intro inst z hz rt _ T ht
    let S := T ∩ airspace z
    refine ⟨S,Set.inter_subset_left,?_,?_⟩
    · have hbad : (airspace z)ᶜ.Finite := by
        apply z.E.bad.finite_toSet.subset
        intro p h
        exact not_not.mp h
      rw [show S = T ∩ airspace z from rfl, Set.compl_inter]
      exact ht.union hbad
    have h0 := DeliverHyp.layout_deliver
      (divert S _ _ _ _ Set.inter_subset_right hz) z.rankR_pos 0 (.inl rfl)
    refine ⟨h0.1,h0.2.1,?_⟩
    intro c _
    obtain ⟨b,_,d,hd,hb⟩ := h0.2.2 (-1) (by norm_num)
    obtain ⟨X₀,h₀⟩ := eventually_atTop.mp hb
    let Δ := width^2 * (max c b - b)
    have hp : 0 ≤ Δ := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_max_right _ _))
    refine ⟨max c b,le_max_left _ _,d+1,Nat.succ_pos _,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop X₀,
      eventually_ge_atTop ((2:ℝ)^d), eventually_ge_atTop Δ, h0.2.1] with X hx hx₀ hx₂ hxΔ hshort
    intro P hcap hn
    refine ⟨?_,hshort P hcap hn 1 (.inl rfl)⟩
    let P' : Palette := { P with cap := P.cap + Δ, n_real := P.n_real.trans (le_add_of_nonneg_right hp) }
    have hx' : X ≤ 2 * X := by linarith
    have hcap' : P'.cap ≤ 4 * (2 * X)^4 := by
      have h4 := pow_le_pow_right₀ hx (show 1 ≤ 4 by decide)
      change P.cap + Δ ≤ _
      linarith
    obtain ⟨L,δ,hδ,hcell⟩ := (h₀ (2*X) (hx₀.trans hx') P' hcap'
      (hn.trans (Real.exp_le_exp.mpr (by linarith)))).1
    refine ⟨max L 1,δ,hδ,?_⟩
    intro p hps hl k hk hphase
    obtain ⟨R,hR⟩ := hcell p hps ((le_max_left _ _).trans_lt hl) k hk hphase
    refine ⟨R,?_⟩
    intro n s x m σ t a hxs hsep hm
    have hbase := hR n s x m σ t a (fun i hi =>
      ⟨(hxs i hi).1,(hxs i hi).2.trans (pow_le_pow_left₀ (by linarith) hx' 27)⟩) hsep hm
    have hg : 1 ≤ 2 * (k:ℝ) * logp p := by
      have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      exact one_le_mul_of_one_le_of_one_le (by linarith) ((le_max_right _ _).trans hl.le)
    have hi : (2*X)⁻¹ ≤ X⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by linarith) hx'
    have hD : (2*X)^d ≤ X^(d+1) := by
      rw [mul_pow,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left hx₂ (pow_nonneg (by linarith) _)
    refine le_trans ?_ (hbase.trans (mul_le_mul_of_nonneg_right hD (by positivity)))
    unfold off
    apply Finset.sum_le_sum
    intro ij _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
    have hav := mul_le_mul_of_nonneg_left hg hp
    simp only [mark, Bool.false_and, Bool.false_eq_true, ↓reduceIte,one_mul,mul_one,P']
    dsimp [Δ] at hav ⊢
    linarith only [hav,hi]
