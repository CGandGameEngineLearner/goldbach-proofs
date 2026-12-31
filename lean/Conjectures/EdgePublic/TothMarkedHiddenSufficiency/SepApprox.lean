import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepFinite

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783
open History726

private lemma eventual_all_choices {α : ℕ → Type} (ne : ∀ l, Nonempty (α l))
    (P : (l : ℕ) → α l → Prop) (h : ∀ e : ∀ l, α l, ∀ᶠ l in atTop, P l (e l)) :
    ∀ᶠ l in atTop, ∀ e, P l e := by
  have hex (l) : ∃ e, P l e → ∀ x, P l x := by
    by_cases hu : ∀ x, P l x
    · exact ⟨Classical.choice (ne l),fun _ => hu⟩
    push Not at hu
    obtain ⟨e,he⟩ := hu
    exact ⟨e,fun hh => (he hh).elim⟩
  choose e he using hex
  exact (h e).mono he

private lemma sep_a_zero {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ}
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a : ℕ → ℕ} (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l) :
    Tendsto (fun l => (a l:ℝ) / V d l) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk) (Eventually.of_forall fun l => by positivity)
  filter_upwards [sp,ha'] with l hl ha
  refine le_trans ?_ hl.hcut_ovl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ((ha.trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (by have := hl.hk_ge16; omega)))

lemma sep_limit {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (h : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    (i : ℕ) (e : ∀ l, Fin i → E d l) :
    Tendsto (fun l => 3 / Real.sqrt (k_param d l:ℝ) + (2 * ((i:ℝ) * hopLoss d (R l) (K l) β) +
        (sepSmall i (k_param d l) (a l) (V d l) + total i (sepN i) (k_param d l)
          0 2 P 0 (avg d l β (med (sepRoot (e l)) (a l) (large d a l)))))) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have hq := Real.tendsto_sqrt_atTop.comp hk
  have hz := sep_a_zero hd sp ha'
  have hv : Tendsto (fun l => avg d l β (med (sepRoot (e l)) (a l) (large d a l))) atTop (𝓝 0) := by
    apply (medium_limit hd h (fun l => sepRoot (e l)) ha hz).congr'
    filter_upwards [ha'] with l hl
    rw [small,min_eq_left hl]
  have ht := total_limit hd i (sepN i) 0 2 P (tendsto_const_nhds (x:=(0:ℝ))) hv
  have ht' := (ht.sub (hv.const_mul 4)).sub
    ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop hq)
  simp only [add_sub_cancel_left, mul_zero, sub_zero, Function.comp_def] at ht'
  have hs := (hz.const_mul (i:ℝ)).add
    ((tendsto_const_nhds (x:=4*(i:ℝ)^2)).div_atTop hk)
  simpa only [sepSmall, mul_div_assoc, mul_zero, add_zero, Function.comp_def] using
    ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop hq).add
      (((hball.const_mul (i:ℝ)).const_mul 2).add (hs.add ht'))

private lemma sep_unappend {d l i : ℕ} (u v : Fin i → E d l) (f : (ℕ → ℝ) → ℝ) :
    sepObs (i:=i) (j:=i) rfl (Fin.append u v) f =
      (fun σ => f (ranks d l (σ * net d l i u)) * f (ranks d l (σ * net d l i v))) := by
  have hx : (Fin.append u v ∘ Fin.castAdd i) = u := by funext j; simp
  have hy : (Fin.append u v ∘ Fin.natAdd i) = v := funext (Fin.append_right u v)
  have hx' : (Fin.append u v ∘ Fin.cast rfl ∘ Fin.castAdd i) = u := hx
  have hy' : (Fin.append u v ∘ Fin.cast rfl ∘ Fin.natAdd i) = v := hy
  funext σ
  unfold sepObs leftNet rightNet
  rw [hx',hy']

theorem sep_approx {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hR : ∀ᶠ l in atTop, 8 ≤ R l)
    (hfit : ∀ᶠ l in atTop, 1 + (a l+1) * K l < R l)
    (hball : Tendsto (fun l => ((2 * R l + 1 : ℕ) : ℝ) ^ d *
      Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K l) atTop (𝓝 0))
    (i : ℕ) (f : (ℕ → ℝ) → ℝ) (hf : SymRankBasics.bl f) :
    ∃ B : ℕ → ℝ, (∀ l, |B l| ≤ 1) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop,
      ∀ e₁ e₂ : Fin i → E d l, PairSep d l (R l) (i+i) (Fin.append e₁ e₂) →
      |avg d l β (fun σ => f (ranks d l (σ * net d l i e₁)) *
        f (ranks d l (σ * net d l i e₂))) - B l| ≤ ε := by
  refine ⟨fun l => sepMean hd l (i+i) (R l) (a l) β f, fun l => sep_mean_bd hd l _ _ _ hβ hf,?_⟩
  intro ε hε
  let z (l : ℕ) : Fin i → E d l := fun _ => (0,⟨0,by omega⟩)
  apply eventual_all_choices (α:=fun l => Fin i → E d l) (fun l => ⟨z l⟩)
  intro u
  apply eventual_all_choices (α:=fun l => Fin i → E d l) (fun l => ⟨z l⟩)
  intro v
  have hlim := sep_limit hd h sp ha ha' (K:=K) (R:=R) hball (i+i)
    (fun l => Fin.append (u l) (v l))
  filter_upwards [sp,ha',hR,hfit,hlim.eventually (gt_mem_nhds hε)] with l hl hal hr ht he
  intro hp
  rw [← sep_unappend]
  exact (sep_finite hl hβ rfl hf hr hp ht hal (Nat.le_add_left _ _)).trans he.le

end
end Hide801
