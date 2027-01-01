import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Scalar
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Induct
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Refine
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateSafe

noncomputable section
namespace FTOD.CD
open Filter Finset Matrix NormedSpace Press Equiv
open scoped Classical Topology
variable {I J Ω U : Type} [Fintype I] [Fintype J] [Fintype Ω] [Fintype U]
variable {l : ℕ} {β t ε d : ℝ}

lemma scalar_done : ScalarStep := by
  intro I inst hn ε he
  exact scalar hn he

lemma change_distribution {w : Ω → ℝ} {v : U → ℝ} {f : U → J → ℝ} {g : Ω → U}
    (h : ∀ F : U → ℝ, (∑ u, w u * F (g u)) = ∑ a, v a * F a)
    (hc : Calm v f ε d) : Calm w (fun u => f (g u)) ε d := by
  intro c h'
  have hm (j : J) : mu w (fun u => f (g u)) j = mu v f j := h (fun a => f a j)
  simp only [hm]
  exact (h (fun a => Real.exp (d * ∑ j, c j * (f a j - mu v f j)))).le.trans (hc c h')

lemma glued_step {η D : ℝ}
    (h : ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (w : Ω → ℝ) (y : Ω → J → I → Bool)
      (χ : Ω → J → ℝ) {t : ℝ}, 0 < t → t ≤ 1 → (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
      (∀ u j, |χ u j| ≤ 1) → Safe w y χ →
      (∀ A : Finset I, A ≠ univ → Calm w (fun u j => up A (y u j)) η (d*t)) →
      Calm w χ ε (D*t))
    {w : Ω → ℝ} {v : U → ℝ} {y : Ω → J → I → Bool} {z : U → J → I → Bool}
    {χ : Ω → J → ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u, w u) = 1) (hχ : ∀ u j, |χ u j| ≤ 1)
    (hsafe : Safe w y χ) (hr : Refines w y v z) (hv : ∀ u, 0 ≤ v u)
    (hc : ∀ A : Finset I, Calm v (fun u j => up A (z u j)) η (d*t)) :
    Calm w χ ε (D*t) := by
  have h1 : ∑ a, glue w y v z a = 1 := by
    simpa only [mul_one,hw1] using ident hw hr (fun _ => 1)
  have hg (A : Finset I) : Calm (glue w y v z) (fun a j => up A (z a.2 j)) η (d*t) :=
    change_distribution (g:=Prod.snd) (f:=fun u j => up A (z u j)) (marginal hv hr) (hc A)
  have H := h (glue w y v z) (fun a => z a.2) (fun a => χ a.1) ht ht'
    (glue_nneg hw hv) h1 (fun u j => hχ u.1 j) (safe_glue hw hr hsafe) (fun A _ => hg A)
  intro c hh
  have hm (j : J) : mu (glue w y v z) (fun a => χ a.1) j = mu w χ j :=
    ident hw hr (fun u => χ u j)
  specialize H c hh
  simp only [hm] at H
  exact (ident hw hr (fun u => Real.exp (D*t * ∑ j, c j * (χ u j - mu w χ j)))).symm.le.trans H

lemma cost_glue (hs : ScalarStep) (hn : 2 ≤ Fintype.card I) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧
    ∀ {l : ℕ} {β t : ℝ} {J : Type} [Fintype J] (e : J → I → X l),
    Function.Injective (Function.uncurry e) → 0 < β → 0 < t → t ≤ 1 →
    ∀ {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {y : Ω → J → I → Bool} {χ : Ω → J → ℝ},
      (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 → (∀ u j, |χ u j| ≤ 1) → Safe w y χ →
      Refines w y (diagLaw l β t) (fun u j i => u (e j i)) →
      Calm w χ ε (D*t) := by
  have hu : SafeStep := by intro I J ii jj l e hf hk β t hb ht;exact Gate.safe_up e hf hk hb ht
  obtain ⟨η,hη,hD⟩ := hs hn he
  have aux : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ A : Finset I, UnitCost A η v := by
    refine eventually_all.mpr fun A => ?_
    obtain ⟨d,hd,hc⟩ := cost_cap hs hu A.card A (by rw [Fintype.card_coe]) η hη
    exact below_unit hd hc
  obtain ⟨d,hd,hc⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and aux).exists
  obtain ⟨D,hpos,h⟩ := hD d hd
  refine ⟨D,hpos,?_⟩
  intro l β t J it e hf hb ht ht' Ω io w y χ hw hw1 hχ hsafe hr
  exact glued_step h ht ht' hw hw1 hχ hsafe hr (Disc.mass_nonneg hb t)
    (fun A => low_pattern A (hc A) e hf hb ht ht')

def Instrument : Prop := ∀ {l : ℕ} {I J : Type} [Fintype I] [Fintype J] (e : J → I → X l),
    Function.Injective (Function.uncurry e) → 2 ≤ Fintype.card I →
    ∀ {β t : ℝ}, 0 < β → 0 < t → ∀ ρ : J → Perm (X l),
    (∀ j x, x ∉ Set.range (e j) → ρ j x = x) →
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ),
    (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u j, |χ u j| ≤ 1) ∧ Safe w y χ ∧
    Refines w y (diagLaw l β t) (fun u j i => u (e j i)) ∧
    (∀ v : ℝ, (∑ u, w u * Real.exp (v * ∑ j, χ u j)) =
      Axis.mean l β t (exp (v • ∑ j, CD.sym (ρ j))))

lemma center_sum {w : Ω → ℝ} (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u,w u) = 1) {χ : Ω → J → ℝ} (hc : Calm w χ ε d) :
    Real.log (∑ u, w u * Real.exp (d * ∑ j, χ u j)) +
    Real.log (∑ u, w u * Real.exp (-d * ∑ j, χ u j)) ≤
      2*ε*d*Fintype.card J := by
  have h (a : ℝ) (ha : |a| ≤ 1) :
      Real.log (∑ u, w u * Real.exp (a*d * ∑ j, χ u j)) ≤
      ε*d*Fintype.card J + a*d*(∑ j, mu w χ j) := by
    apply (Real.log_le_iff_le_exp (signPart_pos w χ hw hw1 _)).mpr
    rw [Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc (fun _ => a) (fun _ => ha)) (Real.exp_pos _).le)
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun u _ => by
      rw [mul_assoc (w u),← Real.exp_add,← Finset.mul_sum,sum_sub_distrib]
      congr 2
      ring)
  have ha := h 1 (by norm_num)
  have hb := h (-1) (by norm_num)
  simp only [one_mul,neg_one_mul] at ha hb
  linarith only [ha,hb]

lemma log_cost (hs : ScalarStep) (hi : Instrument) {I : Type} [Fintype I]
    (hn : 2 ≤ Fintype.card I) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {l : ℕ} {β t : ℝ} {J : Type} [Fintype J]
      (e : J → I → X l), Function.Injective (Function.uncurry e) → 0 < β → 0 < t → t ≤ 1 →
      ∀ ρ : J → Perm (X l), (∀ j x, x ∉ Set.range (e j) → ρ j x = x) →
      Real.log (Axis.mean l β t (exp ((d*t) • ∑ j, CD.sym (ρ j)))) +
      Real.log (Axis.mean l β t (exp ((-(d*t)) • ∑ j, CD.sym (ρ j)))) ≤
        2*ε*(d*t)*Fintype.card J := by
  obtain ⟨d,hd,hc⟩ := cost_glue hs hn he
  refine ⟨d,hd,?_⟩
  intro l β t J it e hf hb ht ht' ρ hρ
  obtain ⟨Ω,io,w,y,χ,hw,hw1,hχ,hf',hr,heq⟩ := hi e hf hn hb ht ρ hρ
  have h := hc e hf hb ht ht' hw hw1 hχ hf' hr
  rw [← heq,← heq]
  exact center_sum hw hw1 h

end FTOD.CD
