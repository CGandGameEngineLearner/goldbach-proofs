import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SBit
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SJ

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
variable {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S P A : W → Perm (X d l)} {g : W → ℝ} {D : E d l → ℝ} {z δ β : ℝ}
  {v u : Fin r → X d l} {s c : ℕ}

def tag (u v : Fin r → X d l) (π : Perm (X d l)) : ℝ := if π ∘ u = v then 1 else 0

lemma tag_le (u v : Fin r → X d l) (π : Perm (X d l)) : |tag u v π| ≤ 1 := by
  unfold tag
  split <;> norm_num

def mark (u v : Fin r → X d l) (P : W → Perm (X d l)) (g : W → ℝ) :=
  fun w => g w * tag u v (P w)

lemma mark_bound (hm : ∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (P w)))
    (hg : TestBound g) (u v : Fin r → X d l) : TestBound (mark u v P g) :=
  ⟨hg.1.mul (hm _),test_mul (S:=P) hg (tag_le u v)⟩

lemma lift_visible {α ι : Type} (R : W → α) (H : W → ι)
    (hg : TestBound g) (hv : ∀ x y, R x = R y → H x = H y → g x = g y) :
    ∃ f : α → ι → ℝ, (∀ a j, |f a j| ≤ 1) ∧ ∀ w, f (R w) (H w) = g w := by
  have h (a : α) (j : ι) : ∃ z : ℝ, |z| ≤ 1 ∧ ∀ w, R w = a → H w = j → z = g w := by
    by_cases he : ∃ w, R w = a ∧ H w = j
    · obtain ⟨x,hx,hj⟩ := he
      exact ⟨g x,hg.2 x,fun w hw hw' => hv _ _ (hx.trans hw.symm) (hj.trans hw'.symm)⟩
    exact ⟨0,by norm_num,fun w hw hw' => (he ⟨w,hw,hw'⟩).elim⟩
  choose f hf hfe using h
  exact ⟨f,hf,fun w => hfe _ _ w rfl rfl⟩

lemma med_int (hs : Law β ρ S) (v : Fin r → X d l) (s c : ℕ) :
    Integrable (fun w => med v s c (S w)) ρ := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun σ => ‖med v s c σ‖)).bddAbove
  exact Integrable.of_bound (hs (med v s c)).1.aestronglyMeasurable B
    (ae_of_all _ (fun w => hB ⟨S w,rfl⟩))

def penalty (r s d : ℕ) (δ z : ℝ) :=
  (Fintype.card (Code r s) : ℝ) * δ + ((r*(s+1)*(2*d) : ℕ) : ℝ) * (z*2)

set_option maxHeartbeats 400000 in
lemma tag_shift (hs : Law β ρ S) (hg : TestBound g)
    (he : ∀ w, S w = P w * A w * (P w)⁻¹)
    (hm : ∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (P w)))
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ z) (hz : 0 ≤ z) (hn : ∑ i, D i = 1)
    (hsc : s ≤ c) (R : W → Fin k → ℕ) (hR : Measurable R)
    (hv : ∀ x y, R x = R y → J u c (A x) = J u c (A y) → g x = g y)
    (hS : ∀ h : W → ℝ, TestBound h → (∀ x y, R x = R y → h x = h y) →
      ∀ H : Perm (X d l) → ℝ, (∀ p, |H p| ≤ 1) →
        Shift ρ S (fun w => h w * H (P w)) D δ)
    (v : Fin r → X d l) :
    Shift ρ S (mark u v P g) D (penalty r s d δ z + 4 * avg d l β (med v s c)) := by
  obtain ⟨f,hf,hfe⟩ := lift_visible R (fun w => J u c (A w)) hg hv
  let G (i : Code r s) (w : W) := f (R w) (unpack i)
  have hG (i) : TestBound (G i) :=
    ⟨(measurable_of_countable (fun t => f t (unpack i))).comp hR,fun _ => hf _ _⟩
  have hsg (i) : Shift ρ S (mark u v P (G i)) D δ :=
    hS (G i) (hG i) (fun x y hxy => congrArg (fun t => f t (unpack i)) hxy)
      (tag u v) (tag_le u v)
  let M (w) := 2 * med v s c (S w)
  have hM : Integrable M ρ := (med_int hs v s c).const_mul _
  have hM' (w) :
      |mark u v P g w - mark u v P (G (code v s (S w))) w| ≤ M w := by
    have hnn : 0 ≤ M w := mul_nonneg (by norm_num) (med_nn _ _ _ _)
    by_cases hw : ∃ i, s < gap v (S w) i ∧ gap v (S w) i ≤ c
    · obtain ⟨i,hi,hi'⟩ := hw
      refine (abs_sub _ _).trans ((add_le_add ((mark_bound hm hg u v).2 w)
        ((mark_bound hm (hG _) u v).2 w)).trans ?_)
      unfold M
      linarith only [med_one i hi hi']
    have hJ : J v s (S w) = J v c (S w) := by
      have hh (i) : gap v (S w) i ≤ c ↔ gap v (S w) i ≤ s :=
        ⟨fun hc => le_of_not_gt fun hi => hw ⟨i,hi,hc⟩,fun h => h.trans hsc⟩
      funext i j
      simp only [J,hh]
    by_cases h : P w ∘ u = v
    · have hj : unpack (code v s (S w)) = J u c (A w) :=
        hJ.trans (by rw [← h,he]; exact jconj ..)
      simpa only [mark,G,hj,hfe,sub_self,abs_zero] using hnn
    simpa only [mark,tag,ite_eq_right h,mul_zero,sub_self,abs_zero] using hnn
  have hx := bit_shift hs (mark_bound hm hg u v) hD hz hn (φ:=code v s) (N:=r*(s+1)*(2*d)) (fun σ => by convert jcard v s σ using 3)
    (fun i => mark u v P (G i)) (fun i => mark_bound hm (hG i) u v) hsg hM hM'
  have hi : (∫ w, M w ∂ρ) = 2 * avg d l β (med v s c) := by
    unfold M
    rw [integral_const_mul,(hs (med v s c)).2]
  rw [hi] at hx
  convert hx using 1
  unfold penalty
  ring

end
end Mask847
