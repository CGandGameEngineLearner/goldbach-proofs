import Conjectures.Goldbach.PoleLong.RadialPeak

/-! Conditions phrased only in terms of the geometry of the sample.
A reflection edge needs just one endpoint passing the product test. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial Filter
open scoped Classical

def outside (F : Finset ℕ) (p : ℕ) (T : Finset ℕ) :=
  F.filter fun i => ¬ ∃ a ∈ T, inBand value (value p) a i

theorem outside_pos {F : Finset ℕ} {p : ℕ} (hp : p ∈ F) (T : Finset ℕ) :
    1 ≤ (outside F p T).card := by
  apply card_pos.mpr
  refine ⟨p,mem_filter.mpr ⟨hp,?_⟩⟩
  rintro ⟨a,_,h₁,h₂⟩
  simp only [radius,sub_self,abs_zero] at h₁ h₂
  linarith

theorem outside_le (F : Finset ℕ) (p : ℕ) (g : Polynomial ℝ) :
    ∃ T ⊆ F, T.card ≤ g.natDegree ∧ separated value (value p) T ∧
      (outside F p T).card ≤ (large value (value p) g F).card := by
  obtain ⟨T,ht,hc,hs,hcov⟩ := small_cover value (value p) g F
  refine ⟨T,ht,hc,hs,card_le_card ?_⟩
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact Classical.byContradiction fun h' => h (hcov i hi h')

def narrow (n p : ℕ) : Prop :=
  ∃ q ∈ fibre n p, ∃ T ⊆ fibre n p, T.card ≤ deg n ∧ separated value (value p) T ∧
    ∃ U ⊆ fibre n p, U.card ≤ deg n ∧ separated value (value q) U ∧
      (outside (fibre n p) p T).card * (outside (fibre n p) q U).card < (9*cap n)^2

theorem narrow_of_blocked {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n)
    (hd : ¬canDrop n p) : narrow n p := by
  obtain ⟨g,hg,q,hq,h⟩ := peak_product hn hp hd
  obtain ⟨T,ht,htc,hts,hp'⟩ := outside_le (fibre n p) p g
  obtain ⟨U,hu,huc,hus,hq'⟩ := outside_le (fibre n p) q g
  exact ⟨q,hq,T,ht,htc.trans hg,hts,U,hu,huc.trans hg,hus,
    (Nat.mul_le_mul hp' hq').trans_lt h⟩

theorem failure_pair {n : ℕ} (hn : 93 ≤ n) (hf : ¬GoalAt n) :
    ∃ p ∈ central n, n-p ∈ central n ∧ narrow n p ∧ narrow n (n-p) := by
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_heavy_pair hn hf
  exact ⟨p,hp,hr,narrow_of_blocked hn hp h₁,narrow_of_blocked hn hr h₂⟩

theorem centre_bound {n p : ℕ} (h : narrow n p) :
    ∃ T ⊆ fibre n p, T.card ≤ deg n ∧ (outside (fibre n p) p T).card < (9*cap n)^2 := by
  obtain ⟨q,hq,T,ht,htc,_,U,_,_,_,hb⟩ := h
  exact ⟨T,ht,htc,(Nat.le_mul_of_pos_right _ (outside_pos hq U)).trans_lt hb⟩

theorem class_bound {n p : ℕ} (hp : p ∈ central n) (h : narrow n p) :
    ∃ q ∈ fibre n p, ∃ U ⊆ fibre n p, U.card ≤ deg n ∧
      (outside (fibre n p) q U).card < 9*cap n := by
  obtain ⟨q,hq,T,ht,htc,_,U,hu,huc,_,hb⟩ := h
  rcases lt_or_ge (outside (fibre n p) p T).card (9*cap n) with h₁|h₁
  · exact ⟨p,mem_fibre hp,T,ht,htc,h₁⟩
  refine ⟨q,hq,U,hu,huc,lt_of_not_ge fun h₂ => hb.not_ge ?_⟩
  rw [sq]
  exact Nat.mul_le_mul h₁ h₂

/-- This version pays only a linear cost in the degree, at the expense of
checking every possible centre in the class. -/
def broad (F : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ F, ∀ U ⊆ F, U.card ≤ deg n → 9*cap n ≤ (outside F q U).card

theorem goal_of_broad {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n →
      broad (fibre n p) n ∨ broad (fibre n (n-p)) n) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_pair hn hf
  rcases h p hp hr with h|h
  · obtain ⟨q,hq,U,hu,hc,hb⟩ := class_bound hp h₁
    exact hb.not_ge (h q hq U hu hc)
  · obtain ⟨q,hq,U,hu,hc,hb⟩ := class_bound hr h₂
    exact hb.not_ge (h q hq U hu hc)

theorem goal_of_centres {n : ℕ} (hn : 93 ≤ n)
    (h : ∀ p ∈ central n, n-p ∈ central n → ¬narrow n p ∨ ¬narrow n (n-p)) : GoalAt n := by
  by_contra hf
  obtain ⟨p,hp,hr,h₁,h₂⟩ := failure_pair hn hf
  exact (h p hp hr).elim (· h₁) (· h₂)

end HeckeShadow.Radial
