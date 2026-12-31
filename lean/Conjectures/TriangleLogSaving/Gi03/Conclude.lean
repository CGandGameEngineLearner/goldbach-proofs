import Conjectures.TriangleLogSaving.Gi03.Floor
import Conjectures.TriangleLogSaving.Gi03.Track
import Conjectures.TriangleLogSaving.Gi03.Counts
import Conjectures.TriangleLogSaving.Gi03.Deviation

noncomputable section
namespace GIB
open Filter Finset FB11
open scoped Classical

def failed (c : ℝ) (n : ℕ) : Prop :=
  ((hits (early n) n).card:ℝ)*(Real.log n)^2 < c*n ∨
  6*(hits (early n) n).card < 5*(hits (late n) n).card ∨
  8*(hits (early n) n).card < 25*(hits (comp n) n).card

def onRows (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4

theorem late_eq (n : ℕ) : (onRows n).filter (fun a => n^2 < a.1^5) = hits (late n) n := by
  ext a
  simp only [onRows,hits,late,rows,mem_filter]
  tauto

theorem early_eq (n : ℕ) : (onRows n).filter (fun a => a.1^5 ≤ n^2) = hits (early n) n := by
  ext a
  simp only [onRows,hits,early,rows,mem_filter]
  tauto

theorem comp_eq (n : ℕ) :
    (hits (early n) n).filter (fun a => ¬ a.2.Prime) = hits (comp n) n := by
  ext a
  simp only [hits,comp,mem_filter]
  tauto

private theorem combine {A B C D T : Finset ℕ} {a : ℝ}
    (h : T ⊆ A ∪ B ∪ (C ∪ D))
    (hA : (A.card:ℝ) ≤ a) (hB : (B.card:ℝ) ≤ a)
    (hC : (C.card:ℝ) ≤ a) (hD : (D.card:ℝ) ≤ a) :
    (T.card:ℝ) ≤ 4*a := by
  have htot := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D)))
  have ht : (T.card:ℝ) ≤ (A.card+B.card:ℝ) + (C.card+D.card:ℝ) := by exact_mod_cast htot
  linarith only [hA,hB,hC,hD,ht]

private lemma exc_le {X Y n : ℕ} {s : ℕ → Rows} {d t : ℝ}
    (hn : n ∈ J X Y) (h : n ∉ exc s d t X Y) :
    |actual (s n) n - d*(proxy X Y n).re| ≤ t*X/L X :=
  le_of_not_gt fun hx => h (mem_filter.mpr ⟨hn,hx⟩)

theorem solve (hg : Grh) : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
      (((J X Y).filter (failed c)).card:ℝ) ≤ ε * H X := by
  obtain ⟨c,hc,t,ht,hgood⟩ := counts pos_bound
  obtain ⟨he,hu,hd⟩ := tracks_all pos_bound
  refine ⟨c,hc,fun ε hε => ?_⟩
  have hh : 0 < ε/4 := by positivity
  filter_upwards [hgood,floor_bound (ε/4) hh,exception_small hg (.inl rfl) he ht hh,
    exception_small hg (.inr (.inl rfl)) hu ht hh,exception_small hg (.inr (.inr rfl)) hd ht hh]
    with X hgX hf hE hU hD
  intro Y hv
  refine le_trans (combine ?_ (hf Y hv) (hE Y hv) (hU Y hv) (hD Y hv)) (by linarith)
  intro n hn
  obtain ⟨hn,hbad⟩ := mem_filter.mp hn
  by_contra hn'
  simp only [mem_union,not_or] at hn'
  have hz : (X:ℝ)/(20*L X) ≤ (proxy X Y n).re :=
    le_of_not_gt fun h => hn'.1.1 (mem_filter.mpr ⟨hn,h⟩)
  obtain ⟨gE,gU,gD⟩ := hgX Y hv n hn _ hz (exc_le hn hn'.1.2)
    (exc_le hn hn'.2.1) (exc_le hn hn'.2.2)
  rcases hbad with h|h|h
  · exact h.not_ge gE
  · exact h.not_ge gU
  · exact h.not_ge gD

end GIB
end
