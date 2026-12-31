import Conjectures.TriangleLogSaving.Dn06.Pinned
import Conjectures.TriangleLogSaving.Dn06.Account
import Conjectures.TriangleLogSaving.Dn06.Collect
import Conjectures.TriangleLogSaving.Dn03.ForkSound

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma edge_unique {j h a z : ℕ} (he : links h a z)
    (jz : (j = a ∧ forces z) ∨ (j = z ∧ forces a))
    (hr : restricted h a a) : reads j h ∧ C A h = 1 := by
  have only (x y : ℕ) (hx : links h x y) : x = a ∧ y = z := by
    have hx' := or_self_iff.mp (hr x y hx)
    exact ⟨hx',hx.2.2.symm.trans (by rw [hx'];exact he.2.2)⟩
  exact ⟨probe he jz (fun x y hxy => .inl (only x y hxy)),singleton he only⟩

lemma edge_other {j h a z e v : ℕ} (he : links h a z)
    (jz : (j = a ∧ forces z) ∨ (j = z ∧ forces a))
    (hr : restricted h a e) (hv : (e+h) % k = v)
    (fe : forces e) (fv : forces v) : reads j h := by
  apply probe he jz
  intro x y hxy
  rcases hr x y hxy with rfl|rfl
  · exact .inl ⟨rfl,hxy.2.2.symm.trans he.2.2⟩
  · exact .inr ⟨fe, (hxy.2.2.symm.trans hv).symm ▸ fv⟩

lemma limit_inequality (S T : Finset ℕ) (hs : S ⊆ A) (ht : T ⊆ A) (h : same S T) :
    2 * Nat.dist (G S) (G T) ≤ (target.toFinset ∩ U S T).card := by
  apply bill hs ht h
  intro j hj hc
  apply discharge hs ht h discharged hj hc
  have hja := ForkCert.active hs ht hj
  apply certified_cost (mem_range.mp (mem_filter.mp hja).1)
  rcases source mate checkedRows fork_sound hs ht h hj hc with a|b|⟨i,hi,he⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (sw6038129 checkedRows j hja i hi he))

def inRange (xs : List ℕ) :=
  xs.all fun h => decide (1 ≤ h ∧ h ≤ k/2)

lemma range_ok {xs : List ℕ} (h : inRange xs = true) :
    xs.toFinset ⊆ Icc 1 (k/2) := by
  intro y hy
  exact mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp h y (List.mem_toFinset.mp hy)))

end JDN
end
