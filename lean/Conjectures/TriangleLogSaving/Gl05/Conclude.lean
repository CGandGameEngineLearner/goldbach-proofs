import Conjectures.TriangleLogSaving.Gl05.AlignG
import Conjectures.TriangleLogSaving.Gl05.Street
import Conjectures.TriangleLogSaving.Gl05.Supply
import Conjectures.TriangleLogSaving.Gl05.ShapeLaw
import Conjectures.TriangleLogSaving.Gl05.Revenue
import Conjectures.TriangleLogSaving.Gl05.Scatter
import Conjectures.TriangleLogSaving.Gl05.Contacts
import Conjectures.TriangleLogSaving.Gl05.Optimize

-- Adapted from our GQ03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open Crown

-- All seven translates are themselves supported on the reflected prime set.
-- This allows the same exact packing argument on either domain.
theorem lower : (open scoped Classical in
let pattern := fun (n : ℕ) (r : ℝ) =>
  let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
  let A := I.filter Nat.Prime
  let B := I.filter fun x => (n-x).Prime
  ∃ P : Finset ℕ, ∃ d u v : ℕ, P.Nonempty ∧ P ⊆ A ∧ 0 < d ∧ 0 < v ∧ v+2*d < u ∧
  let s := 2*u+d
  let Q := P.image fun x => x+s
  let D : Finset ℕ := {u,u+d,v,v+d,v+2*d,s-v,s-v-d,s-v-2*d}
  let E := D.biUnion fun t => P.image (fun x => x+t)
  let M := fun (d x : ℕ) =>
     ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
     ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
  let J := Finset.Icc 1 n
  let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
    let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
    let pack := fun t : Finset ℕ → ℝ =>
      (∀ W ∈ family, 0 ≤ t W) ∧
      (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
    let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
    let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
    (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
    (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
    (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
  (P.card:ℝ) = r ∧ P ∪ Q ∪ E ⊆ B ∧ Disjoint A (Q ∪ E) ∧ Disjoint Q E ∧
    opt E (4*r) (3*r) (2*r)
(∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
  ∃ r : ℝ, pattern n r ∧ c*n ≤ r*(Real.log n)^11)) := by
  obtain ⟨c,hc,pick⟩ := supply
  refine ⟨c/23,by positivity,?_⟩
  intro n₀
  obtain ⟨N,m,v,U,t,hn₀,h,hsize⟩ := pick n₀
  let n := spanN v
  let Z := board v U t
  let P := front n (S v) Z
  let Q := front n (-S v) Z
  let E := ((Z ×ˢ arms v).image fun p => face n (p.1+p.2))
  let B := Bset n
  let g := panel n v Z
  obtain ⟨hn,h23,hN,hpar⟩ := sideSizes h
  obtain ⟨_,hd,hs,lo,iso⟩ := scatter h.toDry
  obtain ⟨hi,hpc,hP,hB,hD,hQ,sub,hl,he,cover⟩ := street h hd
  have cnt := size h.toDry
  have mP : m ≤ P.card := by unfold P n Z; omega
  have val : c/23 * n ≤ (P.card:ℝ)*log n^11 := by
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.big; omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    refine le_trans ?_ (le_trans hsize ?_)
    · linarith [mul_le_mul_of_nonneg_left nc hc.le]
    · gcongr
  refine ⟨n,hn₀.trans hn,hN,hpar,P.card,?_,val⟩
  have pp : 0 < P.card := by have := h.large; omega
  have hr : 0 < (P.card:ℝ) := by positivity
  have hv := h.ds
  refine ⟨P,(2*R v).toNat,(999*R v).toNat,(896*R v).toNat,card_pos.mp pp,hP,
    by omega,by omega,by omega,?_⟩
  intro s Q₀ D₀ E₀ M J opt
  have ha := alignG h
  have eqQ : Q₀ = Q := ha.1
  have eqE : E₀ = E := ha.2
  change (P.card:ℝ) = P.card ∧ P ∪ Q₀ ∪ E₀ ⊆ B ∧ Disjoint (Aset n) (Q₀ ∪ E₀) ∧
    Disjoint Q₀ E₀ ∧ _
  refine ⟨rfl,by rw [eqQ,eqE]; exact hB,by rw [eqQ,eqE]; exact hD,by rw [eqQ,eqE]; exact hQ,?_⟩
  obtain ⟨pos,bin,isol,pair,four⟩ := contacts h.toDry hl lo iso
  have law := shapeLaw h cnt E sub hi hl he cover
  have opt' := optimize E B J (lag P Q) g law pos (fun x _ => hs ((n:ℤ)-x))
    bin isol pair four P.card hr (by
      intro i
      have ht : E ∩ B = E := inter_eq_left.mpr fun _ hx => hB (mem_union_right _ hx)
      rw [ht,show P.card = Z.card from hpc]
      exact revenue hl i)
  dsimp only [opt,M]
  simp only [eqQ,eqE]
  exact opt'

end PeakGL
