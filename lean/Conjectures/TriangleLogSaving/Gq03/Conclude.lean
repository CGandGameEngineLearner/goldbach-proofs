import Conjectures.TriangleLogSaving.Gq03.Street
import Conjectures.TriangleLogSaving.Gq03.Supply
import Conjectures.TriangleLogSaving.Gq03.ShapeLaw
import Conjectures.TriangleLogSaving.Gq03.Revenue
import Conjectures.TriangleLogSaving.Gq03.Scatter
import Conjectures.TriangleLogSaving.Gq03.Contacts
import Conjectures.TriangleLogSaving.Gq03.Optimize

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace StarAP

open scoped Topology

open Crown

-- All seven translates are themselves supported on the reflected prime set.
-- This allows the same exact packing argument on either domain.
theorem conclude : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∃ P Q : Finset ℕ, P ⊆ A ∧ P ∪ Q ⊆ B ∧ Disjoint Q A ∧
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
let E := U \ (A ∪ P ∪ Q)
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
let r : ℝ := P.card
c*n ≤ r*L^10 ∧ opt E (7*r/2) (5*r/2) (2*r) ∧ opt (E ∩ B) (7*r/2) (5*r/2) (2*r)) := by
  obtain ⟨c,hc,pick⟩ := supply
  refine ⟨c/23,by positivity,?_⟩
  intro n₀
  obtain ⟨N,m,v,U,t,hn₀,h,hsize⟩ := pick n₀
  let n := spanN v
  let Z := board v U t
  let P := front n (S v) Z
  let Q := front n (-S v) Z
  let E := free n P Q
  let B := Bset n
  let g := panel n v Z
  obtain ⟨hn,h23,hN,hpar⟩ := sideSizes h
  obtain ⟨_,hd,hs,lo,iso⟩ := scatter h.toDry
  obtain ⟨hi,hpc,hP,hB,hD,hQ,hl,he,cover⟩ := street h hd
  have cnt := size h.toDry
  have mP : m ≤ P.card := by unfold P n Z; omega
  have val : c/23 * n ≤ (P.card:ℝ)*log n^10 := by
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.big; omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    refine le_trans ?_ (le_trans hsize ?_)
    · linarith [mul_le_mul_of_nonneg_left nc hc.le]
    · gcongr
  refine ⟨n,hn₀.trans hn,hN,hpar,?_⟩
  intro L I A B₀ U₀
  refine ⟨P,Q,hP,hB,hD,hQ,?_⟩
  intro E₀ M J opt r
  refine ⟨val,?_⟩
  have hr : 0 < r := by
    have hm := h.large
    have pp : 0 < P.card := by omega
    exact (Nat.cast_pos.mpr pp : (0:ℝ)<P.card)
  have le {I J : Finset ℕ} (sub : I ⊆ J) : mirror n I ⊆ mirror n J := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,sub hx,rfl⟩
  have run (T : Finset ℕ) (sub : T ⊆ E) (inc : E ∩ B ⊆ T) :
      opt T (7*r/2) (5*r/2) (2*r) := by
    have lift : ∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n T :=
      fun x hx d hd => le inc (hl x hx d hd)
    obtain ⟨pos,bin,isol,pair,four⟩ := contacts h.toDry lift lo iso
    have law := shapeLaw h cnt T sub hi lift (fun _ hx => he _ (le sub hx))
      (fun d ha => cover d fun x hx => le sub (ha x hx))
    refine optimize T B J M g law pos (fun x _ => hs ((n:ℤ)-x)) bin isol pair four r hr ?_
    intro i
    have ht : T ∩ B = E ∩ B := by
      ext x
      exact ⟨fun hx => mem_inter.mpr ⟨sub (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩,
        fun hx => mem_inter.mpr ⟨inc hx,(mem_inter.mp hx).2⟩⟩
    rw [ht]
    have rp : r = (Z.card:ℝ) := Nat.cast_inj.mpr hpc
    rw [rp]
    exact revenue hl i
  exact ⟨run E (Subset.refl _) inter_subset_left,
    run (E ∩ B) inter_subset_left (Subset.refl _)⟩

end StarAP
