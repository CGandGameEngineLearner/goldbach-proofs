import Conjectures.TriangleLogSaving.Gr07.Supply
import Conjectures.TriangleLogSaving.Gr07.Street
import Conjectures.TriangleLogSaving.Gr07.Revenue
import Conjectures.TriangleLogSaving.Gr07.ShapeLaw
import Conjectures.TriangleLogSaving.Gr07.Optimize
import Conjectures.TriangleLogSaving.Gr07.Contacts
import Conjectures.TriangleLogSaving.Gr07.AllWeights

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

open Crown
-- Assembly adapted from our GB04.
theorem conclude : (open scoped Classical in
∀ k : ℕ, 0 < k → ∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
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
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let r : ℝ := P.card
c*n ≤ r*L^((21:ℝ)/2) ∧ ∃ f t i : ℝ, opt E f t i ∧ r ≤ 20*(f-t) ∧ r ≤ 20*(t-i) ∧
∀ w, valid w → (∃ x ∈ E, 0 < w x) →
 (∃ C v, rep w C v) ∧ ∀ C v, rep w C v → k ≤ (C.filter fun j => v j < 0).card) := by
  intro k hk
  obtain ⟨c,hc,pick⟩ := supply k hk
  refine ⟨c/23,by positivity,?_⟩
  intro n₀
  obtain ⟨N,m,v,U,t,hn₀,eqk,h,hsize⟩ := pick n₀
  let n := spanN v
  let Z := board v U t
  let X := wide v Z
  let P := front n (S v) X
  let Q := front n (-S v) X
  let E := free n P Q
  let g := panel n v Z
  obtain ⟨hn,h23,hN,hpar⟩ := sideSizes h
  obtain ⟨hi,hpc,hP,hB,hD,hQ,hl,he,cover⟩ := street h (scatter h.toDry).1
  obtain ⟨cnt,wid,hco⟩ := size h
  have num : P.card = 2*(4*m+9) := hpc.trans (wid.trans (congrArg (2*·) cnt))
  have mP : m ≤ P.card := by omega
  have cv₀ : c/23 * n ≤ (P.card:ℝ)*log n^((21:ℝ)/2) := by
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.big; omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    rw [rate_eq] at hsize
    refine le_trans ?_ (le_trans hsize ?_)
    · linarith [mul_le_mul_of_nonneg_left nc hc.le]
    · gcongr
  have law := shapeLaw h hco E (Subset.refl _) hi hl he cover
  obtain ⟨pos,hs,bin,iso,hpair,four⟩ := contacts h hl
  have score := revenue h hl (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1)
  refine ⟨n,hn₀.trans hn,hN,hpar,?_⟩
  intro L I A B₀ U₀
  refine ⟨P,Q,hP,hB,hD,hQ,?_⟩
  intro E₀ M J opt valid cv ind Pz Ez ext₀ rep r
  have rr : r = 2*(4*(m:ℝ)+9) := by
    change (P.card:ℝ) = _
    exact_mod_cast num
  let p := (m:ℝ)+18
  have ho := optimize E B₀ J M g law pos hs bin iso hpair four p (by unfold p; positivity) score
  refine ⟨cv₀,2*p,3*p/2,p,ho,by unfold p; linarith,by unfold p; linarith,?_⟩
  intro w hw hw'
  obtain ⟨b,hb,hw''⟩ := (law w (fun x hx => (hw.1 x hx).1)).mp hw.2
  have e := allWeights (v:=v) (Z:=Z) (n:=n) (E:=E) hi h.ds (insert_nonempty _ _)
    (scatter h.toDry).2.1 hl b hb w hw'' hw'
  exact ⟨e.1,fun C u hu => eqk ▸ e.2 C u hu⟩
end OrbitH
