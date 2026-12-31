import Conjectures.TriangleLogSaving.Gb04.Supply
import Conjectures.TriangleLogSaving.Gb04.Street
import Conjectures.TriangleLogSaving.Gb04.Revenue
import Conjectures.TriangleLogSaving.Gb04.ShapeLaw
import Conjectures.TriangleLogSaving.Gb04.Optimize
import Conjectures.TriangleLogSaving.Gb04.Pair
import Conjectures.TriangleLogSaving.Gb04.ShowColumn

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReedK

open scoped Topology

open Crown
-- Assembly adapted from our GB03.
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
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
let r : ℝ := P.card
c*n ≤ r*L^((23:ℝ)/2) ∧
 ∃ f t i : ℝ, opt E f t i ∧ r ≤ 50*(f-t) ∧ r ≤ 50*(t-i) ∧ 2*t = 3*i ∧
 (∃ w, valid w ∧ val w = f ∧ pair w ∧
   ∀ u, valid u → val u = f → ∀ x ∈ E, u x = w x) ∧
 let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
 fam.card = 3 ∧ ∀ W ∈ fam, (∃ C v, rep (one W) C v) ∧
    ∀ C v, rep (one W) C v → k ≤ (C.filter fun j => v j < 0).card) := by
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
  have num : P.card = 2*(9*m+12) := hpc.trans (wid.trans (congrArg (2*·) cnt))
  have mP : m ≤ P.card := by omega
  have cv₀ : c/23 * n ≤ (P.card:ℝ)*log n^((23:ℝ)/2) := by
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.big; omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    rw [rate_eq] at hsize
    refine le_trans ?_ (le_trans hsize ?_)
    · linarith [mul_le_mul_of_nonneg_left nc hc.le]
    · gcongr
  have hm : (1000:ℝ) ≤ m := by exact_mod_cast h.large
  have law := shapeLaw h hco E (Subset.refl _) hi hl he cover
  obtain ⟨pos,bin,low,high,iso,ha,hb,hpair⟩ := contacts h hl
  have score := revenue h hl (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1)
  refine ⟨n,hn₀.trans hn,hN,hpar,?_⟩
  intro L I A B₀ U₀
  refine ⟨P,Q,hP,hB,hD,hQ,?_⟩
  intro E₀ M J opt valid val legal₀ one cv ind Pz Ez ext₀ rep tr pair r
  have rr : r = 2*(9*(m:ℝ)+12) := by
    change (P.card:ℝ) = _
    exact_mod_cast num
  obtain ⟨ho,hv,hf,hunique,hfam,hlegal⟩ :=
    optimize E B₀ J M g law pos bin low high iso ha hb hpair m hm score
  let w := fun x => (g 3 x + g 4 x)/2
  refine ⟨cv₀,(6*m+48)/2,3*(m+24)/2,m+24,ho,by linarith,by linarith,by ring,
     ⟨w,hv,hf,?_,hunique⟩,?_⟩
  · exact pairOK h hi hl cover w (fun _ _ => by unfold w g; ring)
  · intro fam
    refine ⟨hfam,?_⟩
    intro W hw
    obtain ⟨_,_,i,hind⟩ := hlegal W hw
    obtain ⟨a,b⟩ := transferColumn h hi hl W i hind
    exact ⟨a,fun C w hw => eqk ▸ b C w hw⟩

end ReedK
