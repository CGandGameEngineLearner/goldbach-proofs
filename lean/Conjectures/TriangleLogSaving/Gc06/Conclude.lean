import Conjectures.TriangleLogSaving.Gc06.Supply
import Conjectures.TriangleLogSaving.Gc06.ShapeLaw
import Conjectures.TriangleLogSaving.Gc06.Revenue
import Conjectures.TriangleLogSaving.Gc06.Contact
import Conjectures.TriangleLogSaving.Gc06.Optimize
import Conjectures.TriangleLogSaving.Gc06.Pair
import Conjectures.TriangleLogSaving.Gc06.Rep

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open Crown
-- Final assembly with the signed row and cube construction.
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
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let cost := fun (S : Fin 4 → Finset ℕ) (b : ℕ) =>
 ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
   ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0
let tables := fun (S : Fin 4 → Finset ℕ) =>
 S 3 = P ∧ S 0 ∈ fam ∧ S 1 ∈ fam ∧ S 2 ∈ fam ∧ S 0 ≠ S 1 ∧ S 1 ≠ S 2 ∧ S 0 ≠ S 2
let r : ℝ := P.card
c*n ≤ r*L^((7:ℝ)*8^k+1/2) ∧
 ∃ f t i : ℝ, opt E f t i ∧ c*r ≤ f-t ∧ c*r ≤ t-i ∧ 2*t = 3*i ∧
(∃ w, valid w ∧ val w = f ∧ pair w ∧
   ∀ u, valid u → val u = f → ∀ x ∈ E, u x = w x) ∧
 fam.card = 3 ∧ (∀ W ∈ fam, ∃ C a, rep (one W) C a) ∧
 ∃ S, tables S ∧ ∀ b : ℕ, cost S b ↔ 3*2^k ≤ b) := by
  intro k hk
  obtain ⟨c,hc,make⟩ := supply k hk
  let δ := min (c/23) (1/40)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro n₀
  obtain ⟨N,m,v,hN,h,hsize⟩ := make n₀
  obtain ⟨hn,h23,h1024,hpar,_,_,ha,hb,hd,hq,_⟩ := street h
  obtain ⟨p,q,hmp,h5,h20,hcard,hw⟩ := revenue h
  have hp : 0 < p := (Nat.cast_pos.mpr (show 0 < m by have := h.large; omega)).trans_le hmp
  obtain ⟨non,binary,h2,h3,iso,twice⟩ := contacts h
  have hc0 : δ*(v.n:ℝ) ≤ v.P.card*(log v.n)^((7:ℝ)*8^k+1/2) := by
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.ran.big; omega)
    have nc : (v.n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log v.n := Real.log_le_log nb (by exact_mod_cast hn)
    refine le_trans ?_ (le_trans hsize ?_)
    · have := mul_le_mul_of_nonneg_right (show δ ≤ c/23 from min_le_left _ _) (Nat.cast_nonneg v.n)
      linarith [mul_le_mul_of_nonneg_left nc hc.le]
    · gcongr
  refine ⟨v.n,hN.trans hn,h1024,hpar,?_⟩
  intro L I A B U
  refine ⟨v.P,v.Q,ha,hb,hd,hq,?_⟩
  intro E M J opt valid val legal one cv ind Pz Ez ext rep tr pair fam cost tables r
  obtain ⟨ho,hv,hval,hu,hfam,all,each⟩ := optimize v.E (Bset v.n) (Icc 1 v.n)
    (lag v.P v.Q) v.panel (shapeLaw h) non binary h2 h3 iso twice p q hp (by linarith) hw
  have hle : δ*r ≤ p/2 := by
    change δ*(v.P.card:ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right (show δ ≤ 1/40 from min_le_right _ _) (Nat.cast_nonneg v.P.card)]
  refine ⟨hc0,q/2,3*p/2,p,ho,by linarith,by linarith,by ring,
    ⟨_,hv,hval,pairOK hk h,hu⟩,hfam,?_,?_⟩
  · intro W hW
    obtain ⟨i,hi⟩ := all W hW
    have ws : W ⊆ E := (mem_powerset.mp (mem_filter.mp hW).1)
    have we : ∀ x, x ∈ W ↔ x ∈ v.E ∧ v.panel i.castSucc x = 1 := by
      intro x
      constructor
      · intro hx
        exact ⟨ws hx,(hi x (ws hx)).symm.trans (ite_eq_left hx)⟩
      · rintro ⟨hx,he⟩
        by_contra hx'
        simpa [he,hx'] using hi x hx
    exact represent h i W ws ((realTable h).2 i W we)
  choose W hW hw' using each
  have hinj : Function.Injective W := by
    intro i j he
    obtain ⟨x,hx,hg⟩ := iso i.castSucc
    have hx' : x ∈ W i := (hw' i x).mpr ⟨hx,by simp [hg]⟩
    rw [he] at hx'
    have hv' := ((hw' j x).mp hx').2
    by_contra hij
    simp [hg,Ne.symm hij] at hv'
  let T : Fin 4 → Finset ℕ := ![W 0,W 1,W 2,v.P]
  refine ⟨T,⟨rfl,hW 0,hW 1,hW 2,hinj.ne (by decide : (0:Fin 3) ≠ 1),
    hinj.ne (by decide : (1:Fin 3) ≠ 2),hinj.ne (by decide : (0:Fin 3) ≠ 2)⟩,?_⟩
  obtain ⟨_,ds,_⟩ := spatial h.toDry
  have ht (i : Fin 4) : tableSum v i (T i) := by
    fin_cases i
    · exact (realTable h).2 0 _ (hw' 0)
    · exact (realTable h).2 1 _ (hw' 1)
    · exact (realTable h).2 2 _ (hw' 2)
    · exact (realTable h).1
  exact costLaw v h.hs (insert_nonempty _ _) ds T ht
end TileC
