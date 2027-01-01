import Conjectures.TriangleLogSaving.Gl06.Supply
import Conjectures.TriangleLogSaving.Gl06.Revenue
import Conjectures.TriangleLogSaving.Gl06.Contacts
import Conjectures.TriangleLogSaving.Gl06.Scatter
import Conjectures.TriangleLogSaving.Gl06.Street
import Conjectures.TriangleLogSaving.Gl06.Rules
import Conjectures.TriangleLogSaving.Gl06.Profit

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

-- Apply the finite packing calculation to a separated sample.
theorem conclude : (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 1024 ≤ n ∧ Even n ∧
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∃ P Q : Finset ℕ, P ⊆ A ∧ P ∪ Q ⊆ B ∧ Disjoint Q A ∧
 (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧ c*n ≤ (P.card:ℝ)*L^11 ∧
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
∃ f t i : ℝ, opt E f t i ∧ c*P.card ≤ f-t ∧ c*P.card ≤ t-i) := by
  let c := min (gain/23) (1/4)
  have hgain := gain_pos
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c,cp,?_⟩
  intro n₀
  obtain ⟨m,hm⟩ := eventually_atTop.mp (supply.and (atScale.eventually_ge_atTop n₀))
  obtain ⟨hw,hm⟩ := hm (wheel*m) (Nat.le_mul_of_pos_left _ wp)
  obtain ⟨v,U,h,hval⟩ := hw (dvd_mul_right _ _)
  let N := scale*(wheel*m)
  let n := spanN v
  let Z := board v U
  let r : ℝ := Z.card
  let P := front n (S v) Z
  let Q := front n (-S v) Z
  let E := free n P Q
  let M := lag P Q
  let J := Icc 1 n
  let g := panel n v Z
  obtain ⟨hn,h23,h1024,hev⟩ := sideSizes h
  obtain ⟨ha,hc,hz,hd,hs,lo,iso⟩ := scatter h.toDry
  obtain ⟨hi,hpc,hP,hB,hD,hQ,hl,hh,he,cover⟩ := street h hz hd
  have hr : 0 < r := by
    unfold r Z
    rw [hc]
    positivity
  have val : c*n ≤ (P.card:ℝ) * Real.log n^11 := by
    have bn : 1000 ≤ N := h.big
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    have pc : U.card ≤ P.card := le_trans (Nat.le_add_right _ 9) (hc.symm.trans hpc.symm).le
    calc
      _ ≤ c * (23*N) := mul_le_mul_of_nonneg_left nc cp.le
      _ ≤ gain * N := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ)<23)).mp
          (min_le_left _ _)) nb.le
      _ ≤ (U.card:ℝ)*Real.log N^11 := hval
      _ ≤ _ := by gcongr
  refine ⟨n,hm.trans hn,h1024,hev,P,Q,hP,hB,hD,hQ,val,?_⟩
  obtain ⟨hpos,hbin,hiso,hpairs,hfour⟩ := contacts h.toDry hl lo iso
  have hsum : ∀ x ∈ E, ∑ i, g i x ≤ 2 := fun x _ => hs ((n:ℤ)-x)
  have law := shapeLaw h ha hi hl he cover
  obtain ⟨inj,fam,pr,tr,ok⟩ := rules E J M g law hpos hsum hbin hiso hpairs hfour
  obtain ⟨hv,h4⟩ := revenue h.toDry hc hh
  obtain ⟨hh',hw'⟩ := values E (Bset n) r g hbin hv h4
  obtain ⟨f,t,i,opt,l,u⟩ := profit E (Bset n) J M r hr
    (fun i => E.filter (fun x => g i.castSucc x = 1)) inj fam pr tr hh'
    ⟨fun x => ∑ i, (1/2:ℝ) * g i x,ok,hw'⟩
  have cr : c*P.card ≤ r/4 := by
    rw [show P.card = Z.card from hpc]
    calc
      _ ≤ (1/4:ℝ) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = r/4 := by ring
  exact ⟨f,t,i,opt,cr.trans l,cr.trans u⟩

end SpanG
