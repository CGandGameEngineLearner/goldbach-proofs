import Conjectures.TriangleLogSaving.Gq10.Shift
import Conjectures.TriangleLogSaving.Gq10.ShapeLaw
import Conjectures.TriangleLogSaving.Gq10.Revenue
import Conjectures.TriangleLogSaving.Gq10.Contacts
import Conjectures.TriangleLogSaving.Gq10.Scatter
import Conjectures.TriangleLogSaving.Gq10.Street
import Conjectures.TriangleLogSaving.Gq10.BRules
import Conjectures.TriangleLogSaving.Gq10.BProfit
import Conjectures.TriangleLogSaving.Gq10.Values

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology

open Crown
open EngineD

-- Adapted from our GQ05 and GL06, now with a central column and four disjoint main pools.
theorem conclude (sup : ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop,
    ∀ base : V, ValidBase T base → ∀ bad : ℕ → Prop,
    δ * (grid Var T wheel).card ≤ (((grid Var T wheel).filter (onTarget base bad)).card:ℝ) →
    let N := scale*T
    ∃ m : ℕ, ∃ v : V, ∃ U : USet, ∃ t : Picks, Ready N m v U t ∧
      a*N ≤ (m:ℝ)*Real.log N^7 ∧ bad (spanN v)) : (open scoped Classical in
∃ c : ℝ, 0 < c ∧
let good := fun n : ℕ =>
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
  c*n ≤ r*L^7 ∧ ∃ f t i : ℝ, opt E f t i ∧ c*r ≤ f-t ∧ c*r ≤ t-i
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1024 ≤ X →
let S := (Finset.Ico X (2*X)).filter Even
((@Finset.filter ℕ (fun n => ¬ good n) (fun _ => Classical.propDecidable _) S).card:ℝ) ≤ ε*S.card) := by
  obtain ⟨a,hgain,hsup⟩ := sup
  let c := min (a/23) (1/10)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro good
  apply averaged good
  intro δ hδ
  filter_upwards [hsup δ hδ] with T ht
  intro base hb
  by_contra! hdense
  obtain ⟨m,v,U,t₀,h,hval,hbad⟩ := ht base hb (fun n => ¬ good n) hdense.le
  apply hbad
  let N := scale*T
  let n := spanN v
  let Z := board v U t₀
  let r : ℝ := Z.card
  let P := front n (S v) Z
  let Q := front n (-S v) Z
  let E := free n P Q
  let M := lag P Q
  let J := Icc 1 n
  let g := panel n v Z
  obtain ⟨hn,h23,_,_⟩ := sideSizes h
  obtain ⟨hc,hd,hs,lo,iso⟩ := scatter h.toDry
  obtain ⟨hi,hpc,hP,hB,hD,hQ,hl,hh,he,cover⟩ := street h hd
  obtain ⟨hZ,hrev⟩ := revenue h.toDry hh
  change 4*m ≤ Z.card at hZ
  change P.card = Z.card at hpc
  have hlarge := h.large
  have hr : 0 < r := by unfold r; exact_mod_cast (show 0 < Z.card by omega)
  have val : c*n ≤ (P.card:ℝ) * Real.log n^7 := by
    have bn : 1000 ≤ N := h.big
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    have pc : m ≤ P.card := by omega
    calc
      _ ≤ a/23 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ a/23 * (23*N) := mul_le_mul_of_nonneg_left nc (by positivity)
      _ = a * N := by ring
      _ ≤ (m:ℝ)*Real.log N^7 := hval
      _ ≤ _ := by gcongr
  refine ⟨P,Q,hP,hB,hD,hQ,val,?_⟩
  obtain ⟨hpos,hbin,hiso,hpairs,hfour⟩ := contacts h.toDry hl lo iso
  have hsum : ∀ x ∈ E, ∑ i, g i x ≤ 2 := fun x _ => hs ((n:ℤ)-x)
  have law := shapeLaw h hZ hi hl he cover
  obtain ⟨inj,fam,pr,tr,ok⟩ := rules E J M g law hpos hsum hbin hiso hpairs hfour
  have hv (i : Fin 4) : 49*r/200 ≤ ∑ x ∈ E ∩ Bset n, g i x ∧
      (∑ x ∈ E ∩ Bset n, g i x) ≤ 51*r/200 := by
    have h1 : 4*(m:ℝ) ≤ r := by unfold r; exact_mod_cast hZ
    have h2 : r ≤ 4*(m:ℝ)+9 := by unfold r; exact_mod_cast hc
    have h3 : (1000:ℝ) ≤ m := by exact_mod_cast hlarge
    have h4 : (m:ℝ) ≤ ∑ x ∈ E ∩ Bset n, g i x ∧
        (∑ x ∈ E ∩ Bset n, g i x) ≤ (m:ℝ)+18 := hrev i
    constructor <;> linarith only [h1,h2,h3,h4]
  obtain ⟨hh',hw'⟩ := values E (Bset n) r g hbin (fun i => hv i.castSucc) (hv 3).1
  obtain ⟨f,t,i,opt,ll,u⟩ := profit E (Bset n) J M r hr
    (fun i => E.filter (fun x => g i.castSucc x = 1)) inj fam pr tr hh'
    ⟨fun x => ∑ i, (1/2:ℝ) * g i x,ok,hw'⟩
  have pc : (P.card:ℝ) = r := by unfold r; exact_mod_cast hpc
  have hgap : c * (P.card:ℝ) ≤ r/10 := by
    rw [pc]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by ring)
  exact ⟨f,t,i,opt,hgap.trans ll,hgap.trans u⟩

end DenseQ
