import Conjectures.TriangleLogSaving.Gr06.ShapeLaw
import Conjectures.TriangleLogSaving.Gr06.Revenue
import Conjectures.TriangleLogSaving.Gr06.Contacts
import Conjectures.TriangleLogSaving.Gr06.Scatter
import Conjectures.TriangleLogSaving.Gr06.Street
import Conjectures.TriangleLogSaving.Gr06.BRules
import Conjectures.TriangleLogSaving.Gr06.BProfit
import Conjectures.TriangleLogSaving.Gr06.Values
import Conjectures.TriangleLogSaving.Gr06.Quant

-- Adapted from our GQ05 Conclude.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

-- Adapted from our GL06, now with a central column and four disjoint main pools.
theorem conclude (supply : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ m : ℕ, ∃ v v' : V, ∃ U : USet, ∃ t : Picks, Both N m v v' U t ∧ a*N ≤ (m:ℝ)*Real.log N^10) : (open scoped Classical in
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
c*n ≤ r*L^10 ∧ ∃ f t i : ℝ, opt E f t i ∧ r ≤ 20*(f-t) ∧ r ≤ 20*(t-i) ∧
∀ w, valid w → (∃ x ∈ E, 0 < w x) → ¬ ∃ C v, rep w C v) := by
  have wheelPos : 0 < wheel := by
    exact prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  obtain ⟨a,hgain,hsup⟩ := supply
  refine ⟨a/23,by positivity,?_⟩
  intro n₀
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hsup.and (atScale.eventually_ge_atTop n₀))
  obtain ⟨hw,hm⟩ := hl (wheel*l) (Nat.le_mul_of_pos_left _ wheelPos)
  obtain ⟨m,v,v',U,t₀,h,hval⟩ := hw (dvd_mul_right _ _)
  let N := scale*(wheel*l)
  let n := spanN v
  let Z := board v U t₀
  let r : ℝ := Z.card
  let P := twin n (S v) (S v') Z
  let Q := twin n (-S v) (-S v') Z
  let E := free n P Q
  let M := lag P Q
  let J := Icc 1 n
  let g := panel n v Z
  obtain ⟨hn,h23,h1024,hev⟩ := sideSizes h.toReady
  obtain ⟨hc,hd,hs,lo,iso⟩ := scatter h.toReady.toDry
  obtain ⟨hi,hi',hP,hB,hD,hQ,hl,hh,he,cover⟩ := street h hd (scatter h.second.toDry).2.1
  obtain ⟨hZ,hrev⟩ := revenue h.toReady.toDry hh
  change 4*m ≤ Z.card at hZ
  obtain ⟨hpc,law,norep⟩ := shapeLaw h hZ hi hi' hl he cover
  change P.card = 2 * Z.card at hpc
  have hlarge := h.large
  have hr : 0 < r := by unfold r; exact_mod_cast (show 0 < Z.card by omega)
  have val : a/23*n ≤ (P.card:ℝ) * Real.log n^10 := by
    have bn : 1000 ≤ N := h.big
    have nb : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have nc : (n:ℝ) ≤ 23*N := by exact_mod_cast h23
    have la := log_natCast_nonneg N
    have lb : Real.log N ≤ Real.log n := Real.log_le_log nb (by exact_mod_cast hn)
    have pc : m ≤ P.card := by omega
    calc
      _ ≤ a/23 * (23*N) := mul_le_mul_of_nonneg_left nc (by positivity)
      _ = a * N := by ring
      _ ≤ (m:ℝ)*Real.log N^10 := hval
      _ ≤ _ := by gcongr
  refine ⟨n,hm.trans hn,h1024,hev,P,Q,hP,hB,hD,hQ,val,?_⟩
  obtain ⟨hpos,hbin,hiso,hpairs,hfour⟩ := contacts h.toReady.toDry hl lo iso
  have hsum : ∀ x ∈ E, ∑ i, g i x ≤ 2 := fun x _ => hs ((n:ℤ)-x)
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
  have pc : (P.card:ℝ) = 2*r := by unfold r; exact_mod_cast hpc
  refine ⟨f,t,i,opt,?_,?_,norep⟩ <;> rw [pc] <;> linarith only [ll,u]

end PairV
