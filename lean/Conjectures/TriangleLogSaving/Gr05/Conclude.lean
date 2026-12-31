import Conjectures.TriangleLogSaving.Gr05.Supply
import Conjectures.TriangleLogSaving.Gr05.Guarded
import Conjectures.TriangleLogSaving.Gr05.Lock
import Conjectures.TriangleLogSaving.Gr05.NoRep

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem conclEven {N n u v b : ℕ} (_hN : 100 ≤ N) (hn : n ∈ targ N)
    (hb : b ∈ safeRows N n u v) : Even n := by
  obtain ⟨_,ha,_,_⟩ := mem_filter.mp (mem_filter.mp hb).1
  obtain ⟨hh,_,hp,_,hq⟩ := ha
  have ht := mem_Icc.mp hn
  have hi' := mem_Icc.mp hh
  have ho := hp.odd_of_ne_two (by omega)
  have ho' := hq.odd_of_ne_two (by omega)
  rw [← Nat.add_sub_of_le (show hi N b u ≤ n by omega)]
  exact ho.add_odd ho'

theorem conclude (s : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, Uniform N ∧
    a * root N ≤ cash N ∧ a * (N:ℝ) ≤ (∑ z ∈ cent N, rough N z) * root N) : (open scoped Classical in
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
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let r : ℝ := P.card
c*n ≤ r*L^((13:ℝ)/2) ∧ ∃ W : Finset ℕ, legal W ∧ 2*W.card = P.card ∧
 c*n ≤ ((W ∩ B).card:ℝ)*L^7 ∧ (¬ ∃ C f, rep (one W) C f) ∧
 ∀ w, valid w → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ x ∈ E, w x = t * one W x) := by
  obtain ⟨a,ha,hs⟩ := s
  obtain ⟨c,hc,K,hf⟩ := supply a ha
  refine ⟨c/23,by positivity,?_⟩
  intro n₀
  obtain ⟨N,⟨hU,hcash,hrough⟩,hf,hg,hN,h0⟩ := (hs.and ((hf).and
    ((guarded c hc K).and ((eventually_ge_atTop (100:ℕ)).and (eventually_ge_atTop n₀))))).exists
  obtain ⟨n,hn,u,hu,v,hv,good',p,hp,hpr,ho,r,hr,b,hb,C,hC,ht,hsp,hw,hwp⟩ := hf hU hcash hrough
  obtain ⟨P,Q,hprint,hpa,hpb,hqa,hshift,hback,hcard⟩ :=
    shape hN hn hu hv good' ht hsp
  have hcor := hg n hn u hu v hv good' p hp hpr ho r hr b hb C hC ht hw P Q hprint
  have hnt := mem_Icc.mp hn
  let T := insert b C
  have htn (z : ℕ) (hz : z ∈ T) : z ≤ n := by
    have hz' := mem_Icc.mp (mem_filter.mp (mem_filter.mp (ht hz)).1).1
    omega
  have he : free n P Q ⊆ Icc 1 n :=
    fun x hx => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1
  have hpq : P ∪ Q ⊆ Icc 1 n := fun x hx => (mem_filter.mp (mem_filter.mp (hpb hx)).1).1
  have ep : Disjoint (free n P Q) P := disjoint_left.mpr fun _ hx h =>
    (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_right _ h))
  have eq : Disjoint (free n P Q) Q := disjoint_left.mpr fun _ hx h =>
    (mem_sdiff.mp hx).2 (mem_union_right _ h)
  obtain ⟨hlegal,hvalid⟩ := lock hprint he ((subset_union_left).trans hpq)
    ((subset_union_right).trans hpq) (by omega) ep eq hback htn hcor
  refine ⟨n,by omega,by omega,conclEven hN hn (ht (mem_insert_self b C)),?_⟩
  intro L I A B U
  refine ⟨P,Q,hpa,hpb,hqa,⟨_,hprint.shift,hshift⟩,?_⟩
  intro E M J valid legal one cv ind Pz Ez ext rep r'
  have hne : T.Nonempty := ⟨b,mem_insert_self _ _⟩
  have hwi : Set.InjOn (fun z => n-z) ↑T := by
    intro x hx y hy h
    change n-x = n-y at h
    have := htn x hx
    have := htn y hy
    omega
  have hsize : (back n T).card = T.card := card_image_of_injOn hwi
  refine ⟨?_,back n T,⟨hback,hlegal⟩,by rw [hsize]; exact hcard,?_,
    noRep hprint hne htn hback,hvalid⟩
  all_goals
    have hn' : (n:ℝ) ≤ 23*N := by exact_mod_cast hnt.2
    have hcc : c/23*n ≤ c*N := by linarith only [mul_le_mul_of_nonneg_left hn' hc.le]
    have hl : 0 ≤ level N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hln : level N ≤ L := log_le_log (by positivity)
      (by exact_mod_cast (show N ≤ n by omega))
  · have hCP : C.card ≤ P.card := by
      have := card_le_card (subset_insert b C)
      omega
    have hrp : L^((13:ℝ)/2) = L^6*sqrt L := by
      rw [show (13:ℝ)/2 = (6:ℕ) + (1:ℝ)/2 by norm_num,Real.rpow_add
        (show 0 < L from log_pos (by exact_mod_cast (show 1 < n by omega))),
        Real.rpow_natCast, sqrt_eq_rpow]
    rw [hrp, ← mul_assoc]
    refine (hcc.trans hw).trans ?_
    unfold root r'
    gcongr
  · have hCB : (C.filter Nat.Prime).card ≤ (back n T ∩ B).card := by
      apply card_le_card_of_injOn (fun z => n-z)
      · intro z hz
        obtain ⟨hz,hz'⟩ := mem_filter.mp hz
        have hzt : z ∈ T := mem_insert_of_mem hz
        have hm : n-z ∈ back n T := mem_image_of_mem _ hzt
        have hi' := (mem_filter.mp (mem_sdiff.mp (hback hm)).1).1
        exact mem_inter.mpr ⟨hm,mem_filter.mpr ⟨hi',by rwa [Nat.sub_sub_self (htn z hzt)]⟩⟩
      · exact hwi.mono (fun _ hz => mem_insert_of_mem (mem_filter.mp hz).1)
    refine (hcc.trans hwp).trans ?_
    gcongr

end Crown
