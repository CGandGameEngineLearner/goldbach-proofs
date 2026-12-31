import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
namespace GJ2Cert
def I := Finset.Ico 256 512
def A := I.filter Nat.Prime
def B := I.filter fun x => (1024-x).Prime
def U := I.filter fun x => 13 < (1024-x).minFac
def P : Finset ℕ := {453,467,495}
def Q : Finset ℕ := {291,305,333}
def E : Finset ℕ := {267,273,285,297,315,321,323,327,341,351,357,363,365,371,377,381,393,395,405,407,411,417,423,425,435,437,447,455,473,477,483,497,501}
def BB : Finset ℕ := {267,273,285,297,315,323,341,351,363,365,371,377,381,393,405,407,411,417,423,425,437,447,455,477,483,501}
def C (d x : ℕ) : ℤ := ((P.filter fun p => Nat.dist p x = d).card:ℤ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℤ)
def R (V : Finset ℕ) (d : ℕ) := (V.filter fun x => x+d ∈ V).card
def W (f : Bool) (x : ℕ) : ℤ :=
  if x ∈ ({363,377,381,395,405,423} : Finset ℕ) then 2 else
  if f then if x = 393 then 2 else if x ∈ ({351,365,407,435} : Finset ℕ) then 1 else 0 else 0
def J := Finset.Icc 1 1024
def cert (f : Bool) (d : ℕ) : Prop := ∑ x ∈ E, C d x * W f x = 0
instance (f d) : Decidable (cert f d) := by unfold cert; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem eok : U \ (A ∪ P ∪ Q) = E := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bok : E ∩ B = BB := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bounds : ∀ f : Bool, ∀ x ∈ E, 0 ≤ W f x ∧ W f x ≤ 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sc : ∀ f : Bool, ∑ x ∈ BB, W f x = (if f then 15 else 10) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem bb : ∀ x ∈ E, W false x = 0 ∨ W false x = 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rh : ∀ d ∈ J, R Q d = R P d := by decide +kernel
def S : Finset ℕ := {351,363,365,377,381,393,395,405,407,423,435}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sub : S ⊆ E := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem nz : ∀ f : Bool, ∀ x ∈ E, x ∉ S → W f x = 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem far : ∀ x ∈ S, ∀ p ∈ P ∪ Q, Nat.dist p x ≤ 144 := by decide +kernel
def small (d : ℕ) (f : Bool) : Prop := ∑ x ∈ S, C d x * W f x = 0
instance (d f) : Decidable (small d f) := by unfold small; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm0 : ∀ d ∈ Finset.Icc 1 8, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm1 : ∀ d ∈ Finset.Icc 9 16, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm2 : ∀ d ∈ Finset.Icc 17 24, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm3 : ∀ d ∈ Finset.Icc 25 32, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm4 : ∀ d ∈ Finset.Icc 33 40, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm5 : ∀ d ∈ Finset.Icc 41 48, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm6 : ∀ d ∈ Finset.Icc 49 56, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm7 : ∀ d ∈ Finset.Icc 57 64, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm8 : ∀ d ∈ Finset.Icc 65 72, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm9 : ∀ d ∈ Finset.Icc 73 80, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm10 : ∀ d ∈ Finset.Icc 81 88, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm11 : ∀ d ∈ Finset.Icc 89 96, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm12 : ∀ d ∈ Finset.Icc 97 104, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm13 : ∀ d ∈ Finset.Icc 105 112, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm14 : ∀ d ∈ Finset.Icc 113 120, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm15 : ∀ d ∈ Finset.Icc 121 128, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm16 : ∀ d ∈ Finset.Icc 129 136, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sm17 : ∀ d ∈ Finset.Icc 137 144, ∀ f : Bool, small d f := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem allc (d : ℕ) (hd : d ∈ J) (f : Bool) : cert f d := by
  have h := (mem_Icc.mp hd).1
  unfold cert
  rw [← sum_subset sub (fun x hx hs => by rw [nz f x hx hs,mul_zero])]
  by_cases h0 : d ≤ 8
  · exact sm0 d (mem_Icc.mpr ⟨by omega,h0⟩) f
  by_cases h1 : d ≤ 16
  · exact sm1 d (mem_Icc.mpr ⟨by omega,h1⟩) f
  by_cases h2 : d ≤ 24
  · exact sm2 d (mem_Icc.mpr ⟨by omega,h2⟩) f
  by_cases h3 : d ≤ 32
  · exact sm3 d (mem_Icc.mpr ⟨by omega,h3⟩) f
  by_cases h4 : d ≤ 40
  · exact sm4 d (mem_Icc.mpr ⟨by omega,h4⟩) f
  by_cases h5 : d ≤ 48
  · exact sm5 d (mem_Icc.mpr ⟨by omega,h5⟩) f
  by_cases h6 : d ≤ 56
  · exact sm6 d (mem_Icc.mpr ⟨by omega,h6⟩) f
  by_cases h7 : d ≤ 64
  · exact sm7 d (mem_Icc.mpr ⟨by omega,h7⟩) f
  by_cases h8 : d ≤ 72
  · exact sm8 d (mem_Icc.mpr ⟨by omega,h8⟩) f
  by_cases h9 : d ≤ 80
  · exact sm9 d (mem_Icc.mpr ⟨by omega,h9⟩) f
  by_cases h10 : d ≤ 88
  · exact sm10 d (mem_Icc.mpr ⟨by omega,h10⟩) f
  by_cases h11 : d ≤ 96
  · exact sm11 d (mem_Icc.mpr ⟨by omega,h11⟩) f
  by_cases h12 : d ≤ 104
  · exact sm12 d (mem_Icc.mpr ⟨by omega,h12⟩) f
  by_cases h13 : d ≤ 112
  · exact sm13 d (mem_Icc.mpr ⟨by omega,h13⟩) f
  by_cases h14 : d ≤ 120
  · exact sm14 d (mem_Icc.mpr ⟨by omega,h14⟩) f
  by_cases h15 : d ≤ 128
  · exact sm15 d (mem_Icc.mpr ⟨by omega,h15⟩) f
  by_cases h16 : d ≤ 136
  · exact sm16 d (mem_Icc.mpr ⟨by omega,h16⟩) f
  by_cases h17 : d ≤ 144
  · exact sm17 d (mem_Icc.mpr ⟨by omega,h17⟩) f
  refine sum_eq_zero fun x hx => ?_
  have eq (T : Finset ℕ) (ht : T ⊆ P ∪ Q) : T.filter (fun p => Nat.dist p x = d) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp => ((far x hx p (ht hp)).trans_lt (lt_of_not_ge h17)).ne
  simp [C,eq P subset_union_left,eq Q subset_union_right]
def Y (s : Bool) : Finset (ℕ × ℤ) :=
  if s then {(2,-1),(8,-2),(10,-1),(16,-2),(18,2),(20,1),(22,-1),(30,3),(32,-2),(34,3),(36,1),(38,-1),(40,2),(42,1),(44,-2),(46,2),(48,-2),(52,2),(58,1),(60,-1),(62,2),(72,1),(74,1),(102,-1),(114,-2),(132,1),(138,2)}
  else {(10,-1),(18,1),(46,2),(60,-1),(74,1)}
def Z (s : Bool) : Finset ℕ := if s then BB else {393}
noncomputable def M (d x : ℕ) : ℝ := (C d x : ℝ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem yi : ∀ s : Bool, ∀ r ∈ Y s, r.1 ∈ J := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem ys : ∀ s : Bool, Z s ⊆ E := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem yd : ∀ s : Bool, ∀ x ∈ E, (if x ∈ Z s then (1:ℤ) else 0) =
    (∑ r ∈ Y s, r.2 * C r.1 x) +
    (if x = 351 then (if s then 5 else 2) else 0) + (if x = 363 then (if s then 5 else 0) else 0) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dual (w : ℕ → ℝ) (hw : ∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) (s : Bool) :
    (∑ x ∈ Z s, w x) =
      (if s then 5 else 2) * w 351 + (if s then 5 else 0) * w 363 := by
  have h (x : ℕ) (hx : x ∈ E) : (if x ∈ Z s then w x else 0) =
      (∑ r ∈ Y s, (r.2:ℝ) * (M r.1 x * w x)) +
      (if x = 351 then (if s then 5 else 2)*w x else 0) +
      (if x = 363 then (if s then 5 else 0)*w x else 0) := by
    have z := congrArg (fun k : ℤ => (k:ℝ) * w x) (yd s x hx)
    simpa only [M,apply_ite (Int.cast (R := ℝ)),Int.cast_zero,Int.cast_one,Int.cast_add,Int.cast_sum,
      Int.cast_mul,Int.cast_ofNat,add_mul,sum_mul,mul_assoc,ite_mul,zero_mul,one_mul] using z
  have z := Finset.sum_congr (show E = E from rfl) h
  have hm : E.filter (fun i => i ∈ Z s) = Z s := by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp fun a => ys s a
  have h1 : 351 ∈ E := by decide +kernel
  have h2 : 363 ∈ E := by decide +kernel
  rw [← sum_filter,hm,sum_add_distrib,sum_add_distrib,sum_comm] at z
  have zr : (∑ r ∈ Y s, ∑ x ∈ E, (r.2:ℝ) * (M r.1 x * w x)) = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [← mul_sum,hw _ (yi s r hr),mul_zero]
  simpa [zr,h1,h2] using z
end GJ2Cert
open GJ2Cert
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.TriangleLogSaving.Gj02 : (open scoped Classical in
let n : ℕ := 1024
let I := Finset.Ico 256 512
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => 13 < (n-x).minFac
let P : Finset ℕ := {453,467,495}
let Q : Finset ℕ := {291,305,333}
let E := U \ (A ∪ P ∪ Q)
let R := fun (V : Finset ℕ) (d : ℕ) => (V.filter fun x => x+d ∈ V).card
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let b := fun d => (R Q d:ℝ) - R P d
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = b d)
let score := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let binary := fun w : ℕ → ℝ => valid w ∧ ∀ x ∈ E, w x = 0 ∨ w x = 1
(∃ w, valid w ∧ score w = 15/2) ∧ (∀ w, valid w → score w ≤ 15/2) ∧
(∃ w, binary w ∧ score w = 5) ∧ (∀ w, binary w → score w ≤ 5)) := by
  classical
  intro n i a b u p q e r m j rhs valid score binary
  have he : e = E := eok
  have hs (w : ℕ → ℝ) : score w = ∑ x ∈ BB, w x := by
    change ∑ x ∈ e ∩ B, w x = _
    rw [he,bok]
  have hr (d : ℕ) (hd : d ∈ J) : rhs d = 0 := by
    change (R Q d : ℝ) - R P d = 0
    rw [rh _ hd,sub_self]
  have hM (d x : ℕ) : m d x = M d x := by
    unfold M C
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    rfl
  have hvalid (w : ℕ → ℝ) : valid w ↔
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) := by
    unfold valid
    rw [he]
    refine and_congr_right fun _ => ?_
    refine forall_congr' fun d => forall_congr' fun hd => ?_
    simp only [hr d hd,hM]
  let ww := fun (f : Bool) (x : ℕ) => (W f x : ℝ)/2
  have hw (f : Bool) : valid (ww f) := by
    apply (hvalid _).mpr
    constructor
    · intro x hx
      have z : 0 ≤ (W f x : ℝ) ∧ (W f x : ℝ) ≤ 2 := by exact_mod_cast bounds f x hx
      unfold ww
      constructor <;> linarith
    · intro d hd
      have h : ∑ x ∈ E, (C d x:ℝ) * (W f x:ℝ) = 0 := by
        have ht : (∑ x ∈ E, C d x * W f x) = 0 := allc d hd f
        exact_mod_cast ht
      simp only [ww,M,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,h,zero_mul]
  have ws (f : Bool) : score (ww f) = (if f then 15 else 10) / 2 := by
    rw [hs]
    simp only [ww,div_eq_mul_inv,← Finset.sum_mul,← Int.cast_sum,sc]
    cases f <;> norm_num
  have hx : 351 ∈ E := by decide +kernel
  have hy : 363 ∈ E := by decide +kernel
  have hz : 393 ∈ E := by decide +kernel
  have eq (w : ℕ → ℝ) (hv : valid w) :
      score w = 5 * w 351 + 5 * w 363 ∧ w 393 = 2 * w 351 := by
    rw [hs]
    exact ⟨by simpa [Z] using dual w ((hvalid _).mp hv).2 true,
      by simpa [Z] using dual w ((hvalid _).mp hv).2 false⟩
  refine ⟨⟨_,hw true,by rw [ws]; norm_num⟩,?_,⟨ww false,⟨hw false,?_⟩,by rw [ws]; norm_num⟩,?_⟩
  · intro w hv
    have h := ((hvalid _).mp hv).1
    linarith only [(eq w hv).1,(eq w hv).2,(h 363 hy).2,(h 393 hz).2]
  · intro x h
    rw [he] at h
    rcases bb x h with hh|hh <;> norm_num [ww,hh]
  · intro w hv
    have h := ((hvalid _).mp hv.1).1
    rcases hv.2 351 (he.symm ▸ hx) with hh|hh <;>
      linarith only [(eq w hv.1).1,(eq w hv.1).2,(h 363 hy).2,(h 393 hz).2,hh]

