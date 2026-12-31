import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Estimate
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Perturb
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Whole
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Start

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


-- Our GV06 example supplies a fixed change of score. In residue classes
-- unused by A, transport primes a common positive distance in reflected
-- coordinates. The first moment detects this move. Reflection of the
-- three local forbidden residues cancels its leading symmetric term.
private theorem squeeze (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D → ∀ C, ready n C →
    rev n (gain (nextC n D C) (B n)) < (c-1)*cost n (gain (nextC n D C) (B n)) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp h
  filter_upwards [room, lower, small, whole_bound, mirrorCost,
    hT.eventually (eventually_gt_atTop (1000/c))] with n g hl hs hw hm ht
  intro D s C r
  have hU := hw D s C r (hs D s C r)
  have hu := estimate g (nextC n D C) (B n) (noise n D C) (whole n D C)
    (fun d => drift n D d + drift n D (-d)) (perturb g s r.1)
    (hm D s) hU.1 hU.2
  have hb : 1000*vol n 86 < c*cost n (gain (nextC n D C) (B n)) := by
    calc
      _ < c*T n * vol n 86 := mul_lt_mul_of_pos_right
        (by rw [mul_comm c];exact (div_lt_iff₀ hc).mp ht) (g.vp _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((g.vstep (by decide : 85 < 86)).trans (hl D s C r)) hc.le
  linarith only [hu,hb]

theorem conclude : ¬ (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n : ℝ) / L^2
let Y := Z * n / (Nat.totient n : ℝ)
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let hist := fun (S T : Finset ℕ) => ∀ i ∈ Finset.range (2*m),
   (S.filter fun x => x % (2*m)=i).card = (T.filter fun x => x % (2*m)=i).card
let good := fun (l : ℝ) (C : Finset ℕ) =>
   C ⊆ I ∧ ∀ x ∈ C, l < Real.log (n-x).minFac
let count := fun (X S : Finset ℕ) (d : ℤ) =>
    ((X ×ˢ S).filter fun p => (p.2:ℤ)-(p.1:ℤ)=d).card
let agree := fun (X S T : Finset ℕ) =>
   ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
     count X S (j*m) = count X T (j*m)
let admissible := fun (C : Finset ℕ) =>
  good (Real.sqrt L) C ∧ hist B C ∧ agree A B C ∧
  (∀ x ∈ A, (x+m ∈ B ↔ x+m ∈ C) ∧ (x-m ∈ B ↔ x-m ∈ C))
∀ C : Finset ℕ, admissible C →
 ε*Y ≤ |((A ∩ B).card : ℝ)-((A ∩ C).card : ℝ)| →
let W := Finset.Icc (-(n:ℤ)) (n:ℤ)
let f := fun d : ℤ => (count C C d:ℝ) - (count B B d:ℝ) +
  (count C B d:ℝ) - (count B C d:ℝ)
let P := ∑ d ∈ W, (f d)^2
let Q := ∑ d ∈ W, f d * f (-d)
(c-1)*P ≤ Q) := by
  intro claim
  obtain ⟨e, he, supply⟩ := start
  obtain ⟨c,hc,n₀,h⟩ := claim e he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (room.and (squeeze c hc))
  obtain ⟨n,D,hn,hn2,s,C,r,hgain⟩ := supply (max n₀ N)
  obtain ⟨g,hs⟩ := hN n ((le_max_right _ _).trans hn)
  obtain ⟨had,ha⟩ := transit g s r.1
  have h100 := g.n0
  have hh := h n ((le_max_left _ _).trans hn) (by omega) hn2
  refine (hs D s C r).not_ge (hh (nextC n D C) ⟨had.1,had.2.1,?_,had.2.2.2⟩ ?_)
  · intro j hj
    exact Nat.cast_injective (R:=ℝ) (had.2.2.1 j hj)
  · change e * price n ≤ |((A n ∩ B n).card : ℝ)-((A n ∩ nextC n D C).card:ℝ)|
    rw [ha]
    exact le_trans (by linarith only [hgain] : e * price n ≤
      -(((A n ∩ B n).card : ℝ)-((A n ∩ C).card:ℝ))) (neg_le_abs _)

end AsymG
