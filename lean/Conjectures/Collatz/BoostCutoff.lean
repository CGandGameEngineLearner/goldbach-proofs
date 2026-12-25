import Mathlib
import Conjectures.Collatz.ReturnPeak
import Conjectures.Collatz.ReturnLayer
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.GapBoxes
import Conjectures.Collatz.GapRank
import Conjectures.Collatz.GapFibre

open Finset

namespace CapacityBudget

/-- If a ratio of sample space sizes dominates a/b, sampling without
replacement preserves the comparison at every admissible order. -/
private lemma compare {a b m n k : ℕ} (ba : b ≤ a)
    (start : a*n ≤ b*m) (fit : k ≤ n) (fn : k ≤ m) :
    a^k * n.choose k ≤ b^k * m.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a*(n-k) ≤ b*(m-k) := by
      rw [Nat.mul_sub,Nat.mul_sub]
      have c := Nat.mul_le_mul_right k ba
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc,mul_assoc (b^_),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
      pow_succ,pow_succ,mul_mul_mul_comm,mul_mul_mul_comm (b^k)]
    exact Nat.mul_le_mul (ih (by omega) (by omega)) e

private lemma disintegrate {α β : Type*} [DecidableEq β] (I : Finset α) (F : α → β)
    (U : Finset β) : (∑ y ∈ U, (I.filter fun x => F x=y).card) =
      (I.filter fun x => F x ∈ U).card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using
    sum_fiberwise_eq_sum_filter I U F (fun _ => (1:ℕ))

end CapacityBudget

open Real Filter Finset

namespace CycleTail

private def run (T : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) n

private lemma add (T : ℕ → ℕ) (i j x : ℕ) :
    run T (i+j) x = run T j (run T i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

private lemma peak {T : ℕ → ℕ} {p x : ℕ} (hx : 1 ≤ x)
    (hp : 0 < p) (ret : run T p x = x) :
    let z := (range p).sup (fun i => run T i x)
    x ≤ z ∧ 1 ≤ z ∧ run T p z = z := by
  intro z
  have xz : x ≤ z := le_sup (f := fun i => run T i x) (mem_range.mpr hp)
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne')
    (fun i => run T i x)
  refine ⟨xz,hx.trans xz,?_⟩
  change z = run T i x at eq
  rw [eq,←add,add_comm i,add,ret]

private lemma all_le {T : ℕ → ℕ} {p z M : ℕ} (hp : 0 < p) (ret : run T p z = z)
    (high : ∀ i, i < p → run T i z ≤ M) (i : ℕ) : run T i z ≤ M := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i p with early|late
    · exact high i early
    have e : run T i z = run T (i-p) z := by
      calc
        _ = run T (p+(i-p)) z := by rw [Nat.add_sub_of_le late]
        _ = run T (i-p) z := by rw [add,ret]
    exact e.le.trans (ih (i-p) (by omega))

private def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- An integral slope and a one-sided remainder, scaled by the word denominator.
The remainder vanishes only for an all-even word. -/
private lemma affine (x n : ℕ) : ∃ a : ℕ,
    (a = 1 ∧ 2^n * run step n x = x ∨ a*x < 2^n * run step n x) ∧
    2^n * (run step n x + 1) ≤ a*x + 3^n := by
  induction n with
  | zero => exact ⟨1,Or.inl ⟨rfl,by simp [run]⟩,by simp [run]⟩
  | succ n ih =>
    obtain ⟨a,low,high⟩ := ih
    let y := run step n x
    have eq : run step (n+1) x = step y := rfl
    change a = 1 ∧ 2^n * y = x ∨ a*x < 2^n * y at low
    change 2^n*(y+1) ≤ _ at high
    rw [eq,pow_succ,pow_succ]
    by_cases even : y % 2 = 0
    · have e : 2 * step y = y := by simp [step,even];omega
      refine ⟨a, ?_, ?_⟩
      · rwa [mul_assoc,e]
      · rw [mul_assoc,mul_add, e]
        linarith only [high,Nat.two_pow_pos n,Nat.pow_le_pow_left (by decide : 2 ≤ 3) n]
    · have e : 2 * step y = 3*y+1 := by simp [step,even];omega
      have ax : a*x ≤ 2^n*y := low.elim (fun h => by rw [h.1,h.2,one_mul]) le_of_lt
      refine ⟨3*a,Or.inr ?_,?_⟩
      · rw [mul_assoc _ 2,e]
        nlinarith [Nat.two_pow_pos n]
      · rw [mul_assoc,mul_add,e]
        nlinarith

private lemma depth {M p : ℕ} (hM : 2 < M) (hp : 0 < p)
    (ret : run step p M = M) : Nat.log 3 (4 * M) ≤ p+1 := by
  obtain ⟨a,low,high⟩ := affine M p
  rw [ret] at low high
  have gap : a < 2^p := by
    rcases low with h|h
    · exact h.1.trans_lt (Nat.one_lt_two_pow hp.ne')
    · exact Nat.lt_of_mul_lt_mul_right h
  have bound : M ≤ 3^p := by
    have t := Nat.mul_le_mul_right M (show a+1 ≤ 2^p from gap)
    nlinarith only [t,high,Nat.zero_le (2^p)]
  have l : 4*M < 3^(p+2) := by
    rw [pow_add]
    nlinarith [show 0 < 3^p by positivity]
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) l)

end CycleTail

namespace Boost

private lemma erosion {a b g : ℕ} (ab : a ≤ b) (loss : b ≤ a+g) (d : ℕ) :
    b^d*b ≤ a^d*b + d*g*b^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (a^d*b+d*g*b^d)*b := by rw [pow_succ];exact Nat.mul_le_mul_right _ ih
      _ = a^d*b*b+d*g*b^(d+1) := by rw [pow_succ];ring
      _ ≤ a^d*b*(a+g)+d*g*b^(d+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ loss) _
      _ = a^(d+1)*b + g*(a^d*b)+d*g*b^(d+1) := by rw [pow_succ];ring
      _ ≤ a^(d+1)*b + g*(b^d*b)+d*g*b^(d+1) := by gcongr
      _ = _ := by rw [pow_succ b];ring

private lemma margin {n d : ℕ} (hd : 0 < d) (large : 36*2^d*d^2 ≤ n) :
    let V := (2*n+2-3*d)^d
    let W := (n+3*d-2)^d
    V ≤ 2^d*W ∧ W ≤ 2*(2*V-(2^(d+1)-1)*W) := by
  intro V W
  let a := 2*n+2-3*d
  let c := n+3*d-2
  have ac : a ≤ 2*c := by unfold a c;omega
  have ca : 2*c ≤ a+9*d := by unfold a c;omega
  have nc : n ≤ c := by unfold c;omega
  have cp : 0 < c := by unfold c;omega
  have hi : V ≤ 2^d*W := by
    have t := Nat.pow_le_pow_left ac d
    rwa [mul_pow] at t
  refine ⟨hi,?_⟩
  have loss : 4*(2^d*W)*(2*c) ≤ 4*V*(2*c)+W*(2*c) := by
    have t := erosion ac ca d
    rw [mul_pow] at t
    change 2^d*W*(2*c) ≤ V*(2*c)+d*(9*d)*(2^d*W) at t
    calc
      _ = 4 * (2^d*W*(2*c)) := by ring
      _ ≤ 4*(V*(2*c)+d*(9*d)*(2^d*W)) := Nat.mul_le_mul_left 4 t
      _ = 4*V*(2*c)+W*(36*2^d*d^2) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left W (large.trans (by omega))) _
  rw [←Nat.add_mul] at loss
  have z := Nat.le_of_mul_le_mul_right loss (by positivity)
  have t := Nat.le_mul_of_pos_left W (Nat.two_pow_pos d)
  rw [pow_succ,Nat.sub_mul,one_mul,mul_right_comm (2^d) 2 W]
  omega

end Boost

namespace Boost

private lemma budget {n d : ℕ} (hd : 0 < d)
    (large : 16*12^d*d^2*d.factorial < n) :
    6*d ≤ n ∧ 36*2^d*d^2 ≤ n ∧ 8*3^(d-1)*2^d*d*(2^d*d.factorial) < n := by
  have t : 36 * 2^d*d^2 < n := by
    apply lt_of_le_of_lt _ large
    calc
      _ ≤ 16*(2^d*6^d)*d^2 := by
        have h : 6 ≤ 6^d := Nat.le_self_pow hd.ne' 6
        apply Nat.mul_le_mul_right
        nlinarith [Nat.two_pow_pos d]
      _ = 16*12^d*d^2 := by rw [←mul_pow];norm_num
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
  have sz : d ≤ d^2 := by simpa [sq] using Nat.le_mul_of_pos_right d hd
  refine ⟨?_,t.le,lt_of_le_of_lt ?_ large⟩
  · have u := Nat.le_mul_of_pos_left (d^2) (Nat.two_pow_pos d)
    rw [mul_assoc] at t
    omega
  calc
    _ = 8*(3^(d-1)*2^d*2^d)*d*d.factorial := by ring
    _ ≤ 16*(3^d*2^d*2^d)*d^2*d.factorial := by gcongr <;> omega
    _ = _ := by rw [←mul_pow,←mul_pow];norm_num

private lemma choose_large {n d k : ℕ} (hd : 0 < d)
    (safe : 8*k ≤ n) (large : 8*3^(d-1)*2^d*d*(2^d*d.factorial) < n) :
    8*3^(d-1)*2^d*d*n^(d-1) < (n+d+2-4*k).choose d := by
  let m := n+d+2-4*k
  have pn : 0 < n := Nat.zero_lt_of_lt large
  have h := Nat.pow_sub_le_descFactorial m d
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=2^d*d.factorial)
  calc
    _ = (8*3^(d-1)*2^d*d*(2^d*d.factorial))*n^(d-1) := by ring
    _ < n*n^(d-1) := Nat.mul_lt_mul_of_pos_right large (by positivity)
    _ = n^d := by rw [←pow_succ',show d-1+1=d by omega]
    _ ≤ (2*(m+1-d))^d := Nat.pow_le_pow_left (by unfold m;omega) _
    _ = 2^d*(m+1-d)^d := mul_pow _ _ _
    _ ≤ 2^d*(d.factorial*m.choose d) := Nat.mul_le_mul_left _ h
    _ = _ := by change _ = m.choose d*(2^d*d.factorial);ring


private lemma separation {n d k : ℕ} (hd : 0 < d) (safe : 8*k ≤ n)
    (large : 16*12^d*d^2*d.factorial < n) :
    let V := (2*n+2-3*d)^d
    let W := (n+3*d-2)^d
    let L := ∑ h ∈ range d, V*n.choose h
    2*(2*3^(d-1))*L < (2*V-(2^(d+1)-1)*W)*(n+d+2-4*k).choose d := by
  intro V W L
  obtain ⟨_,r,s⟩ := budget hd large
  obtain ⟨vw,lower⟩ := margin hd r
  have pn : 0 < n := Nat.zero_lt_of_lt large
  have pw : 0 < W := pow_pos (by omega) _
  have err : L ≤ d*(2^d*W*n^(d-1)) := by
    calc
      L ≤ ∑ _h ∈ range d, (2^d*W*n^(d-1)) := by
        refine sum_le_sum fun h hh => Nat.mul_le_mul vw
          ((Nat.choose_le_pow n h).trans (Nat.pow_le_pow_right pn ?_))
        have := mem_range.mp hh
        omega
      _ = _ := by simp
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc
    _ ≤ 2*(2*(2*3^(d-1))*(d*(2^d*W*n^(d-1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ err)
    _ = W*(8*3^(d-1)*2^d*d*n^(d-1)) := by ring
    _ < W*(n+d+2-4*k).choose d := Nat.mul_lt_mul_of_pos_left (choose_large hd safe s) pw
    _ ≤ 2*(2*V-(2^(d+1)-1)*W)*(n+d+2-4*k).choose d :=
      Nat.mul_le_mul_right _ lower
    _ = _ := by rw [mul_assoc 2]

end Boost

open CycleTail

private theorem reserve : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ n r D : ℕ, 0 < D → 6 * D ≤ n → let V := (2 * n + 2 - 3 * D) ^ D; let W := (n + 3 * D - 2) ^ D; let L := ∑ h ∈ Finset.range D, V * Nat.choose n h; V * A n r ≤ W * A (2 * n) r + L)) := by
  classical
  intro T Tn I P Y S A n r D hd ok V W L
  let F := Tn n
  let U := (S n r).image F
  let fiber := fun m y => (I m).filter fun x => Tn m x = y
  let K := fun x => ((range n).filter (fun i => Tn i x % 2 = 1)).card
  let loss := fun _ : ℕ => V
  let step := fun h z b : ℕ => 0 < b ∧ 2^b*z % 3 = 1 ∧ (h=0 ∨ 2^b*z % 9 ≠ 1)
  let child := fun z b : ℕ => (2^b*z-1)/3
  let G := fun k n z : ℕ =>
    Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
      (fun h g m w => ∑ b ∈ Icc 1 m, if step h w b then g (m-b) (child w b) else 0) k n z
  have grow (k : ℕ) (dk : D ≤ k) (s u : ℕ) (sn : s ≤ n) (hu : u % 3 ≠ 0) :
      V * G k s u ≤ W * G k (s+n) u := by
    induction k, dk using Nat.le_induction generalizing s u with
    | base =>
      let a := 2*n+2-3*D
      let b := n+3*D-2
      let v := s+n+2-3*D
      let w := s+3*D-2
      let c := 2*3^(D-1)
      have ba : b ≤ a := by unfold b a;omega
      have wb : w ≤ b := by unfold w b;omega
      have dw : D ≤ w := by unfold w;omega
      have e : w+(a-b) = v := by unfold w a b v;omega
      have base : a*w ≤ b*v := by
        rw [←e,mul_add]
        nlinarith only [Nat.mul_le_mul_right (a-b) wb,show a*w=(b+(a-b))*w by
          rw [Nat.add_sub_of_le ba]]
      have sample := CapacityBudget.compare ba base dw (by omega : D ≤ v)
      have upper : c*G D s u ≤ w.choose D := (Conjectures.Collatz.GapBoxes D s u hd hu).2
      have lower : v.choose D ≤ c*G D (s+n) u :=
        (Conjectures.Collatz.GapBoxes D (s+n) u hd hu).1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < c by unfold c;positivity)
      calc
        _ = a^D*(c*G D s u) := mul_left_comm _ _ _
        _ ≤ a^D*w.choose D := Nat.mul_le_mul_left _ upper
        _ ≤ b^D*v.choose D := sample
        _ ≤ b^D*(c*G D (s+n) u) := Nat.mul_le_mul_left _ lower
        _ = _ := mul_left_comm _ _ _
    | succ k dk ih =>
      change V * (∑ b ∈ Icc 1 s, if step k u b then G k (s-b) (child u b) else 0) ≤
        W * (∑ b ∈ Icc 1 (s+n), if step k u b then G k (s+n-b) (child u b) else 0)
      rw [mul_sum,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset (Icc_subset_Icc le_rfl (Nat.le_add_right s n)))
      refine sum_le_sum fun j hj => ?_
      have js := (mem_Icc.mp hj).2
      split_ifs with valid
      · rw [show s+n-j=s-j+n by omega]
        exact ih (s-j) (child u j) (by omega) (by unfold step at valid;unfold child;omega)
      · simp
  have good (y) (hy : y ∈ U) : Y r y = true := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have eq : ∑ y ∈ U, (fiber n y).card = A n r := by
    rw [CapacityBudget.disintegrate (I n) F U]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,S,F]
    exact ⟨fun h => ⟨h.1,good _ h.2⟩,
      fun h => ⟨h.1,mem_image_of_mem F (mem_filter.mpr h)⟩⟩
  have sub : ∑ y ∈ U, (fiber (2*n) y).card ≤ A (2*n) r := by
    rw [CapacityBudget.disintegrate (I (2*n)) (Tn (2*n)) U]
    exact card_le_card fun x h => mem_filter.mpr
      ⟨(mem_filter.mp h).1,good _ (mem_filter.mp h).2⟩
  have budget : (∑ y ∈ U, ∑ x ∈ fiber n y, if K x < D then loss (K x) else 0) ≤ L := by
    rw [sum_fiberwise_eq_sum_filter (I n) U F]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    have le : L = ∑ k ∈ range D, ∑ x ∈ (I n).filter (fun x => K x = k), loss (K x) := by
      apply sum_congr rfl
      intro k _
      have f : ((I n).filter fun x => K x = k).card = n.choose k :=
        Conjectures.Collatz.ReturnLayer n k
      rw [sum_congr rfl (g:=fun _ => loss k) (fun x h =>
        congrArg loss (mem_filter.mp h).2),sum_const,smul_eq_mul,f,mul_comm]
    rw [le,sum_fiberwise_eq_sum_filter,sum_filter]
    simp
  have point (y) (hy : y ∈ U) :
      V * (fiber n y).card ≤ W * (fiber (2*n) y).card +
        ∑ x ∈ fiber n y, if K x < D then loss (K x) else 0 := by
    by_cases big : 3^D < y
    · apply Nat.le_add_right_of_le
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have mem := (mem_filter.mp hx).1
      rcases Conjectures.Collatz.ReturnBand n x mem with z|⟨_,lo,hi,res⟩
      · have e : F x = 1 := z.2
        have u : 0 < 3^D := by positivity
        omega
      have dk : D ≤ K x := by
        by_contra! lt
        have a := Nat.pow_le_pow_right (by decide : 0 < 3) (show K x + 1 ≤ D by omega)
        rw [pow_succ] at a
        change F x < 2*3^(K x) at hi
        omega
      have e₁ : (fiber n (F x)).card = G (K x) n (F x) :=
        Conjectures.Collatz.GapFibre.2 n (K x) (F x) (by omega) lo hi
      have e₂ : (fiber (2*n) (F x)).card = G (K x) (2*n) (F x) :=
        Conjectures.Collatz.GapFibre.2 (2*n) (K x) (F x) (by omega) lo hi
      rw [e₁,e₂,two_mul]
      exact grow _ dk n _ le_rfl res
    apply le_trans _ (Nat.le_add_left _ _)
    rw [mul_comm V,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨mem,fin⟩ := mem_filter.mp hx
    have small : K x < D := by
      rcases Conjectures.Collatz.ReturnBand n x mem with z|h
      · exact (show K x = 0 from z.1).trans_lt hd
      by_contra! lt
      have le := Nat.pow_le_pow_right (by decide : 0 < 3) lt
      have low : 3^K x < y := fin ▸ h.2.1
      omega
    rw [ite_eq_left small]
  rw [←eq,mul_sum]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,←mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left W sub) budget

private theorem emptyWindow : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ n r D k p q : ℕ, 0 < D → D ≤ k → 6 * D ≤ n → 4 * (k - D) ≤ n → 0 < q → q * A (2 * n) r ≤ p * A n r → let V := (2 * n + 2 - 3 * D) ^ D; let W := (n + 3 * D - 2) ^ D; let L := ∑ h ∈ Finset.range D, V * Nat.choose n h; q * (2 * 3 ^ (D - 1)) * L < (q * V - p * W) * Nat.choose (n + D + 2 - 4 * k) D → ∀ y : ℕ, 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Y r y = false)) := by
  classical
  intro T Tn I P Y S A n r D k p q hd dk ok span _ growth V W L small y lo hi nd
  by_contra! hn
  have hit : Y r y = true := by cases e : Y r y <;> simp [e] at hn ⊢
  let step := fun h z b : ℕ => 0 < b ∧ 2^b*z % 3 = 1 ∧ (h=0 ∨ 2^b*z % 9 ≠ 1)
  let child := fun z b : ℕ => (2^b*z-1)/3
  let G := fun k n z : ℕ =>
    Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1)
      (fun h g m w => ∑ b ∈ Finset.Icc 1 m, if step h w b then g (m-b) (child w b) else 0) k n z
  let c := 2*3^(D-1)
  have bottom (t : ℕ) (dt : D ≤ t) (m z : ℕ) (long : 4*(t-D) ≤ m) (good : z % 3 ≠ 0) :
      (m+D+2-4*t).choose D ≤ c * G t m z := by
    induction t, dt using Nat.le_induction generalizing m z with
    | base =>
      rw [show m+D+2-4*D=m+2-3*D by omega]
      exact (Conjectures.Collatz.GapBoxes D m z hd good).1
    | succ t dt ih =>
      have rank := Conjectures.Collatz.GapRank t z 1 good one_pos
      obtain ⟨b,⟨okb,rb⟩,_⟩ := rank.1
      have short : b ≤ 4 := (rank.2 b okb rb).2 (by omega) |>.2
      have good' : child z b % 3 ≠ 0 := by
        change step t z b at okb
        unfold child
        unfold step at okb
        omega
      have recu := ih (m-b) (child z b) (by omega) good'
      apply (Nat.choose_le_choose D (by omega : m+D+2-4*(t+1) ≤ m-b+D+2-4*t)).trans
      apply recu.trans
      apply Nat.mul_le_mul_left
      change _ ≤ ∑ j ∈ Finset.Icc 1 m, if step t z j then G t (m-j) (child z j) else 0
      have mem : b ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨okb.1,by omega⟩
      have le := Finset.single_le_sum (f:=fun j => if step t z j then G t (m-j) (child z j) else 0)
        (fun _ _ => Nat.zero_le _) mem
      rwa [ite_eq_left (show step t z b from okb)] at le
  have floor : (n+D+2-4*k).choose D ≤ c * A n r := by
    apply (bottom k dk n y span nd).trans
    apply Nat.mul_le_mul_left
    have fib : ((I n).filter (fun x => Tn n x = y)).card = G k n y :=
      Conjectures.Collatz.GapFibre.2 n k y (by omega) lo hi
    rw [←fib]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem,e.symm ▸ hit⟩
  have budget : V*A n r ≤ W*A (2*n) r + L :=
    reserve n r D hd ok
  have cut : (q*V-p*W)*A n r ≤ q*L := by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left q budget).trans
    rw [mul_add,add_comm _ (q*L)]
    exact Nat.add_le_add le_rfl (by linarith only [Nat.mul_le_mul_left W growth])
  apply small.not_ge
  apply (Nat.mul_le_mul_left _ floor).trans
  change _ ≤ q*c*L
  rw [mul_left_comm (q*V-p*W) c, mul_comm q c,mul_assoc c q]
  exact Nat.mul_le_mul_left c cut

theorem Conjectures.Collatz.BoostCutoff : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ n D : ℕ, 0 < D → 16 * 12 ^ D * D ^ 2 * Nat.factorial D < n → 2 * A (2 * n) n ≤ (2 ^ (D + 1) - 1) * A n n → ∀ x p : ℕ, 2 < x → 0 < p → 8 * (p + 1) ≤ n → Tn p x = x → 4 * x < 3 ^ D)) := by
  intro T Tn I P Y S A n D hD large ratio x p hx hp room ret
  by_contra! bad
  change run step p x = x at ret
  let M := (range p).sup (fun i => run step i x)
  obtain ⟨xM,_,cyc⟩ := peak (by omega : 1 ≤ x) hp ret
  have hM : 2 < M := hx.trans_le xM
  have maximal : ∀ i, i < p → run step i M ≤ M := by
    have h : ∀ i, run step i x ≤ M :=
      all_le hp ret fun i hi => le_sup (f:=fun j => run step j x) (mem_range.mpr hi)
    obtain ⟨j,_,e⟩ := exists_mem_eq_sup (range p) (nonempty_range_iff.mpr hp.ne')
      (fun i => run step i x)
    change M = run step j x at e
    intro i _
    exact (congrArg (run step i) e).le.trans ((add step j i x).symm.le.trans (h _))
  let k := Nat.log 3 (4*M)
  have below : D ≤ k := Nat.le_log_of_pow_le (by decide) (bad.trans (Nat.mul_le_mul_left 4 xM))
  have little : k ≤ p+1 := depth hM hp cyc
  have ok : 8*k ≤ n := by omega
  have sz := (Boost.budget hD large).1
  obtain ⟨y,lo,hi,res,yes⟩ := Conjectures.Collatz.ReturnPeak M p hM hp cyc maximal
  have no := emptyWindow n n D k (2^(D+1)-1) 2 hD below
    (by omega) (by omega) (by decide) ratio (Boost.separation hD ok large) y lo hi res
  exact Bool.false_ne_true (no.symm.trans (yes n (by omega)))
