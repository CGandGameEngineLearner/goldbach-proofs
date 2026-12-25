import Mathlib
import Conjectures.Collatz.GapUniform

open Real Filter Finset

namespace CycleTail

private def run (T : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) n

private lemma add (T : ℕ → ℕ) (i j x : ℕ) :
    run T (i+j) x = run T j (run T i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

private def periodic (T : ℕ → ℕ) (r x : ℕ) : Bool :=
  decide (0 < x ∧ 0 < ((Icc 1 r).filter (fun i => run T i x = x)).card)

private lemma periods {T : ℕ → ℕ} {r x : ℕ} : periodic T r x = true ↔
    0 < x ∧ ∃ i, 0 < i ∧ i ≤ r ∧ run T i x = x := by
  simp only [periodic,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
  simp only [and_assoc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

private def map3 (x : ℕ) := if x % 2=0 then x/2 else (3*x+1)/2

private lemma all_le {T : ℕ → ℕ} {p z : ℕ} (hp : 0 < p) (ret : run T p z = z)
    (high : ∀ i, i < p → run T i z ≤ z) (i : ℕ) : run T i z ≤ z := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i p with early|late
    · exact high i early
    have e : run T i z = run T (i-p) z := by
      calc
        _ = run T (p+(i-p)) z := by rw [Nat.add_sub_of_le late]
        _ = run T (i-p) z := by rw [add,ret]
    exact e.le.trans (ih (i-p) (by omega))

/-- If doubling a cycle point overshoots its peak, the predecessor
must be odd, and two doublings have exact entrance time two. -/
private lemma high_branch {p z v r : ℕ} (hp : 0 < p) (pr : p ≤ r)
    (ret : run map3 p v = v) (high : ∀ i, run map3 i v ≤ z) (big : z < 2*v) :
    (4*v) % 3 ≠ 0 ∧ (periodic map3 r (run map3 2 (4*v)) &&
      !(periodic map3 r (map3 (4*v)))) = true := by
  have pv : 0 < v := by omega
  have pred : map3 (run map3 (p-1) v) = v := by
    change run map3 (p-1+1) v = v
    rwa [Nat.sub_add_cancel hp]
  have d := high (p-1)
  have res : v % 3 = 2 := by unfold map3 at pred d;split at pred <;> omega
  have e (w : ℕ) : map3 (2*w) = w := by unfold map3;split <;> omega
  have two : map3 (4*v) = 2*v := by rw [show 4*v=2*(2*v) by omega,e]
  refine ⟨by omega,?_⟩
  change (periodic map3 r (map3 (map3 (4*v))) && !(periodic map3 r (map3 (4*v)))) = true
  rw [two,e,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨periods.mpr ⟨pv,p,hp,pr,ret⟩,?_⟩
  cases u : periodic map3 r (2*v) with
  | false => rfl
  | true =>
    obtain ⟨_,a,ha,_,loop⟩ := periods.mp u
    have h := high (a-1)
    have eq : run map3 (a-1) v = 2*v := by
      calc
        _ = run map3 (1+(a-1)) (2*v) := by rw [add];exact congrArg _ (e v).symm
        _ = _ := by rwa [show 1+(a-1)=a by omega]
    omega

/-- Encode the peak by an endpoint in its top odd-count band.
The parity of the quarter endpoint recovers which branch was used. -/
private lemma encode {z p r : ℕ} (hz : 2 < z) (hp : 0 < p) (pr : p ≤ r)
    (ret : run map3 p z = z) (high : ∀ i, i < p → run map3 i z ≤ z) :
    let d := Nat.log 3 (4*z)
    ∃ v, (v = z ∧ v % 2=0 ∨ 3*v+1=2*z ∧ v % 2=1) ∧
      3^d < 4*v ∧ 4*v < 2*3^d ∧ (4*v) % 3 ≠ 0 ∧
      (periodic map3 r (run map3 2 (4*v)) && !(periodic map3 r (map3 (4*v)))) = true := by
  intro d
  have all := all_le hp ret high
  have ev : z % 2=0 := by
    have h : map3 z ≤ z := all 1
    unfold map3 at h
    split at h <;> omega
  let w := run map3 (p-1) z
  have pred : map3 w = z := by
    change run map3 (p-1+1) z = z
    rwa [Nat.sub_add_cancel hp]
  have le : w ≤ z := all _
  have info : 3*w+1=2*z ∧ w % 2=1 := by unfold map3 at pred;split at pred <;> omega
  have lo : 3^d ≤ 4*z := Nat.pow_log_le_self _ (by omega)
  have hi : 4*z < 3^d*3 := by rw [←pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
  rcases lt_or_ge (4*z) (2*3^d) with low|tall
  · have o : Odd (3^d) := Odd.pow (by decide)
    refine ⟨z,.inl ⟨rfl,ev⟩,?_,low,high_branch hp pr ret all (by omega)⟩
    obtain ⟨i,h⟩ := o
    omega
  have h : ∀ i, run map3 i w ≤ z := by intro i;unfold w;rw [← add];apply all
  have rw' : run map3 p w = w := by unfold w;rw [←add,add_comm _ p,add,ret]
  exact ⟨w,.inr info,by omega,by omega,high_branch hp pr rw' h (by omega)⟩

end CycleTail

theorem Conjectures.Collatz.ScaleCensus : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let F : ℕ → Finset ℕ := fun r => (Finset.Icc 3 (6 ^ r)).filter (fun z => ∃ p : ℕ, 0 < p ∧ p ≤ r ∧ Tn p z = z ∧ ∀ i : ℕ, i < p → Tn i z ≤ z); let d : ℕ → ℕ := fun z => Nat.log 3 (4 * z); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n r : ℕ, (∑ z ∈ F r, ((Nat.choose (n + 2 - 3 * d z) (d z) : ℝ) / (q (d z) : ℝ))) ≤ (A n r : ℝ))) := by
  classical
  intro T Tn P Y I A F d q n r
  have enc (z : ℕ) (hz : z ∈ F r) : ∃ v, (v = z ∧ v % 2=0 ∨ 3*v+1=2*z ∧ v % 2=1) ∧
      3^(d z) < 4*v ∧ 4*v < 2*3^(d z) ∧ (4*v) % 3 ≠ 0 ∧ Y r (4*v) = true := by
    obtain ⟨lo,p,hp,pr,ret,high⟩ := mem_filter.mp hz
    exact CycleTail.encode (mem_Icc.mp lo).1 hp pr ret high
  choose! v hv using enc
  let f (z) := (I n).filter fun x => Tn n x = 4*v z
  have dis : (↑(F r) : Set ℕ).PairwiseDisjoint f := by
    intro z hz w hw ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have e := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    have a := (hv z hz).1
    have b := (hv w hw).1
    omega
  have bound : (∑ z ∈ F r, (f z).card) ≤ A n r := by
    rw [←card_biUnion dis]
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hx
    obtain ⟨xm,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨xm,eq.symm ▸ (hv z hz).2.2.2.2⟩
  apply le_trans _ (Nat.cast_le.mpr bound)
  rw [Nat.cast_sum]
  refine sum_le_sum fun z hz => ?_
  have big := (mem_Icc.mp (mem_filter.mp hz).1).1
  have dp : 0 < d z := Nat.log_pos (by decide : 1<3) (by omega : 3 ≤ 4*z)
  obtain ⟨_,lo,hi,nd,_⟩ := hv z hz
  have h := (Conjectures.Collatz.GapUniform n (d z) (4*v z) dp lo hi nd).1
  rw [div_le_iff₀ (by dsimp [q];positivity),mul_comm _ (q (d z) : ℝ)]
  exact_mod_cast h
