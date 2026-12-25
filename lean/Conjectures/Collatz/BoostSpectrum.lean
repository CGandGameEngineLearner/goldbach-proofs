import Mathlib
import Conjectures.Collatz.ScaleProfile
import Conjectures.Collatz.ScaleEnvelope
import Conjectures.Collatz.BoostCutoff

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

private def layer (T : ℕ → ℕ) (r y : ℕ) :=
  periodic T r (run T 2 y) && !(periodic T r (T y))

/-- A point of exact entrance time two cannot lose that status when the
period bound is enlarged. Any return of the predecessor would transport
the original shorter period back to it. -/
private lemma layer_mono {T : ℕ → ℕ} {r s y : ℕ} (h : r ≤ s)
    (inr : layer T r y = true) : layer T s y = true := by
  simp only [layer,Bool.and_eq_true,Bool.not_eq_true'] at inr ⊢
  obtain ⟨pos,a,pa,ar,per⟩ := periods.mp inr.1
  refine ⟨periods.mpr ⟨pos,a,pa,ar.trans h,per⟩, ?_⟩
  by_contra! back
  have back : periodic T s (T y) = true := by
    cases q : periodic T s (T y) with
    | true => rfl
    | false => exact False.elim (back q)
  obtain ⟨py,b,pb,_,ret⟩ := periods.mp back
  change run T a (run T 1 (T y)) = run T 1 (T y) at per
  have cyc : run T a (T y) = T y := by
    calc
      _ = run T (b+a) (T y) := by rw [add,ret]
      _ = run T (1+a+(b-1)) (T y) := by rw [show b+a=1+a+(b-1) by omega]
      _ = T y := by
        rw [add,add T 1 a,per,←add,show 1+(b-1)=b by omega,ret]
  have q : periodic T r (T y) = true := periods.mpr ⟨py,a,pa,ar,cyc⟩
  exact Bool.false_ne_true (inr.2.symm.trans q)

private def count (T : ℕ → ℕ) (n r : ℕ) :=
  ((Ico (2^n) (2^(n+1))).filter fun x => layer T r (run T n x) = true).card

private lemma count_mono {T : ℕ → ℕ} {n r s : ℕ} (h : r ≤ s) :
    count T n r ≤ count T n s := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,a⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,layer_mono h a⟩

end CycleTail

/-- Polynomial growth forces arbitrarily late dyadic ratios below any
fixed rational threshold strictly above 2^d, even when initial terms vanish. -/
private lemma slow_scales (f : ℕ → ℕ) (d p q L : ℕ) (above : q*2^d < p)
    (cap : ∀ n, L ≤ n → f n ≤ (4*n)^d) :
    ∃ n, L ≤ n ∧ q*f (2*n) ≤ p*f n := by
  by_contra! fast
  have start := fast L le_rfl
  let m := 2*L
  have pos : 0 < f m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt start)
  let b := q*2^d
  have bpos : 0 < b := Nat.mul_pos (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt start))
    (Nat.two_pow_pos _)
  have late (i : ℕ) : L ≤ 2^i*m :=
    le_trans (by unfold m;omega : L ≤ m) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i))
  have trend (i : ℕ) : (i+b)*(2^i)^d ≤ b*f (2^i*m) := by
    induction i with
    | zero => simpa using Nat.le_mul_of_pos_right b pos
    | succ i ih =>
      have t : (i+1+b)*b ≤ (i+b)*p := by
        change b < p at above
        nlinarith [Nat.mul_le_mul_left (i+b) (show b+1 ≤ p from above)]
      have e := (fast _ (late i)).le
      rw [pow_succ',mul_assoc 2 (2^i) m,mul_pow]
      apply Nat.le_of_mul_le_mul_right _ bpos
      calc
        _ = (i+1+b)*b*(2^i)^d*2^d := by ring
        _ ≤ (i+b)*p*(2^i)^d*2^d := by gcongr
        _ = (i+b)*(2^i)^d*(p*2^d) := by ring
        _ ≤ b*f (2^i*m)*(p*2^d) := Nat.mul_le_mul_right _ ih
        _ = (p*f (2^i*m))*(b*2^d) := by ring
        _ ≤ (q*f (2*(2^i*m)))*(b*2^d) := Nat.mul_le_mul_right _ e
        _ = _ := by unfold b;ring
  let i := b*(4*m)^d
  have t := (trend i).trans (Nat.mul_le_mul_left b (cap _ (late i)))
  rw [show 4*(2^i*m)=4*m*2^i by ring,mul_pow,←mul_assoc b] at t
  have e : i+b ≤ i := Nat.le_of_mul_le_mul_right t (by positivity)
  omega

theorem Conjectures.Collatz.BoostSpectrum : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => Tn a y = y)).card); let Y : ℕ → ℕ → Bool := fun r y => P r (Tn 2 y) && !(P r (T y)); let S : ℕ → ℕ → Finset ℕ := fun n r => (I n).filter (fun x => Y r (Tn n x) = true); let A : ℕ → ℕ → ℕ := fun n r => (S n r).card; ∀ D : ℕ, 0 < D → ((∀ x p : ℕ, 2 < x → 0 < p → Tn p x = x → 4 * x < 3 ^ D) ↔ (∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ 2 * A (2 * n) n ≤ (2 ^ (D + 1) - 1) * A n n)))) := by
  classical
  intro T Tn I P Y S A D hd
  constructor
  · intro bound L
    let H := fun r => ((Icc 3 (6^r)).filter (fun z => P r z = true)).sup (fun z => z)
    let d := fun r => Nat.log 3 (4*H r)
    have above : 2 * 2^(D-1) < 2^(D+1)-1 := by
      rw [pow_succ,←pow_succ',show D-1+1=D by omega]
      have : 1 < 2^D := Nat.one_lt_two_pow hd.ne'
      omega
    have cap (n : ℕ) (hn : L+1 ≤ n) : A n n ≤ (4*n)^(D-1) := by
      have h := Conjectures.Collatz.ScaleEnvelope n
      have estimate : d n ≤ D-1 := by
        rcases eq_zero_or_pos (H n) with z|p
        · simp [d,z]
        obtain ⟨large,ret⟩ := h.2.1 p
        obtain ⟨_,t,pt,_,rt⟩ := (CycleTail.periods (T:=T) (r:=n) (x:=H n)).mp ret
        have l : d n < D := Nat.log_lt_of_lt_pow (by omega : 4*H n ≠ 0)
          (bound _ t large pt rt)
        omega
      have prof := Conjectures.Collatz.ScaleProfile n n
      rcases eq_zero_or_pos (d n) with z|p
      · exact (prof.1 z).le.trans (Nat.zero_le _)
      have pos : 0 < 4*n := by omega
      have u : A n n * d n ^ d n ≤ (4*n)^d n := prof.2.1 p h.2.2
      exact (Nat.le_mul_of_pos_right _ Nat.pow_self_pos).trans
        (u.trans (Nat.pow_le_pow_right pos estimate))
    obtain ⟨n,hn,small⟩ := slow_scales (fun m => A m m) (D-1) _ 2 (L+1) above cap
    have le : A (2*n) n ≤ A (2*n) (2*n) :=
      CycleTail.count_mono (T:=T) (n:=2*n) (r:=n) (s:=2*n) (by omega)
    exact ⟨n,by omega,(Nat.mul_le_mul_left _ le).trans small⟩
  · intro frequent x p hx hp cyc
    obtain ⟨n,hn,good⟩ := frequent (16*12^D*D^2*D.factorial+1+8*(p+1))
    exact Conjectures.Collatz.BoostCutoff n D hd (by omega) good x p hx hp (by omega) cyc
