import Conjectures.OddPerfect.UpwardOrderUnconditional.AbcCyclotomic
import Conjectures.OddPerfect.UpwardOrderUnconditional.MDFinite

namespace UpwardOrder.Abc
open Finset OAI.NumberTheory.ABC.Effective
noncomputable section

def base (S : Finset ℕ) := ∏ p ∈ S, p
def margin (S : Finset ℕ) : ℝ := 1 / (2000 * (base S : ℝ))
def start (S : Finset ℕ) : ℕ :=
  max (MD.threshold S) ((cutoff (margin S) * base S)^2000)

variable {S : Finset ℕ} {x y n : ℕ}

theorem base_pos (pr : ∀ p ∈ S, Nat.Prime p) : 0 < base S :=
  prod_pos fun p hp => (pr p hp).pos

theorem part_radical (pr : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    R (MD.part S m) ≤ base S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [R, OAI.NumberTheory.ABC.radical, MD.part,base]
  | @insert p S hp ih =>
    have ht := ih (fun q hq => pr q (mem_insert_of_mem hq))
    have h := rpow (pr p (mem_insert_self _ _)).pos (m.factorization p)
    simp only [MD.part,base,prod_insert hp] at ht ⊢
    exact (rmul _ _).trans (Nat.mul_le_mul h ht)

theorem fixed_inputs (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p) :
    MD.FixedInputs S (start S) := by
  intro d hr x hx hX
  obtain ⟨hd,_,p,hp,hdiv⟩ := hr
  have hbp := base_pos pr
  have hδ : 0 < margin S := by unfold margin; positivity
  have ht : 0 < cutoff (margin S) := pow_pos (by decide : 0 < 3) _
  have hdle : d ≤ base S := by
    have hpp := (pr p hp).one_lt
    have hp' : p ∣ base S := dvd_prod_of_mem (fun q => q) hp
    exact (Nat.le_of_dvd (by omega) hdiv).trans
      ((Nat.sub_le _ _).trans (Nat.le_of_dvd hbp hp'))
  have hcoef : 2000 * ((d:ℝ) * margin S) ≤ 1 := by
    rw [margin, ← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdle) (by norm_num)
  have hlo := lmono (pow_pos (Nat.mul_pos ht hbp) 2000)
    ((le_max_right _ _).trans hX)
  rw [lpow,lmul ht hbp] at hlo
  norm_num only [Nat.cast_ofNat] at hlo
  have hF : 0 < MD.phiVal d x :=
    (Nat.zero_le _).trans_lt (Polynomial.sub_one_lt_natAbs_cyclotomic_eval hd hx.one_lt.ne')
  have hl := divisor_loss abc hx.one_lt (by omega : 0 < d) (MD.part_dvd S hF) hδ
  have hr := lmono (rpos _) (part_radical pr (MD.phiVal d x))
  have hc := mul_le_mul_of_nonneg_right hcoef (lnonneg hx.pos)
  change 1000 * L (MD.part S (MD.phiVal d x)) ≤ 1001 * L x
  linarith

theorem single (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p) :
    MD.Single S (start S) :=
  MD.reduce_single pr (le_max_left _ _) (fixed_inputs abc pr)

/-- For all odd indices at least five the residual is necessarily large
on a non-fast edge. This *adds* it to the charged set in MD. -/
theorem high_order_heavy (abc : EffectiveAbc) (pr : ∀ p ∈ S, Nat.Prime p)
    (hx : start S ≤ x) (hin : x ∈ incoming n y) (hy : y.Prime)
    (he : Even (n.factorization x)) (h5 : 5 ≤ MD.idx x y) (hs : ¬MD.fast x y) :
    MD.heavy S x y ∧ 991 * MD.L x < 1000 * MD.L (MD.residual S x y) := by
  have px := Nat.prime_of_mem_primeFactors (mem_filter.mp hin).1
  obtain ⟨hd,ho,_,hdv,_⟩ := MD.ordered_edge hin hy he
  have h16 : 16 ≤ x := le_trans (le_max_left _ _) ((le_max_left _ _).trans hx)
  have hh := MD.phi_big h5 ho h16
  have h3 := pow_pos px.pos 3
  have hb := MD.row_split S hy.pos (h3.trans hh) hdv
  have ht : MD.L (x^3) < MD.L (MD.phiVal (MD.idx x y) x) :=
    Real.log_lt_log (by exact_mod_cast h3) (by exact_mod_cast hh)
  rw [MD.Lpow] at ht
  norm_num only [Nat.cast_ofNat] at ht
  have h1 := single abc pr x px hx _ hd ho
  have hy' : 1000 * MD.L y ≤ 1008 * MD.L x := le_of_not_gt hs
  have h2 := MD.Lpos px.one_lt
  exact ⟨⟨hs,by linarith⟩,by linarith⟩

/-- The only analytic premise left in the finite reduction is the
simultaneous cubic exclusion. The number and depth of charged steps remain. -/
theorem packing (abc : EffectiveAbc) (D : ℕ) (hodd : Odd n) (hn : n.Perfect)
    (pr : ∀ p ∈ S, Nat.Prime p) {X : ℕ} (hX : start S ≤ X)
    (hsep : MD.relevant S 3 → MD.Separate S X) :
    ∃ V f, MD.Packing n V f ∧ (MD.marks n D V f).card = MD.maxMarks n D ∧
      (MD.maxMarks n D : ℝ) ≤ MD.tiny X + 3 +
        3 * (MD.largeRows n S V f).card + 340 * MD.drops n S V f :=
  MD.finite_bound D hodd hn pr ((le_max_left _ _).trans hX)
    (fun d hr x hp hx => fixed_inputs abc pr d hr x hp (hX.trans hx)) hsep

#print axioms base_pos
#print axioms part_radical
#print axioms fixed_inputs
#print axioms single
#print axioms high_order_heavy
#print axioms packing
end
end UpwardOrder.Abc
