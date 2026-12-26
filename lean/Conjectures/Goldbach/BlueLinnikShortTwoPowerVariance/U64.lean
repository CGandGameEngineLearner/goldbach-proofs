import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U63
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger064 for the common LinnikFiveUnconditional environment.

/- AsterFiber -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

variable {K : Type} [DecidableEq K]

def kernel (r : ℝ) (z : I → K) (v : I → ℂ) : Kernel I :=
  fun i j => if z i = z j then (r:ℂ)*v i*conj (v j) else 0

def bucket (z : I → K) (v : I → ℂ) (k : K) := ∑ i : I, if z i = k then v i else 0

lemma bucket_eq (z : I → K) (v : I → ℂ) :
    ∑ k ∈ univ.image z, ((‖bucket z v k‖^2:ℝ):ℂ) =
    ∑ i, ∑ j, if z i = z j then v i*conj (v j) else 0 := by
  simp only [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,bucket,map_sum,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (z i) (mem_image_of_mem z (mem_univ i))]
  · by_cases h : z i = z j <;> simp [h,eq_comm]
  intro k _ hk
  simp [Ne.symm hk]

lemma bill_kernel (r : ℝ) (c : I → ℂ) (z : I → K) (v : I → ℂ) :
    bill c (kernel r z v) = r * ∑ k ∈ univ.image z, ‖bucket z (c*v) k‖^2 := by
  have h := congrArg (fun t => (r:ℂ)*t) (bucket_eq z (c*v))
  rw [←Complex.ofReal_sum] at h
  have ht : (∑ i, ∑ j, c i * conj (c j) * kernel r z v i j) =
      ((r * ∑ k ∈ univ.image z, ‖bucket z (c*v) k‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_mul, h]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [kernel,Pi.mul_apply,map_mul]
      split_ifs <;> ring
  rw [bill,ht,Complex.ofReal_re]

end
end Linnik2.Aster

end

/- AsterToll -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

def ratio (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p:ℝ)/(p-1))
def base (a : ∀ p, I → ZMod p) (s : Finset ℕ) (i : I) : ∀ p : s, ZMod p.val :=
  fun p => a p i
def active (a : ∀ p, I → ZMod p) (s : Finset ℕ) (i : I) := ∀ p ∈ s, a p i ≠ 0

def cover (a : ∀ p, I → ZMod p) (S s : Finset ℕ) (i : I) :=
  if active a s i then ∏ p ∈ S \ s, entry p (a p i) else 0

omit [Fintype I] in
lemma products (F : ℕ → Kernel I) (S : Finset ℕ) (i j : I) :
    (∏ p ∈ S, F p) i j = ∏ p ∈ S, F p i j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,Pi.mul_apply,Pi.mul_apply,ih]

omit [Fintype I] in
lemma base_eq (a : ∀ p, I → ZMod p) (s : Finset ℕ) (i j : I) :
    base a s i = base a s j ↔ ∀ p ∈ s, a p i = a p j :=
  ⟨fun h p hp => congrFun h ⟨p,hp⟩,fun h => funext fun p => h _ p.property⟩

omit [Fintype I] in
lemma run_branch (a : ∀ p, I → ZMod p) (s : Finset ℕ) (i j : I) :
    (∏ p ∈ s, branch p (a p)) i j =
    if base a s i = base a s j ∧ active a s i then (ratio s:ℂ) else 0 := by
  rw [products]
  split_ifs with h <;> simp only [base_eq] at h
  · rw [ratio,Complex.ofReal_prod]
    exact prod_congr rfl fun p hp => by
      rw [branch,ite_eq_left (And.intro (h.1 p hp) (h.2 p hp))]
      simp
  have hn : ∃ p ∈ s, ¬(a p i = a p j ∧ a p i ≠ 0) := by
    by_contra! he
    exact h ⟨fun p hp => (he p hp).1,fun p hp => (he p hp).2⟩
  obtain ⟨p,hp,he⟩ := hn
  exact prod_eq_zero hp (by rw [branch,ite_eq_right he])

omit [Fintype I] in
lemma run_tip (a : ∀ p, I → ZMod p) (s : Finset ℕ) (i j : I) :
    (∏ p ∈ s, tip p (a p)) i j =
    (∏ p ∈ s, entry p (a p i)) * conj (∏ p ∈ s, entry p (a p j)) := by
  rw [products,map_prod,←prod_mul_distrib]
  rfl

end
end Linnik2.Aster

end

/- AsterSigned -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

omit [Fintype I] in
lemma toll_eq (a : ∀ p, I → ZMod p) (S s : Finset ℕ) :
    toll a S s = kernel (ratio s) (base a s) (cover a S s) := by
  funext i j
  rw [toll,part,Pi.mul_apply,Pi.mul_apply,run_branch,run_tip,kernel]
  by_cases h : base a s i = base a s j
  · by_cases hi : active a s i
    · have hj : active a s j := fun p hp => by
        rw [←(base_eq ..).mp h p hp]
        exact hi p hp
      simp [h,hi,hj,cover,mul_assoc]
    simp [hi,cover]
  simp [h]

def amount (a : ∀ p, I → ZMod p) (c : I → ℂ) (S s : Finset ℕ) :=
  ratio s * ∑ k ∈ univ.image (base a s), ‖bucket (base a s) (c*cover a S s) k‖^2

lemma toll_bill (a : ∀ p, I → ZMod p) (c : I → ℂ) (S s : Finset ℕ) :
    bill c (toll a S s) = amount a c S s := by
  rw [toll_eq,amount,bill_kernel]

namespace Plot
variable (w : Plot)

theorem signed (a : ∀ p, I → ZMod p) (c : I → ℂ)
    (W : Finset (Finset ℕ)) (hw : W ⊆ w.primes.powerset.erase ∅) :
    (𝔼 t, ‖∑ i, c i * w.pulse a t i‖^2) + (∑ s ∈ W, bill c (loss a w.primes s)) ≤
      ∑ s ∈ w.primes.powerset, amount a c w.primes s := by
  simpa only [toll_bill] using w.orthogonal a c W hw

theorem main (a : ∀ p, I → ZMod p) (c : I → ℂ) :
    (𝔼 t, ‖∑ i, c i * w.pulse a t i‖^2) ≤
      ∑ s ∈ w.primes.powerset, amount a c w.primes s := by
  simpa only [sum_empty,add_zero] using w.signed a c ∅ (empty_subset _)

end Plot

end
end Linnik2.Aster

end

/- AsterPeriod -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

variable {σ : Equiv.Perm I} {f g : I → ℂ} {q r : ℕ}

def Still (σ : Equiv.Perm I) (f : I → ℂ) (q : ℕ) : Prop :=
  ∀ i, f ((σ^q) i) = f i

omit [Fintype I] in
lemma Still.multiples (h : Still σ f q) (k : ℕ) : Still σ f (q*k) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Nat.mul_succ,Nat.add_comm,pow_add,Equiv.Perm.mul_apply,h,ih]

omit [Fintype I] in
lemma Still.mod (hf : Still σ f p) (hg : Still σ f q) : Still σ f (q % p) := by
  intro i
  calc
    f ((σ^(q % p)) i) = f ((σ^(p*(q/p))) ((σ^(q % p)) i)) := (hf.multiples _ _).symm
    _ = _ := by
      rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_comm,Nat.mod_add_div,hg]

omit [Fintype I] in
lemma Still.gcd (hf : Still σ f p) (hg : Still σ f q) : Still σ f (p.gcd q) := by
  induction p,q using Nat.gcd.induction with
  | H0 n => simpa using hg
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (hf.mod hg) hf

omit [Fintype I] in
lemma Still.dvd (hf : Still σ f p) (h : p ∣ q) : Still σ f q := by
  obtain ⟨k,rfl⟩ := h
  exact hf.multiples k

def fold (σ : Equiv.Perm I) (n q : ℕ) (f : I → ℂ) (i : I) :=
  𝔼 j : Fin n, f ((σ^(q*j.val)) i)

omit [Fintype I] in
lemma Still.fold (h : Still σ f p) (n q : ℕ) : Still σ (Aster.fold σ n q f) p := by
  intro i
  apply expect_congr rfl
  intro j _
  rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_comm,pow_add,Equiv.Perm.mul_apply,h]

omit [Fintype I] in
lemma fold_still (h : Still σ f n) (q : ℕ) : Still σ (fold σ n q f) q := by
  intro i
  let w (k : ℕ) := f ((σ^(q*k)) i)
  have hw : w n = w 0 := by
    simp only [w,Nat.mul_zero,pow_zero,Equiv.Perm.one_apply]
    rw [Nat.mul_comm,h.multiples]
  have ha (j : Fin n) : f ((σ^(q*j.val)) ((σ^q) i)) = w (j.val+1) := by
    rw [←Equiv.Perm.mul_apply,←pow_add,←Nat.mul_succ]
  simp only [fold,ha,Finset.expect]
  congr 1
  change (∑ j : Fin n, (fun k => w (k+1)) j.val) = ∑ j : Fin n, w j.val
  rw [Fin.sum_univ_eq_sum_range (fun k => w (k+1)),Fin.sum_univ_eq_sum_range w]
  exact add_right_cancel
    (show (∑ j ∈ range n, w (j+1)) + w 0 = (∑ j ∈ range n, w j) + w 0 from by
      rw [←sum_range_succ',sum_range_succ,hw])

end
end Linnik2.Aster

end

/- AsterAverage -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}
variable {σ : Equiv.Perm I} {f g : I → ℂ} {q r : ℕ}
variable [NeZero n]

lemma average_left (f : I → ℂ) (h : Still σ g q) :
    (𝔼 i, fold σ n q f i * g i) = 𝔼 i, f i * g i := by
  simp only [fold,expect_mul]
  rw [expect_comm]
  have e (j : Fin n) : (𝔼 i, f ((σ^(q*j.val)) i)*g i) = 𝔼 i, f i*g i := by
    exact Fintype.expect_equiv (σ^(q*j.val)) _ _ fun i => by rw [h.multiples j.val]
  simp only [e,expect_const univ_nonempty]

lemma average_right (g : I → ℂ) (h : Still σ f q) :
    (𝔼 i, f i * fold σ n q g i) = 𝔼 i, f i * g i := by
  simpa only [mul_comm] using average_left (n:=n) g h

lemma fold_gcd (hf : Still σ f p) (hg : Still σ g q) (hn : Still σ f n) (hm : Still σ g n) :
    (𝔼 i, f i * g i) = 𝔼 i, fold σ n (p.gcd q) f i * fold σ n (p.gcd q) g i := by
  have e : Still σ (fold σ n q f) (p.gcd q) := (hf.fold n q).gcd (fold_still hn q)
  have a := fold_still hm (p.gcd q)
  calc
    _ = 𝔼 i, fold σ n q f i * g i := (average_left f hg).symm
    _ = 𝔼 i, fold σ n q f i * fold σ n (p.gcd q) g i := (average_right g e).symm
    _ = 𝔼 i, f i * fold σ n (p.gcd q) g i := average_left f (hg.fold n (p.gcd q))
    _ = _ := (average_left f a).symm

lemma star_avg (f : I → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

theorem common (hf : Still σ f p) (hg : Still σ g q) (hn : Still σ f n) (hm : Still σ g n) :
    (𝔼 i, f i * conj (g i)) =
      𝔼 i, fold σ n (p.gcd q) f i * conj (fold σ n (p.gcd q) g i) := by
  have eg : Still σ (fun i => conj (g i)) q := fun i => congrArg conj (hg i)
  simpa only [fold,star_avg] using fold_gcd hf eg hn (show Still σ (fun i => conj (g i)) n from fun i => congrArg conj (hm i))

end
end Linnik2.Aster

end

/- AsterTeam -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}
variable {σ : Equiv.Perm I} {f g : I → ℂ} {q r : ℕ}
variable [NeZero n]

variable {τ : Equiv.Perm I}

omit [Fintype I] in
lemma Still.other (h : Still σ f p) (w : Commute σ τ) (n q : ℕ) :
    Still σ (Aster.fold τ n q f) p := by
  intro i
  apply expect_congr rfl
  intro j _
  rw [←Equiv.Perm.mul_apply,←((w.pow_left p).pow_right (q*j.val)).eq,
    Equiv.Perm.mul_apply,h]

omit [Fintype I] in
lemma Still.self (h : Still σ f p) : Aster.fold σ n p f = f := by
  funext i
  have ee (j : Fin n) : f ((σ^(p*j.val)) i) = f i := h.multiples j.val i
  simp only [Aster.fold,ee,expect_const univ_nonempty]

omit [Fintype I] in
theorem tandem {m : ℕ} (h : Still (σ*τ) f q) (w : Commute σ τ)
    (hτ : Still τ f m) (hq : q ∣ m) : Still σ f m := by
  intro i
  have e := h.dvd hq i
  rwa [w.eq,w.symm.mul_pow,Equiv.Perm.mul_apply,hτ] at e

omit [Fintype I] in
theorem tandem_zero {m : ℕ} (h : Still (σ*τ) f q) (w : Commute σ τ)
    (hτ : Still τ f m) (hq : q ∣ m) (hh : Aster.fold σ n m f = 0) : f = 0 :=
  ((tandem h w hτ hq).self (n:=n)).symm.trans hh

theorem apart (hf : Aster.fold σ n p f = 0) (hg : Still σ g q) (hd : q ∣ p) :
    (𝔼 i, f i * conj (g i)) = 0 := by
  have h : Still σ (fun i => conj (g i)) p := fun i => congrArg conj (hg.dvd hd i)
  rw [←average_left (n:=n) f h,hf]
  simp

lemma twice (hf : Still σ f p) (hg : Still σ g q) (hn : Still σ f n) (hm : Still σ g n)
    (h'f : Still τ f p) (h'g : Still τ g q) (h'n : Still τ f n) (h'm : Still τ g n)
    (w : Commute τ σ) :
    (𝔼 i, f i * conj (g i)) =
    𝔼 i, Aster.fold τ n (p.gcd q) (Aster.fold σ n (p.gcd q) f) i *
      conj (Aster.fold τ n (p.gcd q) (Aster.fold σ n (p.gcd q) g) i) := by
  rw [common hf hg hn hm]
  exact common (h'f.other w _ _) (h'g.other w _ _) (h'n.other w _ _) (h'm.other w _ _)

end
end Linnik2.Aster

end

/- AsterSlices -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}
variable {σ : Equiv.Perm I} {f g : I → ℂ} {q r : ℕ}
variable [NeZero n]

def rolls (S : List (Equiv.Perm I)) (n g : ℕ) (f : I → ℂ) : I → ℂ :=
  S.foldl (fun F τ => fold τ n g F) f

variable {S : List (Equiv.Perm I)}

omit [Fintype I] [NeZero n] in
lemma rolls_nil : rolls [] n q f = f := rfl

omit [Fintype I] [NeZero n] in
lemma rolls_cons : rolls (σ::S) n q f = rolls S n q (fold σ n q f) := rfl

def Rigid (S : List (Equiv.Perm I)) (f : I → ℂ) (p : ℕ) : Prop :=
  ∀ τ ∈ S, Still τ f p

omit [Fintype I] in
lemma Rigid.pass (hf : Rigid (σ::S) f p) (hw : ∀ τ ∈ S, Commute σ τ) (n q : ℕ) :
    Rigid S (fold σ n q f) p := by
  intro τ ht
  exact (hf τ (List.mem_cons_of_mem _ ht)).other (hw τ ht).symm _ _

theorem periodic_product (hs : S.Pairwise Commute)
    (hf : Rigid S f p) (hg : Rigid S g q) (hp : p ∣ n) (hq : q ∣ n) :
    (𝔼 i, f i * conj (g i)) =
    𝔼 i, rolls S n (p.gcd q) f i * conj (rolls S n (p.gcd q) g i) := by
  induction S generalizing f g with
  | nil => rfl
  | cons σ S ih =>
    obtain ⟨hw,ht⟩ := List.pairwise_cons.mp hs
    have a := hf σ List.mem_cons_self
    have b := hg σ List.mem_cons_self
    rw [common a b (a.dvd hp) (b.dvd hq)]
    exact ih ht (hf.pass hw _ _) (hg.pass hw _ _)

end
end Linnik2.Aster

end

/- AsterReduce -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}
open Linnik2.Arcade
variable {S : List (Equiv.Perm I)} {σ : Equiv.Perm I} {q r d u : ℕ} {f : I → ℂ}
variable [NeZero n]

lemma fold_moment (σ : Equiv.Perm I) (q : ℕ) (f : I → ℂ) :
    (𝔼 i, ‖fold σ n q f i‖^2) ≤ 𝔼 i, ‖f i‖^2 := by
  have a (i : I) : ‖fold σ n q f i‖^2 ≤ 𝔼 j : Fin n, ‖f ((σ^(q*j.val)) i)‖^2 := by
    have e := center_variance (fun j : Fin n => f ((σ^(q*j.val)) i))
    exact sub_nonneg.mp (e ▸ expect_nonneg fun _ _ => sq_nonneg _)
  refine (expect_le_expect fun i _ => a i).trans_eq ?_
  rw [expect_comm]
  have b (j : Fin n) : (𝔼 i, ‖f ((σ^(q*j.val)) i)‖^2) = 𝔼 i, ‖f i‖^2 :=
    Fintype.expect_equiv (σ^(q*j.val)) _ _ (fun _ => rfl)
  simp only [b,expect_const univ_nonempty]

theorem rolls_moment (S : List (Equiv.Perm I)) (q : ℕ) (f : I → ℂ) :
    (𝔼 i, ‖rolls S n q f i‖^2) ≤ 𝔼 i, ‖f i‖^2 := by
  induction S generalizing f with
  | nil => exact le_rfl
  | cons σ S ih => exact (ih _).trans (fold_moment σ q f)

def settle (S : List (Equiv.Perm I)) (n p : ℕ) (F : I → ZMod q → ℂ) (i : I) (x : ZMod q) :=
  rolls S n p (fun j => F j x) i

omit [Fintype I] [NeZero n] in
lemma settle_harmonic [NeZero q] (S : List (Equiv.Perm I)) (n p : ℕ) {F : I → ZMod q → ℂ}
    (h : Harmonic F) : Harmonic (settle S n p F) := by
  induction S generalizing F with
  | nil => exact h
  | cons σ S ih =>
    apply ih (F:=fun i x => fold σ n p (fun j => F j x) i)
    intro i
    choose e he using h
    refine ⟨fun a => 𝔼 j : Fin n, e ((σ^(p*j.val)) i) a,?_⟩
    funext x
    simp only [fold,he,mean_band]

variable [NeZero d]

theorem settle_debit (h : d.Coprime u) (S : List (Equiv.Perm I)) (p : ℕ)
    (F : I → ZMod (d*u) → ℂ) : debit h (settle S n p F) ≤ debit h F := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  unfold Arcade.projected
  rw [expect_comm,expect_comm (f:=fun i (b : (ZMod d)ˣ) => ‖F i (cut h b.val)‖^2)]
  exact expect_le_expect fun b _ => rolls_moment S p (fun i => F i (cut h b.val))

end
end Linnik2.Aster

end

/- AsterMatrix -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}
open Linnik2.Arcade
variable {S : List (Equiv.Perm I)} {σ : Equiv.Perm I} {q r d u : ℕ} {f : I → ℂ}
variable [NeZero n]

variable {T : Finset ℕ} {F : (q : ℕ) → I → ZMod q → ℂ} {P : ℕ → ℕ → ℝ}
variable {C : ℕ → ℕ → ℕ → ℝ} {L : ℕ → ℕ}

def due (P : ℕ → ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) (p q d : ℕ) :=
  min (P q d) (1/((q/d).totient:ℝ) * √((d:ℝ)/d.totient * (q/d).totient * C p q d))

structure Quote (S : List (Equiv.Perm I)) (n : ℕ) (T : Finset ℕ)
    (F : (q : ℕ) → I → ZMod q → ℂ) (P : ℕ → ℕ → ℝ)
    (C : ℕ → ℕ → ℕ → ℝ) (L : ℕ → ℕ) : Prop where
  prices : Prices T F P
  bound : ∀ p : ℕ, ∀ q ∈ T, ∀ [NeZero q], ∀ d, d ∣ q → area (settle S n p (F q)) ≤ C p q d
  commute : S.Pairwise Commute
  rigid : ∀ q ∈ T, ∀ x, Rigid S (fun i => F q i x) (L q)
  period : ∀ q ∈ T, L q ∣ n

lemma Quote.reduce (w : Quote S n T F P C L) (p : ℕ) :
    Prices T (fun q => settle S n p (F q)) (due P C p) where
  harmonic hq := settle_harmonic _ _ _ (w.prices.harmonic hq)
  bound := by
    intro d u _ _ hq h
    apply le_min
    · exact (settle_debit h _ _ _).trans (w.prices.bound hq h)
    · rw [Nat.mul_div_cancel_left _ (NeZero.pos _)]
      refine (debit_bound h (settle_harmonic S n p (w.prices.harmonic hq))).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (w.bound p _ hq _ (dvd_mul_right _ _)) (by positivity))) (by positivity)

variable [NeZero Q]

lemma Quote.gcd (w : Quote S n T F P C L) (hs : Squarefree Q) (hd : T ⊆ Q.divisors)
    (hq : q ∈ T) (hr : r ∈ T) :
    ‖𝔼 i, 𝔼 b : (ZMod Q)ˣ, F q i b.val.cast * conj (F r i b.val.cast)‖ ≤
      due P C ((L q).gcd (L r)) q (q.gcd r) * due P C ((L q).gcd (L r)) r (q.gcd r) := by
  refine le_trans (le_of_eq ?_) ((w.reduce _).unit_pair hs hd hq hr)
  apply congrArg (fun x : ℂ => ‖x‖)
  rw [expect_comm,expect_comm (f:=fun i (b : (ZMod Q)ˣ) =>
    settle S n ((L q).gcd (L r)) (F q) i b.val.cast *
    conj (settle S n ((L q).gcd (L r)) (F r) i b.val.cast))]
  exact expect_congr rfl fun b _ => periodic_product w.commute
    (w.rigid _ hq b.val.cast) (w.rigid _ hr b.val.cast) (w.period _ hq) (w.period _ hr)

theorem Quote.main (w : Quote S n T F P C L) (hs : Squarefree Q) (hd : T ⊆ Q.divisors) :
    (𝔼 i, 𝔼 b : (ZMod Q)ˣ, ‖∑ q ∈ T, F q i b.val.cast‖^2) ≤
      ∑ q ∈ T, ∑ r ∈ T, due P C ((L q).gcd (L r)) q (q.gcd r) *
        due P C ((L q).gcd (L r)) r (q.gcd r) :=
  cross_mass (fun q i (b : (ZMod Q)ˣ) => F q i b.val.cast)
    (fun q r => due P C ((L q).gcd (L r)) q (q.gcd r) *
      due P C ((L q).gcd (L r)) r (q.gcd r)) (fun _ hq _ hr => w.gcd hs hd hq hr)

end
end Linnik2.Aster

end

/- BriarPrice -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

/-- Contribution of one coefficient, allowing any signed test with absolute value at most r. -/
def fine (c r x : ℝ) := min (x^2/c) (2*r*|x|)
lemma fine_nonneg (hc : 0 < c) (hr : 0 ≤ r) (x : ℝ) : 0 ≤ fine c r x :=
  le_min (div_nonneg (sq_nonneg _) hc.le) (by positivity)

lemma fine_apply (hc : 0 < c) (hu : |u| ≤ r) (v : ℝ) :
    2 * |u*v| ≤ c*u^2 + fine c r v := by
  rw [fine,← sub_le_iff_le_add',abs_mul]
  apply le_min
  · rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c*|u|-|v|), congrArg (c^2 * ·) (sq_abs u),sq_abs v]
  · nlinarith only [mul_nonneg hc.le (sq_nonneg u),mul_le_mul_of_nonneg_right hu (abs_nonneg v)]

lemma fine_pay (hc : 0 < c) (hr : 0 ≤ r) (hs : 0 ≤ s) (v t : ℝ) :
    t * fine c r v ≤ s*(v^2/c) + 2*r*(max 0 (t-s) * |v|) := by
  have hf := fine_nonneg hc hr v
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (v^2/c) (2*r*|v|)) hs
  have h₂ := mul_le_mul (le_max_right 0 (t-s)) (show fine c r v ≤ 2*r*|v| from min_le_right ..)
    hf (le_max_left ..)
  change s * fine c r v ≤ _ at h₁
  nlinarith only [h₁,h₂]

end
end Linnik2.Briar

end

/- BriarPush -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

/-- The output density of the random location, relative to uniform measure. -/
def Density (loc : B → I → X) (G : X → ℝ) : Prop :=
  ∀ F : X → ℝ, (𝔼 b, 𝔼 i, F (loc b i)) = 𝔼 x, G x * F x

def pool (loc : B → I → X) (F : X → ℝ) (c r : ℝ) (b : B) : ℝ :=
  𝔼 i, fine c r (F (loc b i))

omit [Fintype B] [Fintype X] in
lemma pool_nonneg (hc : 0 < c) (hr : 0 ≤ r) (b : B) :
    0 ≤ pool loc F c r b := expect_nonneg fun _ _ => fine_nonneg hc hr _

omit [Fintype B] [Fintype X] in
theorem row (hc : 0 < c) (b : B) (v : I → ℝ) (hv : ∀ i, |v i| ≤ r) :
    2 * |𝔼 i, v i * F (loc b i)| ≤ c*(𝔼 i, (v i)^2) + pool loc F c r b := by
  refine (mul_le_mul_of_nonneg_left (abs_expect_le _ _) (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  rw [pool,mul_expect,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ => fine_apply hc (hv i) _

theorem Density.mean (h : Density loc G) (hc : 0 < c) (hr : 0 ≤ r)
    (hh : ∀ x, 0 ≤ H x) :
    (𝔼 b, pool loc F c r b) ≤
      (𝔼 x, H x * (F x)^2)/c + 2*r*(𝔼 x, max 0 (G x-H x) * |F x|) := by
  unfold pool
  rw [h (fun x => fine c r (F x)), expect_div, mul_expect, ←expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [mul_div_assoc]
  exact fine_pay hc hr (hh x) _ _

end
end Linnik2.Briar

end

/- BriarFee -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

theorem joint {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h₁ : (𝔼 x, F x^2) ≤ s^2)
    (h₂ : (𝔼 x, max 0 (G x-H x)^2) ≤ t^2) :
    (𝔼 x, max 0 (G x-H x)*|F x|) ≤ t*s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (expect_mul_sq_le_sq_mul_sq univ (fun x => max 0 (G x-H x)) (fun x => |F x|)).trans ?_
  simp only [sq_abs]
  exact mul_le_mul h₂ h₁ (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem Density.fee (h : Density loc G) (hc : 0 < c) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (h₁ : (𝔼 x, F x^2) ≤ s^2) (h₂ : (𝔼 x, max 0 (G x-m)^2) ≤ t^2) :
    (𝔼 b, pool loc F c r b) ≤ m*s^2/c + 2*r*(t*s) := by
  refine (h.mean (F := F) hc hr (H := fun _ => m) (fun _ => hm)).trans ?_
  rw [← mul_expect]
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hm) hc.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact joint (G := G) (H := fun _ => m) hs ht h₁ h₂

lemma tail (hF : ∀ x, F x ≤ m)
    (h : (𝔼 x, (G x-F x)^2) ≤ t^2) : (𝔼 x, max 0 (G x-m)^2) ≤ t^2 := by
  refine le_trans (expect_le_expect fun x _ => ?_) h
  rw [←sq_abs (G x-F x)]
  exact pow_le_pow_left₀ (le_max_left ..)
    (max_le (abs_nonneg _) ((sub_le_sub_left (hF x) _).trans (le_abs_self _))) _

end
end Linnik2.Briar

end

/- BriarUnit -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

lemma units (F : ZMod Q → ℝ) :
    (𝔼 b : (ZMod Q)ˣ, F b.val) = 𝔼 x, baseWeight Q x * F x := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ZMod.card_units_eq_totient,ZMod.card]
  have eq : (∑ x : ZMod Q, baseWeight Q x * F x) =
      (Q:ℝ)/Q.totient * ∑ b : (ZMod Q)ˣ, F b.val := by
    rw [mul_sum]
    let j := fun b : (ZMod Q)ˣ => b.val
    rw [← sum_subset (subset_univ (univ.image j)) (fun x _ hx => by
      have hn : ¬IsUnit x := fun h => hx (mem_image.mpr ⟨h.unit,mem_univ _,rfl⟩)
      simp [baseWeight,hn])]
    rw [sum_image (show Set.InjOn j (↑(univ : Finset (ZMod Q)ˣ)) from
      fun _ _ _ _ h => Units.ext h)]
    exact sum_congr rfl fun b _ => by simp [j,baseWeight,b.isUnit]
  rw [eq]
  have ht : (Q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  field_simp

theorem initial :
    Density (fun b : (ZMod Q)ˣ => fun _ : Unit => b.val) (baseWeight Q) := by
  intro F
  simp only [expect_const univ_nonempty]
  exact units F

end
end Linnik2.Briar

end

/- BriarStep -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

variable {J : Type} [Fintype J]

theorem Density.step [AddCommGroup X] (h : Density loc G) (u : J → X) :
    Density (fun b (p : I × J) => loc b p.1 + u p.2)
       (fun x => 𝔼 j, G (x-u j)) := by
  intro F
  simp only [←univ_product_univ,expect_product,expect_mul]
  rw [expect_comm (s:=univ) (t:=univ) (f:=fun (x : X) j => G (x-u j)*F x)]
  simp_rw [show ∀ b, (𝔼 i, 𝔼 j, F (loc b i + u j)) =
    𝔼 j, 𝔼 i, F (loc b i+u j) from fun _ => expect_comm _ _ _]
  rw [expect_comm]
  apply expect_congr rfl
  intro j _
  rw [h (fun x => F (x+u j))]
  exact Fintype.expect_equiv (Equiv.addRight (u j)) _ _ fun x => by simp

end
end Linnik2.Briar

end

/- BriarSlide -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable {L : B → I → ZMod Q} {D : ZMod Q → ℝ}
theorem forward (h : Density L D) (n : ℕ) :
    Density (fun b (p : I × Fin n) => L b p.1 + spark p.2) (pullback n D) :=
  h.step spark

theorem reverse (h : Density L D) (n : ℕ) :
    Density (fun b (p : I × Fin n) => L b p.1 - spark p.2) (push n D) := by
  unfold push
  simpa only [sub_eq_add_neg,neg_neg] using
    h.step (fun i : Fin n => -spark (Q:=Q) i)

end
end Linnik2.Briar

end

/- BriarLayer -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ}
def band (Q n₁ n₂ : ℕ) [NeZero Q] (S : Finset ℕ) (x : ZMod Q) :=
  (compose Q S (tone n₁ n₂) x).re

theorem decompose (w : Wide Q n) (ht : T ⊆ Q.divisors) (j k : ℕ) (x : ZMod Q) :
    drift n j k (baseWeight Q) x - band Q j k T x =
      band Q j k (Q.divisors \ T) x := by
  have hm := w.develop Q.divisors (baseWeight Q) (fun x => (complete w.sq x).symm) j k x
  rw [band,band,crop_sub ht,←hm,Complex.sub_re,Complex.ofReal_re]

omit [NeZero n] in
theorem energy (h : Squarefree Q) (ht : T ⊆ Q.divisors) (d e : ℕ) :
    (𝔼 x : ZMod Q, (band Q d e T x)^2) ≤ ∑ q ∈ T, tailMoment q (d+e) := by
  have hm := exact_energy h ht (tone d e)
  simp only [tone_energy] at hm
  rw [←hm]
  apply expect_le_expect
  intro i _
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _)))

end
end Linnik2.Briar

end

/- BriarTrade -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {L : B → I → ZMod Q}

theorem transport (w : Wide Q n)
    (h : Density L (drift n j k (baseWeight Q)))
    (hc : 0 < c) (hr : 0 ≤ r) (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : S ⊆ Q.divisors) (hT : T ⊆ Q.divisors)
    (hf : (∑ q ∈ S, tailMoment q (d+e)) ≤ s^2)
    (hg : (∑ q ∈ Q.divisors \ T, tailMoment q (j+k)) ≤ t^2)
    (ha : ∀ x, band Q j k T x ≤ m) :
    ∃ z : B → ℝ, (∀ b, 0 ≤ z b) ∧ (𝔼 b, z b) ≤ m*s^2/c + 2*r*(t*s) ∧
      ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
        2 * |𝔼 i, v i * band Q d e S (L b i)| ≤ c*(𝔼 i, v i^2)+z b := by
  refine ⟨pool L (band Q d e S) c r, pool_nonneg hc hr, ?_, fun b v hv => row hc b v hv⟩
  apply h.fee hc hr hs ht hm ((energy w.sq hS d e).trans hf)
  apply tail ha
  simp only [decompose w hT]
  exact (energy w.sq sdiff_subset j k).trans hg

end
end Linnik2.Briar

end

/- BriarMoment -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

open GBLin.AliasPack

lemma discount (q : ℕ) : tailLambda q ≤ 1 := by
  rw [tailLambda]
  split_ifs with h
  · exact le_rfl
  have hl : (150000:ℝ) < tailOrder q := by exact_mod_cast not_le.mp h
  have he : (150000/(tailOrder q:ℝ))^(1/4:ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one (by linarith : (0:ℝ)<tailOrder q)).mpr hl.le)
      (by norm_num)
  linarith

lemma convex_power (a x : ℝ) : 2*a*(x^(2*2)) ≤ x^(2*3) + a^2 * x^(2*1) := by
  linear_combination sq_nonneg (x*(x^2-a))

lemma convex (a : ℝ) (q : ℕ) : 2*a * tailMoment q 2 ≤ tailMoment q 3 + a^2 * tailMoment q 1 := by
  simp only [tailMoment,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [prim,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => convex_power a _

lemma bill (q : ℕ) :
    0.00035 * tailMoment q 1 + 0.235 * tailMoment q 2 + 4.5 * tailMoment q 3 ≤
       g q / tailLambda q := by
  refine le_trans (le_of_eq ?_) (show g q ≤ g q / tailLambda q from
    le_div_iff₀ (tailLambda_pos q) |>.mpr
      (mul_le_of_le_one_right (g_nonneg q) (discount q)))
  rw [g,tailMoment,tailMoment,tailMoment]
  ring

end
end Linnik2.Briar

end

/- BriarWindow -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

open GBLin.AliasPack

variable {S : Finset ℕ}
theorem charges (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q) :
    (∑ q ∈ S, tailMoment q 2) ≤ 0.00064426 ∧
    (∑ q ∈ S, tailMoment q 3) ≤ 0.0002397 := by
  have h₁ := Avenue.tail h ht
  have h₂ := sum_le_sum (s:=S) fun q _ => convex 0.339 q
  have h₃ := (sum_le_sum (s:=S) fun q _ => bill q).trans (tail_moment S h ht)
  simp only [sum_add_distrib,←mul_sum] at h₂ h₃
  have h₄ := sum_le_sum (s:=S) fun q _ => tailMoment_mono q (show 2 ≤ 3 by decide)
  have h₅ := sum_le_sum (s:=S) fun q _ => tailMoment_mono q (show 1 ≤ 2 by decide)
  constructor
  · linarith only [h₁,h₂,h₃]
  · linarith only [h₃,h₄,h₅]

def limit (d : ℕ) := if d = 1 then (0.043595:ℝ) else if d = 2 then 0.025383 else 0.015483
lemma pos (d : ℕ) : 0 < limit d := by unfold limit; split_ifs <;> norm_num

lemma high (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, 16384 ≤ q)
    (hd : 0 < d) : (∑ q ∈ S, tailMoment q d) ≤ limit d ^ 2 := by
  rcases charges h ht with ⟨hb,hc⟩
  rw [limit]
  split_ifs with h₁ h₂
  · subst d; exact (Avenue.tail h ht).trans (by norm_num)
  · subst d; exact hb.trans (by norm_num)
  · exact (sum_le_sum (fun q _ => tailMoment_mono q (show 3 ≤ d by omega))).trans
      (hc.trans (by norm_num))

end
end Linnik2.Briar

end

/- BriarScreen -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {L : B → I → ZMod Q}

omit [NeZero Q] in
theorem height {D : ZMod Q → ℝ} (hh : ∀ x, D x ≤ m)
    (j k : ℕ) (x : ZMod Q) : drift n j k D x ≤ m := by
  induction j generalizing x with
  | succ j ih =>
    rw [drift_fwd,push]
    exact expect_le univ_nonempty fun i _ => ih _
  | zero =>
    induction k generalizing x with
    | zero => exact hh x
    | succ k ih =>
      rw [drift_rev,pullback]
      exact expect_le univ_nonempty fun i _ => ih _

theorem small_wheel (w : Wide Q n) {p : ℕ} [NeZero p] (hp : p ∣ Q)
    (j k : ℕ) (x : ZMod Q) : band Q j k p.divisors x ≤ (p:ℝ)/p.totient := by
  let D := fun x : ZMod Q => baseWeight p (ZMod.castHom hp (ZMod p) x)
  have hd : ∀ x, (D x:ℂ) = compose Q p.divisors (tone 0 0) x :=
    fun x => (crop_base hp (w.sq.squarefree_of_dvd hp) x).symm
  rw [band,←w.develop _ D hd,Complex.ofReal_re]
  apply height
  intro t
  unfold D baseWeight
  split_ifs
  · exact le_refl _
  · positivity

end
end Linnik2.Briar

end

/- BriarFinal -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {L : B → I → ZMod Q}

theorem far (w : Wide Q n)
    (h : Density L (drift n j k (baseWeight Q)))
    (hc : 0 < c) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hd : 0 < d+e) (hj : 0 < j+k)
    (hS : S ⊆ Q.divisors) (hT : T ⊆ Q.divisors)
    (hf : ∀ q ∈ S, 16384 ≤ q)
    (hg : ∀ q ∈ Q.divisors \ T, 16384 ≤ q)
    (ha : ∀ x, band Q j k T x ≤ m) :
    ∃ z : B → ℝ, (∀ b, 0 ≤ z b) ∧
      (𝔼 b, z b) ≤ m*limit (d+e)^2/c + 2*r*(limit (j+k)*limit (d+e)) ∧
      ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
        2 * |𝔼 i, v i * band Q d e S (L b i)| ≤ c*(𝔼 i, v i^2)+z b :=
  transport w h hc hr hm (pos _).le (pos _).le hS hT
    (high (w.prime_to_two hS) hf hd) (high (w.prime_to_two sdiff_subset) hg hj) ha

theorem dual_error (hd : 1 ≤ d) (hj : 1 ≤ j) (he : d+j = 4) :
    limit d * limit j ≤ 0.000675 := by
  have hd' : d ≤ 3 := by omega
  have hj' : j ≤ 3 := by omega
  interval_cases d <;> interval_cases j <;> norm_num [limit] at *

end
end Linnik2.Briar

end

/- BriarSoft -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def pick (c r x : ℝ) := min (|x|/c) r
def spill (c r x : ℝ) := 2*pick c r x*|x| - c*pick c r x^2
lemma pick_lo (hc : 0 < c) (hr : 0 ≤ r) (x : ℝ) : 0 ≤ pick c r x :=
  le_min (div_nonneg (abs_nonneg _) hc.le) hr
lemma pick_hi (c r x : ℝ) : pick c r x ≤ r := min_le_right ..
lemma spill_apply (hc : 0 < c) (hu : |u| ≤ r) (v : ℝ) :
    2 * |u*v| ≤ c*u^2 + spill c r v := by
  rw [abs_mul,spill,pick]
  rcases le_total (|v|/c) r with h|h
  · rw [min_eq_left h]
    rw [←sq_abs u]
    field_simp
    linear_combination sq_nonneg (c*|u|-|v|)
  · rw [min_eq_right h,←sq_abs u]
    have he := (le_div_iff₀ hc).mp h
    linear_combination (2) * mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu) +
      c * sq_nonneg (r-|u|)

lemma spill_nonneg (hc : 0 < c) (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ spill c r x := by
  simpa using spill_apply hc (show |(0:ℝ)| ≤ r by simpa using hr) x

end
end Linnik2.Briar

end

/- BriarSquare -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

theorem quadratic (hc : 0 < c) (hm : 0 < m) (v y a : ℝ) :
    y*(2*a*|v| - c*a^2) ≤ m*(v^2/c) + c*a^2*(y*(y-m)/m) := by
  rw [←sq_abs v]
  field_simp
  linear_combination sq_nonneg (m*|v|-c*a*y)

theorem growth (hs : 0 < s) (ht : 0 < t) (hv : v ≤ s) (hy : 0 ≤ u) :
    u*(u-(s+t))/(s+t) ≤ (s+t)/(4*s*t)*(u-v)^2 := by
  have ha : 0 < s+t := by positivity
  rcases le_total u (s+t) with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr h)) ha.le).trans (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ u-s by linarith) (sub_le_sub_left hv u) 2)
    (show 0 ≤ (s+t)/(4*s*t) by positivity))
  field_simp
  linear_combination sq_nonneg ((s-t)*u-(s+t)*s)

theorem spill_bound (hc : 0 < c) (hr : 0 ≤ r)
    (hs : 0 < s) (ht : 0 < t) (hv : v ≤ s) (hy : 0 ≤ u) (x : ℝ) :
    u*spill c r x ≤ (s+t)*(x^2/c)+c*r^2*((s+t)/(4*s*t)*(u-v)^2) := by
  refine (quadratic hc (add_pos hs ht) x u (pick c r x)).trans
    (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (growth hs ht hv hy) (by positivity :
    0 ≤ c*pick c r x^2)).trans ?_
  gcongr
  · exact pick_lo hc hr _
  · exact pick_hi ..

end
end Linnik2.Briar

end

/- BriarOutput -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

lemma Density.nn (h : Density loc G) (x : X) : 0 ≤ G x := by
  let T := fun y : X => if x = y then (1:ℝ) else 0
  have hb : 0 ≤ 𝔼 b, 𝔼 i, T (loc b i) :=
    expect_nonneg fun b _ => expect_nonneg fun i _ => by unfold T; split <;> norm_num
  rw [h,Fintype.expect_eq_sum_div_card] at hb
  have : Nonempty X := ⟨x⟩
  simpa [T] using (le_div_iff₀ (show (0:ℝ) < Fintype.card X by positivity)).mp hb

def debit (loc : B → I → X) (F : X → ℝ) (c r : ℝ) (b : B) :=
  𝔼 i, spill c r (F (loc b i))

omit [Fintype B] [Fintype X] in
lemma debit_nonneg (hc : 0 < c) (hr : 0 ≤ r) (b : B) :
    0 ≤ debit loc F c r b := expect_nonneg fun _ _ => spill_nonneg hc hr _

omit [Fintype B] [Fintype X] in
theorem soft_row (hc : 0 < c) (b : B) (v : I → ℝ) (hv : ∀ i, |v i| ≤ r) :
    2 * |𝔼 i, v i * F (loc b i)| ≤ c*(𝔼 i, (v i)^2) + debit loc F c r b := by
  refine (mul_le_mul_of_nonneg_left (abs_expect_le _ _) (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  rw [debit,mul_expect,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ => spill_apply hc (hv i) _

end
end Linnik2.Briar

end

/- BriarTender -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

theorem Density.soft (h : Density loc G) (hc : 0 < c) (hr : 0 ≤ r)
    (hm : 0 < m) (hw : 0 < w) (hh : ∀ x, H x ≤ m)
    (ha : (𝔼 x, F x^2) ≤ s) (hb : (𝔼 x, (G x-H x)^2) ≤ t) :
    (𝔼 b, debit loc F c r b) ≤
      (m+w)*(s/c) + c*r^2*((m+w)/(4*m*w)*t) := by
  unfold debit
  rw [h (fun x => spill c r (F x))]
  refine le_trans (expect_le_expect (fun x _ => spill_bound hc hr hm hw (hh x) (h.nn x) (F x))) ?_
  simp only [expect_add_distrib,←mul_expect,←expect_div]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hc.le) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))

theorem Density.adaptive (h : Density loc G) (hc : 0 < c) (hr : 0 < r)
    (hm : 0 < m) (hs : 0 < s) (ht : 0 < t) (hh : ∀ x, H x ≤ m)
    (ha : (𝔼 x, F x^2) ≤ s^2) (hb : (𝔼 x, (G x-H x)^2) ≤ t^2) :
    (𝔼 b, debit loc F c r b) ≤
      m*s^2/c + r*s*t + c*r^2*t^2/(4*m) := by
  refine (h.soft hc hr.le hm (show 0 < c*r*t/(2*s) by positivity) hh ha hb).trans_eq ?_
  field_simp
  ring

end
end Linnik2.Briar

end

/- BriarTint -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

variable [AddCommGroup X]
def tint (a : X) (F : X → ℝ) (x : X) := F x + F (x+a) - F (x-a)
def blend (a : X) (F : X → ℝ) (x : X) := (F x + F (x+a) + F (x-a))/3

omit [Fintype X] in
lemma tint_sub (a : X) (F G : X → ℝ) (x : X) :
    tint a F x - tint a G x = tint a (F-G) x := by
  simp only [tint,Pi.sub_apply]
  ring

lemma triangle (a b c : ℝ) :
    (a+b-c)^2 + (b+c-a)^2 + (c+a-b)^2 + 9*((a+b+c)/3)^2 = 4*(a^2+b^2+c^2) := by
  ring

lemma triple (a : X) (F : X → ℝ) :
    (𝔼 x, (F x^2 + F (x+a)^2 + F (x-a)^2)) = 3*(𝔼 x, F x^2) := by
  have he : ∀ z : X, (𝔼 x, F (x+z)^2) = 𝔼 x, F x^2 :=
    fun z => Fintype.expect_equiv (Equiv.addRight z) _ _ fun _ => rfl
  rw [expect_add_distrib,expect_add_distrib]
  simp_rw [sub_eq_add_neg,he]
  ring

theorem split (a : X) (ha : a+a+a=0) (F : X → ℝ) :
    (𝔼 x, (tint a F x)^2) + 3*(𝔼 x, (blend a F x)^2) = 4*(𝔼 x, F x^2) := by
  have h (x : X) : (tint a F x)^2 + (tint a F (x+a))^2 + (tint a F (x-a))^2 +
      9*(blend a F x)^2 = 4*(F x^2+F (x+a)^2+F (x-a)^2) := by
    have h₁ : x+a+a = x-a := eq_sub_iff_add_eq.mpr (by rw [add_assoc x a a,add_assoc,ha,add_zero])
    have h₂ : x-a-a = x+a := sub_eq_iff_eq_add.mpr h₁.symm
    simp only [tint,blend,h₁,h₂,add_sub_cancel_right,sub_add_cancel]
    exact triangle ..
  have e := expect_congr (rfl : (univ : Finset X) = univ) fun x _ => h x
  rw [expect_add_distrib,←mul_expect,←mul_expect,triple,triple] at e
  linarith only [e]

end
end Linnik2.Briar

end

/- BriarTintMass -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {a : ZMod Q}

omit [NeZero Q] [NeZero n] in
lemma tint_push (a : ZMod Q) (D : ZMod Q → ℝ) :
    tint a (push n D) = push n (tint a D) := by
  funext x
  simp only [tint,push,expect_add_distrib,expect_sub_distrib,add_right_comm x a,
    sub_add_eq_add_sub]

omit [NeZero Q] [NeZero n] in
lemma tint_pull (a : ZMod Q) (D : ZMod Q → ℝ) :
    tint a (pullback n D) = pullback n (tint a D) := by
  funext x
  simp only [tint,pullback,expect_add_distrib,expect_sub_distrib,
    sub_add_eq_add_sub,sub_right_comm x a]

omit [NeZero Q] [NeZero n] in
lemma tint_drift (a : ZMod Q) (D : ZMod Q → ℝ) (j k : ℕ) :
    tint a (drift n j k D) = drift n j k (tint a D) := by
  induction j with
  | succ j ih => rw [drift_fwd,drift_fwd,tint_push,ih]
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih => rw [drift_rev,drift_rev,tint_pull,ih]

omit [NeZero n] in
lemma tint_energy (hh : Squarefree Q) (ha : a+a+a = 0)
    (ht : T ⊆ Q.divisors) (j k : ℕ) :
    (𝔼 x, tint a (band Q j k T) x ^ 2) ≤ 4*∑ q ∈ T, tailMoment q (j+k) := by
  have hp : 0 ≤ 𝔼 x, blend a (band Q j k T) x ^ 2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  linarith only [split a ha (band Q j k T),hp,energy hh ht j k]

end
end Linnik2.Briar

end

/- BriarPhase -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

lemma joined (h : Nat.Coprime 3 Q) (z : ZMod 3) (x : ZMod Q) :
    baseWeight (3*Q) (glue h z x) = baseWeight 3 z * baseWeight Q x := by
  have he : IsUnit (glue h z x) ↔ IsUnit z ∧ IsUnit x := by
    rw [glue, isUnit_map_iff,Prod.isUnit_iff]
  simp only [baseWeight,he,Nat.totient_mul h,Nat.cast_mul]
  split_ifs <;> simp only [mul_zero,zero_mul,div_mul_div_comm] <;> tauto

lemma small_scale (a : ZMod 3) (ha : a ≠ 0) (x : ZMod 3) :
    baseWeight 3 x + baseWeight 3 (x+a) - baseWeight 3 (x-a) =
    if x=a then 3 else 0 := by
  have he : (if x=0 then 0 else 1:ℕ) + (if x+a=0 then 0 else 1:ℕ) =
      (if x-a=0 then 0 else 1:ℕ) + (if x=a then 2 else 0:ℕ) := by decide +revert
  simp only [baseWeight,isUnit_iff_ne_zero,show Nat.totient 3 = 2 by decide]
  split_ifs at he ⊢ <;> norm_num at * <;> tauto

omit [NeZero Q] in
theorem third (h : Nat.Coprime 3 Q) (a : ZMod 3) :
    cut h a + cut h a + cut h a = 0 := by
  rw [cut,←glue_shift,←glue_shift]
  have hh : a+a+a = 0 := by fin_cases a <;> decide
  rw [hh,zero_add,zero_add]
  exact map_zero (ZMod.chineseRemainder h).symm

end
end Linnik2.Briar

end

/- BriarSides -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

theorem isolate (h : Nat.Coprime 3 Q) (a : ZMod 3) (ha : a ≠ 0) (x : ZMod 3) (y : ZMod Q) :
    tint (cut h a) (baseWeight (3*Q)) (glue h x y) =
      if x=a then 3 * baseWeight Q y else 0 := by
  have hp : glue h x y + cut h a = glue h (x+a) y := by
    rw [cut,←glue_shift,add_zero]
  have hm : glue h x y - cut h a = glue h (x-a) y := by
    apply sub_eq_iff_eq_add.mpr
    rw [cut,←glue_shift,add_zero,sub_add_cancel]
  rw [tint,hp,hm,joined,joined,joined,←add_mul,←sub_mul,small_scale a ha]
  split_ifs <;> simp

lemma glue_exp (h : Nat.Coprime 3 Q) (F : ZMod (3*Q) → ℝ) :
    (𝔼 x, F x) = 𝔼 z, 𝔼 y, F (glue h z y) := by
  rw [←expect_product' _ _ (fun z y => F (glue h z y)),univ_product_univ]
  exact (Fintype.expect_equiv (ZMod.chineseRemainder h).symm.toEquiv _ _ (fun _ => rfl)).symm

end
end Linnik2.Briar

end

/- BriarStart -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

theorem start (h : Nat.Coprime 3 Q) (a : ZMod 3) (ha : a ≠ 0) :
    Density (fun b : (ZMod Q)ˣ => fun _ : Unit => glue h a b.val)
      (tint (cut h a) (baseWeight (3*Q))) := by
  intro F
  rw [glue_exp h]
  simp only [expect_const univ_nonempty,isolate h a ha,ite_mul,zero_mul]
  rw [units (fun y => F (glue h a y)),expect_comm]
  apply expect_congr rfl
  intro y _
  conv_rhs => rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [sum_ite_eq',mem_univ,ite_true,Nat.cast_ofNat]
  ring

def atOne (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) := glue h 1 b.val
def shift (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (i : Fin n) :=
  atOne h b + spark i
theorem one (n : ℕ) (h : Nat.Coprime 3 Q) :
    Density (shift n h) (pullback n (tint (cut h 1) (baseWeight (3*Q)))) := by
  intro F
  have hh := forward (start h 1 one_ne_zero) n F
  simpa only [←univ_product_univ,expect_product,expect_const univ_nonempty,atOne,shift]
    using hh

end
end Linnik2.Briar

end

/- BriarLocal -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {L : B → I → ZMod Q} {a : ZMod Q}

lemma omitted (w : Wide Q n) (ha : a+a+a = 0) (hT : T ⊆ Q.divisors)
    (j k : ℕ) :
    (𝔼 x, (drift n j k (tint a (baseWeight Q)) x-tint a (band Q j k T) x)^2)
      ≤ 4*∑ q ∈ Q.divisors \ T, tailMoment q (j+k) := by
  have he : drift n j k (baseWeight Q) - band Q j k T = band Q j k (Q.divisors \ T) :=
    funext (decompose w hT j k)
  simp only [←tint_drift,tint_sub,he]
  exact tint_energy w.sq ha sdiff_subset j k

theorem signed (w : Wide Q n) (ha : a+a+a = 0)
    (h : Density L (drift n j k (tint a (baseWeight Q))))
    (hc : 0 < c) (hr : 0 < r) (hm : 0 < m) (hs : 0 < s) (ht : 0 < t)
    (hS : S ⊆ Q.divisors) (hT : T ⊆ Q.divisors)
    (hf : (∑ q ∈ S, tailMoment q (d+e)) ≤ s^2)
    (hg : (∑ q ∈ Q.divisors \ T, tailMoment q (j+k)) ≤ t^2)
    (h₀ : ∀ x, tint a (band Q j k T) x ≤ m) :
    ∃ z : B → ℝ, (∀ b, 0 ≤ z b) ∧
      (𝔼 b, z b) ≤ m*(2*s)^2/c + r*(2*s)*(2*t) + c*r^2*(2*t)^2/(4*m) ∧
      ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
        2 * |𝔼 i, v i * tint (-a) (band Q d e S) (L b i)| ≤ c*(𝔼 i, v i^2)+z b := by
  have hn : -a + -a + -a = 0 := by rw [←neg_add,←neg_add,ha,neg_zero]
  refine ⟨debit L (tint (-a) (band Q d e S)) c r,
    debit_nonneg hc hr.le,?_,fun b v hv => soft_row hc b v hv⟩
  apply h.adaptive hc hr hm (by positivity) (by positivity) h₀
  · linarith only [tint_energy w.sq hn hS d e,hf]
  · linarith only [omitted w ha hT j k,hg]

end
end Linnik2.Briar

end

/- BriarColor -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable {a : ZMod 3}

omit [NeZero Q] in
lemma minus (h : Nat.Coprime 3 Q) (a : ZMod 3) : cut h (-a) = -cut h a := by
  rw [eq_neg_iff_add_eq_zero,cut,cut,←glue_shift,neg_add_cancel,zero_add]
  exact map_zero (ZMod.chineseRemainder h).symm

omit [NeZero Q] in
lemma locate (h : Nat.Coprime 3 Q) (b : ZMod 3) (x : ZMod Q)
    (i : Fin n) : glue h b x + spark i = glue h (b + spark i) (x + spark i) := by
  rw [glue_shift]
  have he := glue_cast h (2^(i.val+1))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at he
  exact congrArg (glue h b x + ·) he.symm

theorem opposite (h : Nat.Coprime 3 Q) (b : ZMod 3) (y : ZMod Q) :
    tint (-cut h 1) (baseWeight (3*Q)) (glue h (1+b) y) =
      if b=1 then 3 * baseWeight Q y else 0 := by
  have hh : 1+b = -1 ↔ b=1 := by decide +revert
  rw [←minus,isolate h _ (by decide)]
  simp [hh]

theorem alternate (h : Nat.Coprime 3 Q) (x : ZMod Q) (z : ZMod 3)
    (i j k l : Fin n) :
    tint (-cut h 1) (baseWeight (3*Q))
      (glue h (1+z) x + spark i + spark j - spark k - spark l) =
      if z+spark i+spark j-spark k-spark l=1 then
        3 * baseWeight Q (x+spark i+spark j-spark k-spark l) else 0 := by
  have back (t : ZMod 3) (w : ZMod Q) (i : Fin n) :
      glue h t w - spark i = glue h (t - spark i) (w - spark i) := by
    rw [sub_eq_iff_eq_add,locate,sub_add_cancel,sub_add_cancel]
  rw [locate,locate,back,back,add_assoc (1:ZMod 3),add_assoc (1:ZMod 3), add_sub_assoc (1:ZMod 3),add_sub_assoc (1:ZMod 3),opposite]

end
end Linnik2.Briar

end

/- BriarCharge -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S T : Finset ℕ} {L : B → I → ZMod Q} {a : ZMod Q}

def cost (c m r s t : ℝ) := m*(2*s)^2/c + r*(2*s)*(2*t) + c*r^2*(2*t)^2/(4*m)

def output (a : ZMod Q) (n d e : ℕ) : ZMod Q → ℝ :=
  drift n d e (tint (-a) (baseWeight Q))

theorem remove (w : Wide Q n) (hS : S ⊆ Q.divisors) (x : ZMod Q) :
    output a n d e x - tint (-a) (band Q d e S) x =
      tint (-a) (band Q d e (Q.divisors \ S)) x := by
  have he : drift n d e (baseWeight Q) - band Q d e S = band Q d e (Q.divisors \ S) :=
    funext (decompose w hS d e)
  rw [output,←tint_drift,tint_sub,he]

theorem uniform (w : Wide Q n) (ha : a+a+a=0)
    (h : Density L (drift n j k (tint a (baseWeight Q))))
    (hc : 0 < c) (hr : 0 < r) (hm : 0 < m)
    (hd : 0 < d+e) (hj : 0 < j+k)
    (hS : S ⊆ Q.divisors) (hT : T ⊆ Q.divisors)
    (hf : ∀ q ∈ Q.divisors \ S, 16384 ≤ q)
    (hg : ∀ q ∈ Q.divisors \ T, 16384 ≤ q)
    (h₀ : ∀ x, tint a (band Q j k T) x ≤ m) :
    ∃ z : B → ℝ, (∀ b, 0 ≤ z b) ∧
      (𝔼 b, z b) ≤ cost c m r (limit (d+e)) (limit (j+k)) ∧
      ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
        2 * |𝔼 i, v i * (output a n d e (L b i) - tint (-a) (band Q d e S) (L b i))| ≤
          c*(𝔼 i, v i^2)+z b := by
  simp only [remove w hS]
  exact signed w ha h hc hr hm (pos _) (pos _) sdiff_subset hT
    (high (w.prime_to_two sdiff_subset) hf hd)
    (high (w.prime_to_two sdiff_subset) hg hj) h₀

end
end Linnik2.Briar

end

/- BriarPrimes -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def small (p : ℕ) : Bool :=
  (2 < p) && (p.gcd (Nat.factorial (min 127 (p-1))) == 1)

def keep (p : ℕ) : ℕ := if small p then p else 1
def less (p : ℕ) : ℕ := if small p then p-1 else 1

theorem digits : 100 * scan keep ≤ 865 * scan less := by decide +kernel

lemma mulAll_eq (f : ℕ → ℕ) (n : ℕ) :
    mulAll f n = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp [mulAll]
  | succ n ih => rw [prod_range_succ,mulAll,ih]

theorem scan_eq (f : ℕ → ℕ) : scan f = ∏ i ∈ range 16384, f i := by
  have h (n : ℕ) :
      mulAll (fun i => mulAll (fun j => f (128*i+j)) 128) n = ∏ i ∈ range (128*n), f i := by
    induction n with
    | zero => simp [mulAll]
    | succ n ih => rw [mulAll,ih,Nat.mul_succ,prod_range_add,mulAll_eq]
  exact h 128

end
end Linnik2.Briar

end

/- BriarRatio -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def factor (p : ℕ) := (keep p:ℝ)/less p
lemma admissible {p : ℕ} (hp : p.Prime) (hh : 2 < p) : small p = true := by
  have hc := hp.coprime_factorial_of_lt (show min 127 (p-1) < p from by omega)
  simp [small,hh,hc.gcd_eq_one]

lemma less_pos (p : ℕ) : 0 < less p := by
  rw [less]
  split_ifs with h
  · have hh : 2 < p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    omega
  · exact Nat.one_pos

lemma factor_ge (p : ℕ) : 1 ≤ factor p := by
  rw [factor,one_le_div (Nat.cast_pos.mpr (less_pos p))]
  apply Nat.cast_le.mpr
  unfold less keep
  split_ifs <;> omega

lemma prod_bound (S : Finset ℕ)
    (hh : 100 * (∏ p ∈ S, keep p) ≤ 865 * (∏ p ∈ S, less p)) :
    (∏ p ∈ S, factor p) ≤ 8.65 := by
  have h : (100:ℝ) * (∏ p ∈ S, (keep p:ℝ)) ≤ 865 * (∏ p ∈ S, (less p:ℝ)) := by exact_mod_cast hh
  have hl : (0:ℝ) < (∏ p ∈ S, (less p:ℝ)) :=
    prod_pos (s := S) (f := fun p => (less p:ℝ)) fun p _ => Nat.cast_pos.mpr (less_pos p)
  unfold factor
  rw [prod_div_distrib]
  exact (div_le_iff₀ hl).mpr (by linarith only [h])

lemma bound : (∏ p ∈ range 16384, factor p) ≤ 8.65 := by
  apply prod_bound
  rw [←scan_eq,←scan_eq]
  exact digits

end
end Linnik2.Briar

end

/- BriarEuler -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

variable {p Q : ℕ}

lemma factor_inv (hp : p.Prime) (ho : Odd p) : factor p * (1-(p:ℝ)⁻¹) = 1 := by
  have ht : 2 < p := by
    obtain ⟨i,h⟩ := ho
    have := hp.two_le
    omega
  simp only [factor,keep,less,admissible hp ht,ite_true,Nat.cast_sub (show 1 ≤ p by omega),
    Nat.cast_one]
  have h : (2:ℝ) < p := by exact_mod_cast ht
  have h' : 0 < (p:ℝ) - 1 := by linarith only [h]
  field_simp

lemma euler (ho : Odd Q) : (∏ p ∈ Q.primeFactors, factor p) * (Q.totient:ℝ) = Q := by
  have ht := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors Q)
  push_cast at ht
  rw [ht,mul_left_comm,←prod_mul_distrib]
  refine (congrArg ((Q:ℝ) * ·) (prod_eq_one ?_)).trans (mul_one _)
  intro p hp
  exact factor_inv (Nat.prime_of_mem_primeFactors hp)
    (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp))

lemma ratio (ho : Odd Q) (hf : Q ∣ Nat.factorial 16383) :
    (Q:ℝ) / Q.totient ≤ 8.65 := by
  have hsub : Q.primeFactors ⊆ range 16384 := fun p hp => by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp
      ((Nat.dvd_of_mem_primeFactors hp).trans hf))
  have h := prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ => zero_le_one.trans
    (factor_ge p)) (fun p _ _ => factor_ge p)
  have hp : 0 < (Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (by obtain ⟨i,hi⟩ := ho; omega))
  exact (div_le_iff₀ hp).mpr ((euler ho).symm.le.trans
    (mul_le_mul_of_nonneg_right (h.trans bound) hp.le))

end
end Linnik2.Briar

end

/- BriarCoin -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

def coin (F : ZMod 3 → ℝ) (x : ZMod 3) := (F (x+1)+F (x-1))/2

lemma turns (F : ZMod 3 → ℝ) (m : ℕ) :
    (∑ i ∈ range (2*m), F (2^(i+1))) = m*(F 1+F (-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (2:ZMod 3)^(2*m)=1 := by rw [pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,pow_succ,he,one_mul,pow_succ,
      pow_succ,he,one_mul,show (2:ZMod 3)*2=1 by decide,show (2:ZMod 3) = -1 by decide]
    push_cast
    ring

variable [NeZero n]

lemma fair (hn : Even n) (F : ZMod 3 → ℝ) :
    (𝔼 i : Fin n, F (spark i)) = (F 1+F (-1))/2 := by
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp hn
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  have hm : (m:ℝ) ≠ 0 := by
    have h : 2*m ≠ 0 := NeZero.ne _
    exact_mod_cast (right_ne_zero_of_mul h)
  unfold spark
  rw [Fin.sum_univ_eq_sum_range (fun i => F (2^(i+1))), turns]
  push_cast
  field_simp

lemma plus_coin (hn : Even n) (F : ZMod 3 → ℝ) (x : ZMod 3) :
    (𝔼 i : Fin n, F (x+spark i)) = coin F x := by
  simpa only [coin,sub_eq_add_neg] using fair hn (fun y => F (x+y))

lemma minus_coin (hn : Even n) (F : ZMod 3 → ℝ) (x : ZMod 3) :
    (𝔼 i : Fin n, F (x-spark i)) = coin F x := by
  rw [fair hn (fun y => F (x-y)),sub_neg_eq_add,add_comm (F _),coin]

end
end Linnik2.Briar

end

/- BriarSteps -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {D : ZMod (3*Q) → ℝ} {f : ZMod 3 → ℝ}

omit [NeZero Q] in
lemma steps (hn : Even n) (h : Nat.Coprime 3 Q)
    (hD : ∀ x y, D (glue h x y) ≤ f x) (j k : ℕ) (x : ZMod 3) (y : ZMod Q) :
    drift n j k D (glue h x y) ≤ (coin^[j+k] f) x := by
  induction j generalizing x y with
  | succ j ih =>
    rw [drift_fwd,push,Nat.succ_add,Function.iterate_succ_apply',←plus_coin hn]
    apply expect_le_expect
    intro i _
    rw [locate]
    exact ih _ _
  | zero =>
    rw [Nat.zero_add]
    induction k generalizing x y with
    | zero => exact hD x y
    | succ k ih =>
      rw [drift_rev,pullback,Function.iterate_succ_apply',←minus_coin hn]
      apply expect_le_expect
      intro i _
      rw [show glue h x y - spark i = glue h (x-spark i) (y-spark i) by
        rw [sub_eq_iff_eq_add,locate,sub_add_cancel,sub_add_cancel] ]
      exact ih _ _

def seed (x : ZMod 3) : ℝ := if x=1 then 17.3 else 0

lemma seed_first (x : ZMod 3) : coin seed x = (if x=1 then 0 else 8.65) := by
  have h : x+1 ≠ 1 ∨ x-1 ≠ 1 := by decide +revert
  have h' : x = 1 ↔ (x+1 ≠ 1 ∧ x-1 ≠ 1) := by decide +revert
  unfold coin seed
  split_ifs <;> norm_num <;> tauto

lemma seed_next (x : ZMod 3) : coin (coin seed) x = (if x=1 then 8.65 else 4.325) := by
  have h : x+1 ≠ 1 ∨ x-1 ≠ 1 := by decide +revert
  have h' : x = 1 ↔ (x+1 ≠ 1 ∧ x-1 ≠ 1) := by decide +revert
  rw [coin,seed_first,seed_first]
  split_ifs <;> norm_num <;> tauto

end
end Linnik2.Briar

end

/- BriarBank -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

def bank (j : ℕ) : ℝ := if 3 ≤ j then 6.4875 else 8.65

lemma bank_pos (j : ℕ) : 0 < bank j := by unfold bank; split_ifs <;> norm_num

lemma seed_all (j : ℕ) (hj : 0 < j) (x : ZMod 3) : (coin^[j] seed) x ≤ bank j := by
  have h₃ (j : ℕ) (hl : 3 ≤ j) (z : ZMod 3) : (coin^[j] seed) z ≤ 6.4875 := by
    induction j,hl using Nat.le_induction generalizing z with
    | base =>
      have h : z+1 ≠ 1 ∨ z-1 ≠ 1 := by decide +revert
      change coin (coin (coin seed)) z ≤ _
      rw [coin,seed_next,seed_next]
      split_ifs <;> norm_num; tauto
    | succ j _ ih =>
      rw [Function.iterate_succ_apply',coin]
      linarith only [ih (z+1),ih (z-1)]
  rw [bank]
  split_ifs with h
  · exact h₃ j h x
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · change coin seed x ≤ _
    rw [seed_first]
    split_ifs <;> norm_num
  · change coin (coin seed) x ≤ _
    rw [seed_next]
    split_ifs <;> norm_num

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
lemma glue_reduce (h : Nat.Coprime 3 Q) (hp : p ∣ Q)
    (h' : Nat.Coprime 3 p) (x : ZMod 3) (y : ZMod Q) :
    ZMod.castHom (Nat.mul_dvd_mul_left 3 hp) (ZMod (3*p)) (glue h x y) =
      glue h' x (ZMod.castHom hp (ZMod p) y) := by
  let m := (glue h x y).val
  have he : glue h m m = glue h x y :=
    (glue_cast h m).trans (ZMod.natCast_zmod_val _)
  have ht : ((m:ZMod 3),(m:ZMod Q)) = (x,y) :=
    (ZMod.chineseRemainder h).symm.injective he
  obtain ⟨hx,hy⟩ := Prod.mk.inj ht
  rw [←hx,←hy,glue_cast,map_natCast,map_natCast,glue_cast]

end
end Linnik2.Briar

end

/- BriarSprout -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable {p : ℕ} [NeZero p]

def screen (hp : p ∣ Q) (x : ZMod (3*Q)) :=
  baseWeight (3*p) (ZMod.castHom (Nat.mul_dvd_mul_left 3 hp) (ZMod (3*p)) x)

lemma sprout (h : Nat.Coprime 3 Q) (hp : p ∣ Q)
    (h₀ : (3:ℝ) * ((p:ℝ) / p.totient) ≤ 17.3)
    (x : ZMod 3) (y : ZMod Q) :
    tint (cut h 1) (screen hp) (glue h x y) ≤ seed x := by
  have h' := h.of_dvd_right hp
  have hh : ZMod.castHom (Nat.mul_dvd_mul_left 3 hp) (ZMod (3*p)) (cut h 1) = cut h' 1 := by
    rw [cut,glue_reduce h hp h',map_zero,cut]
  unfold tint screen seed
  rw [map_add,map_sub,hh,glue_reduce h hp h',←tint,
    isolate h' 1 one_ne_zero]
  split_ifs
  · unfold baseWeight
    split_ifs
    · exact h₀
    · norm_num
  · exact le_rfl

omit [NeZero Q] [NeZero p] in
lemma budget (hp : p ∣ Q) (w : Wide (3*Q) n) (hf : 3*p ∣ Nat.factorial 16383) :
    (3:ℝ) * ((p:ℝ) / p.totient) ≤ 17.3 := by
  have hs := w.sq.squarefree_of_dvd (Nat.mul_dvd_mul_left 3 hp)
  have ht := ratio (Odd.of_dvd_nat w.odd (Nat.mul_dvd_mul_left 3 hp)) hf
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),
    show Nat.totient 3 = 2 by decide, Nat.cast_mul,Nat.cast_mul] at ht
  push_cast at ht
  linarith only [show (3:ℝ) * ((p:ℝ) / p.totient) = 2*((3*p:ℝ)/(2*p.totient)) by ring,ht]

end
end Linnik2.Briar

end

/- BriarCanopy -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable {p : ℕ} [NeZero p] [NeZero n]

theorem canopy (h : Nat.Coprime 3 Q) (hp : p ∣ Q)
    (w : Wide (3*Q) n) (hn : Even n) (hf : 3*p ∣ Nat.factorial 16383)
    (hj : 0 < j+k) (t : ZMod (3*Q)) :
    tint (cut h 1) (band (3*Q) j k (3*p).divisors) t ≤ bank (j+k) := by
  have hd : band (3*Q) j k (3*p).divisors = drift n j k (screen hp) := by
    funext x
    have he : ∀ y, (screen hp y:ℂ) = compose (3*Q) (3*p).divisors (tone 0 0) y :=
      fun y => (crop_base _ (w.sq.squarefree_of_dvd (Nat.mul_dvd_mul_left 3 hp)) y).symm
    rw [band,←w.develop _ _ he,Complex.ofReal_re]
  rw [hd,tint_drift]
  obtain ⟨⟨x,y⟩,rfl⟩ := (ZMod.chineseRemainder h).symm.surjective t
  exact (steps hn h (sprout h hp (budget hp w hf)) j k x y).trans (seed_all _ hj _)

def stalk (Q : ℕ) := Q.gcd (Nat.factorial 16383)

instance stalk_pos (Q : ℕ) : NeZero (stalk Q) :=
  ⟨(Nat.gcd_pos_of_pos_right Q (Nat.factorial_pos _)).ne'⟩

lemma stalk_in (Q : ℕ) : stalk Q ∣ Q := Nat.gcd_dvd_left _ _

omit [NeZero Q] in
lemma stalk_under (h : Nat.Coprime 3 Q) : 3*stalk Q ∣ Nat.factorial 16383 :=
  (h.of_dvd_right (stalk_in Q)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_factorial (by decide) (by decide)) (Nat.gcd_dvd_right _ _)

omit [NeZero Q] in
lemma beyond (q : ℕ) (hq : q ∈ (3*Q).divisors \ (3*stalk Q).divisors) :
    16384 ≤ q := by
  obtain ⟨hf,hg⟩ := mem_sdiff.mp hq
  by_contra! hh
  apply hg
  apply Nat.mem_divisors.mpr
  refine ⟨?_,NeZero.ne _⟩
  rw [stalk,←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_of_mem_divisors hf)
    (dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.pos_of_mem_divisors hf) (by omega)) _)

end
end Linnik2.Briar

end

/- BriarHull -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S : Finset ℕ} {L : B → I → ZMod (3*Q)}

def fare (c r : ℝ) (v u : ℕ) := cost c (bank v) r (limit u) (limit v)

theorem hull (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hn : Even n)
    (hl : Density L (drift n j k (tint (cut h 1) (baseWeight (3*Q)))))
    (hc : 0 < c) (hr : 0 < r) (hd : 0 < d+e) (hj : 0 < j+k)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q) :
    ∃ z : B → ℝ, (∀ b, 0 ≤ z b) ∧
      (𝔼 b, z b) ≤ fare c r (j+k) (d+e) ∧
      ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
        2 * |𝔼 i, v i * (output (cut h 1) n d e (L b i) -
          tint (-cut h 1) (band (3*Q) d e S) (L b i))| ≤ c*(𝔼 i, v i^2)+z b :=
  uniform w (third h 1) hl hc hr (bank_pos _) hd hj hS
    (Nat.divisors_subset_of_dvd (NeZero.ne _) (Nat.mul_dvd_mul_left 3 (stalk_in Q))) hf
    beyond (canopy h (stalk_in Q) w hn (stalk_under h) hj)

end
end Linnik2.Briar

end

/- BriarRays -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable (n : ℕ) (h : Nat.Coprime 3 Q)
def negshift (b : (ZMod Q)ˣ) (i : Fin n) := atOne h b - spark i
def addtwo (b : (ZMod Q)ˣ) (p : Fin n × Fin n) := shift n h b p.1 + spark p.2
def subtwo (b : (ZMod Q)ˣ) (p : Fin n × Fin n) := negshift n h b p.1 - spark p.2
def mix (b : (ZMod Q)ˣ) (p : Fin n × Fin n) := shift n h b p.1 - spark p.2
def addsub (b : (ZMod Q)ˣ) (p : (Fin n × Fin n) × Fin n) := addtwo n h b p.1 - spark p.2
def subadd (b : (ZMod Q)ˣ) (p : (Fin n × Fin n) × Fin n) := mix n h b p.1 - spark p.2
def origin := tint (cut h 1) (baseWeight (3*Q))

theorem negone : Density (negshift n h) (drift n 1 0 (origin h)) := by
  intro F
  have hh := reverse (start h 1 one_ne_zero) n F
  simpa only [←univ_product_univ,expect_product,expect_const univ_nonempty,atOne,negshift,
    origin,drift,Function.iterate_one,Function.iterate_zero_apply]
    using hh

theorem twice : Density (addtwo n h) (drift n 0 2 (origin h)) := forward (one n h) n
theorem ntwice : Density (subtwo n h) (drift n 2 0 (origin h)) := reverse (negone n h) n
theorem couple : Density (mix n h) (drift n 1 1 (origin h)) := reverse (one n h) n
theorem ptriple : Density (addsub n h) (drift n 1 2 (origin h)) := reverse (twice n h) n
theorem ntriple : Density (subadd n h) (drift n 2 1 (origin h)) := reverse (couple n h) n

end
end Linnik2.Briar

end

/- BriarLast -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q]

variable [NeZero n] {S : Finset ℕ}

def Rule (n : ℕ) (h : Nat.Coprime 3 Q) (S : Finset ℕ) (d e : ℕ)
    (L : (ZMod Q)ˣ → I → ZMod (3*Q)) (j : ℕ) : Prop :=
  ∀ c r : ℝ, 0 < c → 0 < r → ∃ z : (ZMod Q)ˣ → ℝ, (∀ b, 0 ≤ z b) ∧
    (𝔼 b, z b) ≤ fare c r j (d+e) ∧
    ∀ b (v : I → ℝ), (∀ i, |v i| ≤ r) →
      2 * |𝔼 i, v i * (output (cut h 1) n d e (L b i) -
        tint (-cut h 1) (band (3*Q) d e S) (L b i))| ≤ c*(𝔼 i, v i^2)+z b

structure Walks (n : ℕ) (h : Nat.Coprime 3 Q) (S : Finset ℕ) : Prop where
  p : Rule n h S 1 2 (shift n h) 1
  m : Rule n h S 2 1 (negshift n h) 1
  pp : Rule n h S 0 2 (addtwo n h) 2
  pm : Rule n h S 1 1 (mix n h) 2
  mm : Rule n h S 2 0 (subtwo n h) 2
  ppm : Rule n h S 0 1 (addsub n h) 3
  pmm : Rule n h S 1 0 (subadd n h) 3

theorem walks (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hn : Even n)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q) :
    Walks n h S := by
  have hh {A : Type} [Fintype A] {L : (ZMod Q)ˣ → A → ZMod (3*Q)}
      (j k : ℕ) {d e : ℕ}
      (hl : Density L (drift n j k (origin h))) (hd : 0 < d+e) (hj : 0 < j+k) :
      Rule n h S d e L (j+k) :=
    fun _ _ hc hr => hull w h hn hl hc hr hd hj hS hf
  exact ⟨hh 0 1 (one n h) (by decide) (by decide),hh 1 0 (negone n h) (by decide) (by decide),
    hh 0 2 (twice n h) (by decide) (by decide),hh 1 1 (couple n h) (by decide) (by decide),
    hh 2 0 (ntwice n h) (by decide) (by decide),hh 1 2 (ptriple n h) (by decide) (by decide),
    hh 2 1 (ntriple n h) (by decide) (by decide)⟩

end
end Linnik2.Briar

end

/- CordPower -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

def grad : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => grad n x + x^(2*n+1)/(2*n+1:ℝ)

def poly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => poly n x + x^(n+1)/((2*n+1:ℝ)*(2*n+2))

def slope : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => slope n x + x^n/(2*(2*n+1:ℝ))

lemma slope_nonneg (hx : 0 ≤ x) (n : ℕ) : 0 ≤ slope n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [slope]; positivity

lemma poly_zero (n : ℕ) : poly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih]

lemma grad_zero (n : ℕ) : grad n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [grad,ih]

lemma grad_eq (n : ℕ) (x : ℝ) : grad n x = 2*x*slope n (x^2) := by
  induction n with
  | zero => simp [grad,slope]
  | succ n ih =>
    rw [grad,ih,slope,pow_succ x (2*n),pow_mul]
    field_simp

lemma tan_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1-Real.tanh x^2) x := by
  have h := (cosh_pos x).ne'
  have he := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) h
  convert he using 1
  · exact funext Real.tanh_eq_sinh_div_cosh
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp

lemma tan_pos (x : ℝ) : 0 ≤ 1-Real.tanh x^2 := by
  have h := (cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh,div_pow]
  rw [←div_self (pow_ne_zero 2 h),←sub_div,Real.cosh_sq_sub_sinh_sq]
  positivity

end
end Linnik2.Cord

end

/- CordLower -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma power_support (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x^(n+1) - y^(n+1) - (n+1:ℝ)*y^n*(x-y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := add_nonneg (mul_nonneg hx ih)
      (show 0 ≤ (n+1:ℝ)*y^n*(x-y)^2 by positivity)
    push_cast
    exact h.trans_eq (by ring)

lemma support (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    poly n y + slope n y * (x-y) ≤ poly n x := by
  induction n with
  | zero => simp [poly,slope]
  | succ n ih =>
    rw [poly,poly,slope,add_mul (slope n y)]
    have hh : y^(n+1)/((2*n+1:ℝ)*(2*n+2)) + y^n/(2*(2*n+1:ℝ))*(x-y) ≤
        x^(n+1)/((2*n+1:ℝ)*(2*n+2)) := by
      field_simp
      linarith only [power_support n hx hy]
    linarith only [hh,ih]

lemma grad_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => t - grad n (Real.tanh t)) ((Real.tanh x)^(2*n)) x := by
  induction n with
  | zero => simpa [grad] using hasDerivAt_id' x
  | succ n ih =>
    simp only [grad,←sub_sub]
    convert ih.sub (((tan_deriv x).pow (2*n+1)).div_const (2*n+1:ℝ)) using 1
    push_cast
    field_simp
    ring

end
end Linnik2.Cord

end

/- CordDerivative -/
section
namespace Linnik2.Cord
open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {x y r s t u v a b c : ℝ} {n i j d : ℕ}

lemma poly_deriv (n : ℕ) (x : ℝ) : HasDerivAt (poly n) (slope n x) x := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    change HasDerivAt (fun t => poly n t + t^(n+1)/((2*n+1:ℝ)*(2*n+2))) _ _
    rw [slope]
    convert ih.add (((hasDerivAt_id' x).pow (n+1)).div_const ((2*n+1:ℝ)*(2*n+2))) using 1
    simp only [Nat.add_sub_cancel,Nat.cast_succ,mul_one,add_right_inj]
    field_simp

def rest (n : ℕ) (x : ℝ) := x*tanh x - log (cosh x) - poly n (tanh x^2)

lemma rest_deriv (n : ℕ) (x : ℝ) : HasDerivAt (rest n)
    ((1-tanh x^2)*(x-grad n (tanh x))) x := by
  have h := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  rw [←Real.tanh_eq_sinh_div_cosh] at h
  have e : HasDerivAt (fun t => poly n (tanh t^2))
      (slope n (tanh x^2) * (↑(2:ℕ) * tanh x^(2-1:ℕ) * (1-tanh x^2))) x :=
    (poly_deriv n (tanh x^2)).comp x ((tan_deriv x).pow 2)
  rw [show (1-tanh x^2)*(x-grad n (tanh x)) =
      1*tanh x + x*(1-tanh x^2) - tanh x -
        slope n (tanh x^2) * (↑(2:ℕ) * tanh x^(2-1:ℕ) * (1-tanh x^2)) by
          rw [grad_eq]; norm_num; ring]
  exact (((hasDerivAt_id' x).mul (tan_deriv x)).sub h).sub e

end
end Linnik2.Cord

end
