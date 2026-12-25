import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.DswBreachCut.TripleBound
import Conjectures.Goldbach.DswBreachCut.Bilinear

/- Table -/
section
noncomputable section
open Finset
open scoped Classical
namespace DswBreach.Table
variable {I J : Type} [Fintype I] [Fintype J]

def entries (S : I → J → ℝ) : Option I → Option J → ℝ
  | none, none => ∑ i, ∑ j, S i j
  | some i, none => ∑ j, S i j
  | none, some j => ∑ i, S i j
  | some i, some j => S i j

def pair (A B : Option I → Option J → ℝ) :=
  A none none * B none none -
  (∑ i : I, A (some i) none * B (some i) none) -
  (∑ j : J, A none (some j) * B none (some j)) +
  ∑ i : I, ∑ j : J, A (some i) (some j) * B (some i) (some j)

lemma pair_symm (A B : Option I → Option J → ℝ) :
    pair A B = pair B A := by
  unfold pair
  simp only [mul_comm]

lemma pair_add (A B C : Option I → Option J → ℝ) :
    pair (A+B) C = pair A C + pair B C := by
  simp only [pair,Pi.add_apply,add_mul,sum_add_distrib]
  ring

lemma pair_split (A B : Option I → Option J → ℝ) :
    pair (A+B) (A+B) = pair A A + 2 * pair A B + pair B B := by
  rw [pair_add,pair_symm A _,pair_add,pair_symm B (A+B),pair_add,pair_symm B A]
  ring

def omitPair (A : Option I → Option J → ℝ) (i : I) (j : J) :=
  A none none - A (some i) none - A none (some j) + A (some i) (some j)

lemma pair_right (A : Option I → Option J → ℝ) (S : I → J → ℝ) :
    pair A (entries S) = ∑ i, ∑ j, S i j * omitPair A i j := by
  simp only [pair,entries,omitPair,mul_sum,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f := fun j i => A none (some j) * S i j)]
  simp only [mul_comm]

lemma sum_remove {α : Type} [Fintype α] (f : α → ℝ) (x : α) :
    (∑ a, f a) - f x = ∑ a ∈ univ.erase x, f a := by
  rw [← add_sum_erase _ _ (mem_univ x),add_sub_cancel_left]

lemma omit_entries (S : I → J → ℝ) (i : I) (j : J) :
    omitPair (entries S) i j = ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, S u v := by
  simp only [omitPair,entries]
  rw [sub_add,sum_remove,sum_remove,← sum_sub_distrib]
  simp_rw [sum_remove]

lemma pair_square (A : Option I → Option J → ℝ) :
    pair A A ≤ A none none ^ 2 + ∑ i : I, ∑ j : J, A (some i) (some j) ^ 2 := by
  simp only [pair,sq]
  exact add_le_add_left (le_trans (sub_le_self _ (sum_nonneg fun _ _ => mul_self_nonneg _))
    (sub_le_self _ (sum_nonneg fun _ _ => mul_self_nonneg _))) _

lemma pair_bound (A : Option I → Option J → ℝ) (S : I → J → ℝ) (X : I → ℝ) (Y : J → ℝ)
    (hs : ∀ i j, 0 ≤ S i j)
    (hx : ∀ i, (∑ j : J, A (some i) (some j)) ≤ A (some i) none + X i)
    (hy : ∀ j, (∑ i : I, A (some i) (some j)) ≤ A none (some j) + Y j)
    (ha : ∀ i j, 0 ≤ A (some i) (some j)) :
    pair (A+entries S) (A+entries S) ≤
      A none none ^ 2 + (∑ i : I, ∑ j : J, A (some i) (some j) ^ 2) +
      2 * (∑ i, ∑ j, S i j * (A none none + X i + Y j)) +
      ∑ i, ∑ j, S i j * ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, S u v := by
  rw [pair_split,pair_right,pair_right]
  simp_rw [omit_entries]
  refine add_le_add (add_le_add (pair_square A) (mul_le_mul_of_nonneg_left ?_ (by norm_num))) le_rfl
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hs i j)
  have h₁ := le_trans (single_le_sum (s := univ) (f := fun t => A (some i) (some t))
    (fun t _ => ha i t) (mem_univ j)) (hx i)
  have h₂ := le_trans (sum_nonneg (fun t _ => ha t j)) (hy j)
  unfold omitPair
  linarith


def orientation (i : Option I) : ℝ := if i = none then 1 else -1

lemma signed (A : Option I → Option J → ℝ) :
    (∑ i, ∑ j, orientation i * orientation j * A i j ^ 2) = pair A A := by
  simp only [Fintype.sum_option,orientation,ite_true,reduceCtorEq,ite_false,
    neg_mul,mul_neg,one_mul,mul_one,sum_neg_distrib,sum_add_distrib,sq,pair]
  ring

lemma apply_bound (G : Option I → Option J → ℝ) (S : I → J → ℝ) (X : I → ℝ) (Y : J → ℝ)
    (hs : ∀ i j, 0 ≤ S i j)
    (hx : ∀ i, (∑ j : J, G (some i) (some j)) ≤ G (some i) none + X i)
    (hy : ∀ j, (∑ i : I, G (some i) (some j)) ≤ G none (some j) + Y j)
    (ha : ∀ i j, S i j ≤ G (some i) (some j)) :
    pair G G ≤
      (G none none - ∑ i, ∑ j, S i j) ^ 2 +
      (∑ i : I, ∑ j : J, (G (some i) (some j) - S i j) ^ 2) +
      2 * (∑ i, ∑ j, S i j * ((G none none - ∑ u, ∑ v, S u v) + X i + Y j)) +
      ∑ i, ∑ j, S i j * ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, S u v := by
  have hu : ∀ i, (∑ j : J, (G-entries S) (some i) (some j)) ≤
      (G-entries S) (some i) none + X i := by
    intro i
    simp only [Pi.sub_apply,entries,sum_sub_distrib]
    linarith [hx i]
  have hv : ∀ j, (∑ i : I, (G-entries S) (some i) (some j)) ≤
      (G-entries S) none (some j) + Y j := by
    intro j
    simp only [Pi.sub_apply,entries,sum_sub_distrib]
    linarith [hy j]
  have e := pair_bound (G-entries S) S X Y hs hu hv (fun i j => sub_nonneg.mpr (ha i j))
  rw [sub_add_cancel] at e
  exact e


variable {Ω : Type}

def observe (f : I → ℝ) : Option I → ℝ
  | none => (∑ i, f i)-1
  | some i => f i

def joint (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ)
    (i : Option I) (j : Option J) : ℝ :=
  ∑ x ∈ S, observe (f x) i * observe (g x) j

def marginal (S : Finset Ω) (f : Ω → I → ℝ) (i : I) := ∑ x ∈ S, f x i

lemma joint_left (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) (i : I) :
    (∑ j : J, joint S f g (some i) (some j)) =
      joint S f g (some i) none + marginal S f i := by
  simp only [joint,observe,marginal,mul_sub,mul_one,sum_sub_distrib,sub_add_cancel]
  rw [sum_comm]
  simp only [mul_sum]

lemma joint_right (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) (j : J) :
    (∑ i : I, joint S f g (some i) (some j)) =
      joint S f g none (some j) + marginal S g j := by
  simp only [joint,observe,marginal,sub_mul,one_mul,sum_sub_distrib,sub_add_cancel]
  rw [sum_comm]
  simp only [sum_mul]

def cut (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) (p : I → J → Prop)
    (i : I) (j : J) : ℝ :=
  if p i j then joint S f g (some i) (some j) else 0

def regular (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) (p : I → J → Prop) :=
  joint S f g none none - ∑ i, ∑ j, cut S f g p i j

theorem joint_bound (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) (p : I → J → Prop)
    (hf : ∀ x ∈ S, ∀ i, 0 ≤ f x i) (hg : ∀ x ∈ S, ∀ j, 0 ≤ g x j) :
    pair (joint S f g) (joint S f g) ≤
      regular S f g p ^ 2 + (∑ i, ∑ j, cut S f g (fun i j => ¬p i j) i j ^ 2) +
      2 * (∑ i, ∑ j, cut S f g p i j * (regular S f g p + marginal S f i + marginal S g j)) +
      ∑ i, ∑ j, cut S f g p i j * ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, cut S f g p u v := by
  have h (i : I) (j : J) : 0 ≤ joint S f g (some i) (some j) :=
    sum_nonneg fun x hx => mul_nonneg (hf x hx i) (hg x hx j)
  have hc (i j) : 0 ≤ cut S f g p i j := by unfold cut;split;exact h i j;exact le_rfl
  have hd (i j) : cut S f g p i j ≤ joint S f g (some i) (some j) := by
    unfold cut
    split
    · exact le_rfl
    exact h i j
  have he (i j) : joint S f g (some i) (some j) - cut S f g p i j =
      cut S f g (fun i j => ¬p i j) i j := by
    by_cases hp : p i j <;> simp [cut,hp]
  have hb := apply_bound (joint S f g) (cut S f g p) (marginal S f) (marginal S g)
    hc (fun i => (joint_left _ _ _ i).le) (fun j => (joint_right _ _ _ j).le) hd
  simp_rw [he] at hb
  exact hb

end DswBreach.Table
end
end

/- Histogram -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Flags
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

open Table
variable [Fintype F] {d : ℕ} {s t : Fin k → F}

abbrev Event (F : Type) [Field F] (z : ℕ) := F[X] × V F z × V F z

def events (z : ℕ) (T : Finset F[X]) (g : Mat F[X]) :=
  (T ×ˢ (univ : Finset (V F z × V F z))).filter
    fun e => Arrow e.1 g e.2.1.val e.2.2.val

def markWeight (H : ℕ) (P D a μ x : F[X]) (s : Fin k → F) (w : V F d) : ℝ :=
  if P*(D*X^k) ∣ place P D a μ x s-(X^d+w.val) then (Fintype.card F:ℝ)^H else 0

lemma markWeight_pos (H : ℕ) (P D a μ x : F[X]) (s : Fin k → F) (w : V F d) :
    0 ≤ markWeight H P D a μ x s w := by
  unfold markWeight
  split <;> positivity

lemma as_real (H : ℕ) (P D a μ x : F[X]) (s : Fin k → F) (w : V F d) :
    hit H P D a μ x s w = (markWeight H P D a μ x s w:ℂ) := by
  simp [hit,markWeight,apply_ite Complex.ofReal]

lemma component_real (hp : P ∈ M F z) (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (hh : 0 < H) (hz : H ≤ z+r+k) (s : Fin k → F)
    (i : V F (b-r) × V F r) (o : Option (V F (z+r+k-H))) (x : V F z) :
    component ψ D b r H (z+r+k-H) P s (i,o) x =
    (observe (fun w : V F (z+r+k-H) => markWeight H P D i.1.val i.2.val x.val s w) o:ℂ) := by
  cases o with
  | some w => exact as_real _ _ _ _ _ _ _ _
  | none =>
    have hm := hp.1.mul (hd.mul (monic_X_pow k))
    have hn : (P*(D*X^k)).natDegree = z+r+k := by
      rw [hp.1.natDegree_mul (hd.mul (monic_X_pow k)),hd.natDegree_mul (monic_X_pow k),
        hp.2,hr,natDegree_X_pow,add_assoc]
    simp only [component,signal,observe,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum]
    rw [single_mark hp.1 hd hψ hh (by omega),← short_sum hm (show z+r+k-H =
      (P*(D*X^k)).natDegree-H by omega)]
    simp [markWeight,apply_ite Complex.ofReal]

abbrev Tag (F : Type) [Field F] (b r : ℕ) := V F (b-r) × V F r

def obsL (H : ℕ) (D : F[X]) (s : Fin k → F) (i : Tag F b r) (e : Event F z) (w : V F d) :=
  markWeight H e.1 D i.1.val i.2.val e.2.1.val s w

def obsR (H : ℕ) (D : F[X]) (s : Fin k → F) (i : Tag F b r) (e : Event F z) (w : V F d) :=
  markWeight H e.1 D i.1.val i.2.val e.2.2.val s w

def board (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (g : Mat F[X]) (s t : Fin k → F)
    (i j : Tag F b r) : Option (V F d) → Option (V F d) → ℝ :=
  Table.joint (events z T g) (obsL H D s i) (obsR H D t j)

lemma part_real (T : Finset F[X]) (ht : ∀ P ∈ T, P ∈ M F z)
    (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (hh : 0 < H) (hz : H ≤ z+r+k)
    (g : Mat F[X]) (s t : Fin k → F) (i j : Tag F b r)
    (o p : Option (V F (z+r+k-H))) :
    (∑ P ∈ T, part (z := z) P g (component ψ D b r H (z+r+k-H) P s (i,o))
        (component ψ D b r H (z+r+k-H) P t (j,p))) =
      (board z H (z+r+k-H) T D g s t i j o p:ℂ) := by
  rw [board,Table.joint,events,sum_filter,sum_product,Complex.ofReal_sum]
  refine sum_congr rfl fun P hp => ?_
  rw [part,Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,component_real (ht P hp) hd hr hψ hh hz,Complex.conj_ofReal]
  rfl


lemma signed_coeff (i : Tag F b r) (o : Option (V F d)) :
    coeffSign F b r d (i,o) = ((Fintype.card F:ℝ)^r)⁻¹ * orientation o := by
  cases o <;> simp [coeffSign,orientation,scalar]

def subtotal (z H b r d : ℕ) (T : Finset F[X]) (D : F[X]) (g : Mat F[X]) (s t : Fin k → F) :=
  ∑ i ∈ testSet F b r, ∑ j ∈ testSet F b r,
    Table.pair (board z H d T D g s t i j) (board z H d T D g s t i j)

theorem score_eq (T : Finset F[X]) (ht : ∀ P ∈ T, P ∈ M F z)
    (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (hh : 0 < H) (hz : H ≤ z+r+k)
    (L : F[X]) (b : ℕ) :
    score (z := z) (k := k) L T (indices F b r (z+r+k-H)) (coeffSign F b r (z+r+k-H))
      (component ψ D b r H (z+r+k-H)) =
    (((Fintype.card F:ℝ)^r)⁻¹)^2 *
      ∑ s : Fin k → F, ∑ t, ∑ g ∈ inbound L s t,
        subtotal z H b r (z+r+k-H) T D g.val s t := by
  rw [score,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [indices,sum_product,subtotal,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_product]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Table.signed,mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [signed_coeff,signed_coeff,part_real T ht hd hr hψ hh hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

end DswBreach.Flags
end
end

/- HitAlgebra -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


def Reaches (P D a μ x : F[X]) (s : Fin k → F) (w : V F d) : Prop :=
  P*(D*X^k) ∣ place P D a μ x s - (X^d+w.val)

def word (w : V F d) := X^d + w.val

def offset (a : F[X]) (s : Fin k → F) (w : V F d) := word w - a*PP k 1 s

lemma reaches_iff {w : V F d} (hc : IsCoprime P D) :
    Reaches P D a μ x s w ↔
      (P*X^k ∣ offset a s w-a*x*X^k ∧ D*X^k ∣ offset a s w-μ*X^k) := by
  have e := crtValue_spec hc (a*x) μ
  let c := crtValue P D (a*x) μ
  have hp : P*X^k ∣ c*X^k-a*x*X^k := by rw [← sub_mul];exact mul_dvd_mul e.1 dvd_rfl
  have hd : D*X^k ∣ c*X^k-μ*X^k := by rw [← sub_mul];exact mul_dvd_mul e.2 dvd_rfl
  have he : Reaches P D a μ x s w ↔ P*(D*X^k) ∣ offset a s w-c*X^k := by
    rw [Reaches,dvd_sub_comm,place,offset,word,sub_sub]
    unfold c
    rw [add_comm _ (a*PP k 1 s)]
  rw [he]
  constructor
  · intro h
    have hm : P*X^k ∣ P*(D*X^k) := mul_dvd_mul dvd_rfl (dvd_mul_left _ _)
    exact ⟨by simpa using dvd_add (hm.trans h) hp,
      by simpa using dvd_add ((dvd_mul_left _ _).trans h) hd⟩
  rintro ⟨h₁,h₂⟩
  have h₁' : P*X^k ∣ offset a s w-c*X^k := by simpa using dvd_sub h₁ hp
  have h₂' : D*X^k ∣ offset a s w-c*X^k := by simpa using dvd_sub h₂ hd
  rw [← mul_assoc]
  obtain ⟨r,hr⟩ := (dvd_mul_left _ _).trans h₁'
  rw [hr,mul_comm (X^k),mul_dvd_mul_iff_right (monic_X_pow k).ne_zero] at h₁' h₂' ⊢
  exact hc.mul_dvd h₁' h₂'

lemma reaches_div {w : V F d} (hc : IsCoprime P D) (e : Reaches P D a μ x s w)
    (hp : G ∣ P) (ha : G ∣ a) : G ∣ word w := by
  have h := (reaches_iff hc).mp e
  have h' := ((hp.trans (dvd_mul_right P (X^k))).trans h.1)
  have he : G ∣ offset a s w := by
    simpa using dvd_add h' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha x) (X^k))
  unfold offset at he
  simpa using dvd_add he (dvd_mul_of_dvd_left ha (PP k 1 s))

lemma reaches_low {w : V F d} (hc : IsCoprime P D) (e : Reaches P D a μ x s w) :
    X^k ∣ offset a s w := by
  have h := (dvd_mul_left _ _).trans ((reaches_iff hc).mp e).2
  simpa using dvd_add h (dvd_mul_left (X^k) μ)

lemma reaches_diff {x' : F[X]} {w : V F d} (hc : IsCoprime P D)
    (e : Reaches P D a μ x s w) (e' : Reaches P D a μ x' s w) :
    P ∣ a*(x-x') := by
  have h := dvd_sub ((reaches_iff hc).mp e').1 ((reaches_iff hc).mp e).1
  rwa [sub_sub_sub_cancel_left,← sub_mul,mul_dvd_mul_iff_right (monic_X_pow k).ne_zero,← mul_sub] at h

lemma residue_unique {P' x' : F[X]} {w : V F d} (hd : D.Monic) (hr : D.natDegree = r)
    (hc : IsCoprime P D) (hc' : IsCoprime P' D) {j j' : V F r}
    (e : Reaches P D a j.val x s w) (e' : Reaches P' D a j'.val x' s w) :
    j = j' := by
  have h := dvd_sub ((reaches_iff hc').mp e').2 ((reaches_iff hc).mp e).2
  rw [sub_sub_sub_cancel_left,← sub_mul,mul_dvd_mul_iff_right (monic_X_pow k).ne_zero] at h
  exact Subtype.ext (sub_eq_zero.mp (short_zero_of_dvd hd.ne_zero hr
    ((V F _).sub_mem j.property j'.property) h))


lemma transfer_dvd {x' y' : F[X]} (hg : g.det = 1) (e : Arrow P g x y) (e' : Arrow P g x' y')
    (h : P ∣ a*(y-y')) : P ∣ a*(x-x') := by
  have hd : (g 0 0-x'*g 1 0)*(g 1 0*y'+g 1 1) = 1 + g 1 0*path g x' y' := by
    rw [Matrix.det_fin_two] at hg
    unfold path
    linear_combination hg
  have hp : IsCoprime (g 1 0*y'+g 1 1) P := by
    obtain ⟨c,hc⟩ := e'
    exact ⟨g 0 0-x'*g 1 0,-g 1 0*c,by rw [hd,hc];ring⟩
  apply hp.symm.dvd_of_dvd_mul_right
  have he : P ∣ a*(path g x' y'-path g x y) := dvd_mul_of_dvd_right (dvd_sub e' e) _
  convert dvd_add he (dvd_mul_of_dvd_right h (g 0 0-x*g 1 0)) using 1
  unfold path
  ring

lemma transport_inj (hp : P ∈ M F z) (hg : g.det = 1)
    {x : F[X]} {y y' : V F z} (e : Arrow P g x y.val) (e' : Arrow P g x y'.val) :
    y = y' := by
  have hd : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  have h := transfer_dvd (a := 1) hd e.rev e'.rev (by simp)
  rw [one_mul] at h
  exact Subtype.ext (sub_eq_zero.mp (short_zero_of_dvd hp.1.ne_zero hp.2
    ((V F _).sub_mem y.property y'.property) h))

lemma common_class (hp : P.Monic) (ha : P ∣ a*x) (hb : P ∣ B*x) :
    P / common P a B ∣ x := by
  let G := common P a B
  have hh := common_mem hp a B
  have hg : G ∈ divisors3 P a B := hh
  obtain ⟨hm,hp',ha',hb'⟩ := (mem_divisors3 hp.ne_zero).mp hg
  apply primitive_inj ((primitive_quot hp hg).mpr rfl)
  · apply (mul_dvd_mul_iff_left hm.ne_zero).mp
    rw [← mul_assoc,EuclideanDomain.mul_div_cancel' hm.ne_zero hp',
      EuclideanDomain.mul_div_cancel' hm.ne_zero ha']
    exact ha
  apply (mul_dvd_mul_iff_left hm.ne_zero).mp
  rw [← mul_assoc,EuclideanDomain.mul_div_cancel' hm.ne_zero hp',
    EuclideanDomain.mul_div_cancel' hm.ne_zero hb']
  exact hb

def asForm (g : Mat F[X]) (hg : g.det = 1) : Form F[X] where
  S := -g 1 0
  u := g 0 0
  v := g 1 1
  t := -g 0 1
  det := by rw [Matrix.det_fin_two] at hg;linear_combination hg

def obstruction (g : Mat F[X]) (hg : g.det = 1) (a B : F[X])
    (s t : Fin k → F) (i j : V F d) :=
  (asForm g hg).value (a*X^k) (B*X^k) (offset a s i) (-offset B t j)

lemma divides_obstruction (hg : g.det = 1) (hc : IsCoprime P D) (e : Arrow P g x y)
    {i j : V F d} (hi : Reaches P D a μ x s i) (hj : Reaches P D B ν y t j) :
    P ∣ obstruction g hg a B s t i j := by
  have hx := (reaches_iff hc).mp hi
  have hy := (reaches_iff hc).mp hj
  obtain ⟨l,hl⟩ := (dvd_mul_right _ _).trans hx.1
  obtain ⟨m,hm⟩ := (dvd_mul_right _ _).trans hy.1
  obtain ⟨n,hn⟩ := e
  rw [obstruction,asForm,Form.value,sub_eq_iff_eq_add.mp hl,sub_eq_iff_eq_add.mp hm]
  refine ⟨-(a*X^k)*(B*X^k)*n+(g 1 0*y+g 1 1)*(B*X^k)*l+
    (x*g 1 0-g 0 0)*(a*X^k)*m+g 1 0*P*l*m,?_⟩
  unfold path at hn
  dsimp
  linear_combination -(a*X^k)*(B*X^k)*hn

end DswBreach.Cells
end
end

/- HitCount -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {T : Finset F[X]} {i j : V F d}

lemma class_bound {R : Type} {S : Finset R} (hp : P ∈ M F z)
    (hg : G ∈ monicDivisors P) (f : R → V F z)
    (hf : Set.InjOn f S) (he : ∀ x ∈ S, ∀ y ∈ S, P / G ∣ (f x).val-(f y).val) :
    S.card ≤ Fintype.card F ^ G.natDegree := by
  obtain ⟨hm,hh,_⟩ := div_monic_of_mem_monicDivisors hp.1 hg
  have hr := ((mem_monicDivisors_iff hp.1.ne_zero).mp hg).1
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  have h := card_class hr hm (f w).val
  rw [hh,hp.2] at h
  rw [← h]
  refine card_le_card_of_injOn f ?_ hf
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,he x hx w hw⟩

def cell (z : ℕ) (T : Finset F[X]) (D : F[X]) (g : Mat F[X])
    (a μ B ν : F[X]) (s t : Fin k → F) (i j : V F d) :=
  (events z T g).filter fun e =>
    Reaches e.1 D a μ e.2.1.val s i ∧ Reaches e.1 D B ν e.2.2.val t j

lemma member {e : Event F z} :
    e ∈ cell z T D g a μ B ν s t i j ↔ e.1 ∈ T ∧ Arrow e.1 g e.2.1.val e.2.2.val ∧
      Reaches e.1 D a μ e.2.1.val s i ∧ Reaches e.1 D B ν e.2.2.val t j := by
  simp [cell,events,and_assoc]

lemma slice_bound (hp : P ∈ M F z) (hc : IsCoprime P D) (hg : g.det = 1) :
    ((cell z T D g a μ B ν s t i j).filter fun e => e.1 = P).card ≤
      Fintype.card F ^ (common P a B).natDegree := by
  refine class_bound hp (mem_filter.mp (common_mem hp.1 a B)).1 (fun e => e.2.1) ?_ ?_
  · intro p h₁ q h₂ he
    obtain ⟨h₁,ep⟩ := mem_filter.mp h₁
    obtain ⟨h₂,eq⟩ := mem_filter.mp h₂
    have h₁' := (member.mp h₁).2.1
    have h₂' := (member.mp h₂).2.1
    change p.2.1 = q.2.1 at he
    rw [ep,he] at h₁'
    rw [eq] at h₂'
    exact Prod.ext (ep.trans eq.symm) (Prod.ext he (transport_inj hp hg h₁' h₂'))
  intro p h₁ q h₂
  obtain ⟨h₁,ep⟩ := mem_filter.mp h₁
  obtain ⟨h₂,eq⟩ := mem_filter.mp h₂
  obtain ⟨_,e,hx,hy⟩ := member.mp h₁
  obtain ⟨_,e',hx',hy'⟩ := member.mp h₂
  rw [ep] at e hx hy
  rw [eq] at e' hx' hy'
  exact common_class hp.1 (reaches_diff hc hx hx') (transfer_dvd hg e e' (reaches_diff hc hy hy'))

lemma max_fibre {α β : Type} [DecidableEq β] (S : Finset α) (R : Finset β) (f : α → β)
    (cost : β → ℕ) (hne : S.Nonempty)
    (hm : ∀ x ∈ S, f x ∈ R)
    (hb : ∀ x ∈ S, (S.filter fun w => f w = f x).card ≤ cost (f x)) :
    ∃ x ∈ S, S.card ≤ R.card * cost (f x) := by
  obtain ⟨e,he,hmax⟩ := exists_max_image S (fun e => cost (f e)) hne
  refine ⟨e,he,?_⟩
  have hf := sum_card_fiberwise_eq_card_filter S R f
  rw [filter_true_of_mem hm] at hf
  rw [← hf]
  refine sum_le_card_nsmul _ _ _ ?_
  intro y _
  rcases (S.filter fun x => f x = y).eq_empty_or_nonempty with h | ⟨w,hw⟩
  · simp [h]
  obtain ⟨hw₀,eh⟩ := mem_filter.mp hw
  rw [← eh]
  exact (hb w hw₀).trans (hmax w hw₀)

lemma max_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hg : g.det = 1) (hn : obstruction g hg a B s t i j ≠ 0)
    (he : (cell z T D g a μ B ν s t i j).Nonempty) :
    ∃ e ∈ cell z T D g a μ B ν s t i j,
      (cell z T D g a μ B ν s t i j).card ≤
        (monicDivisors (obstruction g hg a B s t i j)).card *
          Fintype.card F ^ (common e.1 a B).natDegree := by
  refine max_fibre _ _ Prod.fst (fun P => Fintype.card F ^ (common P a B).natDegree) he ?_ ?_
  · intro p hp
    obtain ⟨ht',ha,hx,hy⟩ := member.mp hp
    exact (mem_monicDivisors_iff hn).mpr ⟨(ht _ ht').1.1,
      divides_obstruction hg (ht _ ht').2 ha hx hy⟩
  intro w hw
  obtain ⟨hp,hc⟩ := ht _ (member.mp hw).1
  exact slice_bound (T := T) (a := a) (μ := μ) (B := B) (ν := ν)
    (s := s) (t := t) (i := i) (j := j) hp hc hg

end DswBreach.Cells
end
end

/- CardTools -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F]

lemma fibre_count {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β)
    (n : ℕ) (hm : ∀ x ∈ S, f x ∈ T)
    (hf : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ n) :
    S.card ≤ T.card * n := by
  have h := sum_card_fiberwise_eq_card_filter S T f
  rw [filter_true_of_mem hm] at h
  rw [← h]
  exact sum_le_card_nsmul _ _ _ hf

lemma same_res_card {R : Type} {S : Finset R} (hg : G.Monic) (hd : G.natDegree ≤ d)
    (f : R → V F d) (hf : Set.InjOn f S)
    (he : ∀ x ∈ S, ∀ y ∈ S, G ∣ (f x).val-(f y).val) :
    S.card ≤ Fintype.card F ^ (d-G.natDegree) := by
  let Q := (X : F[X])^(d-G.natDegree)
  have hq : Q.Monic := monic_X_pow _
  have hn : (Q*G).natDegree = d := by
    rw [hq.natDegree_mul hg,show Q.natDegree = _ from natDegree_X_pow _,Nat.sub_add_cancel hd]
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  have h := card_class hq hg (f w).val
  rw [hn,show Q.natDegree = _ from natDegree_X_pow _] at h
  rw [← h]
  refine card_le_card_of_injOn f ?_ hf
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,he x hx w hw⟩

def ell (a : F[X]) (k : ℕ) := (common (X^k) a a).natDegree

lemma low_count (a : F[X]) (k : ℕ) (w : V F d) :
    ((univ : Finset (Fin k → F)).filter (fun s => X^k ∣ offset a s w)).card ≤
      Fintype.card F ^ ell a k := by
  have hm : (X:F[X])^k ∈ M F k := ⟨monic_X_pow _,natDegree_X_pow _⟩
  refine class_bound hm (mem_filter.mp (common_mem hm.1 a a)).1
    (fun s => ⟨PP k 1 s,PP_mem' _ _ _⟩) ?_ ?_
  · exact fun _ _ _ _ he => PP_inj (congrArg Subtype.val he)
  intro s hs t ht
  have hh := dvd_sub (mem_filter.mp ht).2 (mem_filter.mp hs).2
  rw [offset,offset,sub_sub_sub_cancel_left,← mul_sub] at hh
  exact common_class hm.1 hh hh

lemma label_count (hg : G.Monic) (hd : G.natDegree ≤ d) :
    ((univ : Finset (V F d)).filter fun i => G ∣ word i).card ≤
      Fintype.card F ^ (d-G.natDegree) := by
  refine same_res_card hg hd id (Function.injective_id.injOn) ?_
  intro x hx y hy
  simpa [word] using dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma high_count (hd : k ≤ d) (a : F[X]) (s : Fin k → F) :
    ((univ : Finset (V F d)).filter fun i => X^k ∣ offset a s i).card ≤
      Fintype.card F ^ (d-k) := by
  have hk : k = ((X:F[X])^k).natDegree := (natDegree_X_pow k).symm
  refine (same_res_card (monic_X_pow k) (le_trans hk.ge hd)
    id (Function.injective_id.injOn) ?_).trans_eq (by rw [← hk])
  intro x hx y hy
  simpa [offset,word] using dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2

lemma multiple_count (hg : G.Monic) (hd : G.natDegree ≤ m)
    (S : Finset (V F m)) :
    (S.filter fun a => G ∣ a.val).card ≤ Fintype.card F^(m-G.natDegree) := by
  exact same_res_card hg hd id (Function.injective_id.injOn)
    (fun _ hx _ hy => dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2)

end DswBreach.Cells
end
end

/- CellFrame -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]}

abbrev Frame (L : F[X]) (k : ℕ) := Σ st : (Fin k → F) × (Fin k → F), Base L st.1 st.2
def frames (L : F[X]) (k : ℕ) :=
  (univ : Finset ((Fin k → F) × (Fin k → F))).sigma fun p => inbound L p.1 p.2

def baseC (p : Frame L k) : V F k := ⟨-p.2.val 1 0,(sg_prop p.2).2.2.1⟩

omit [Fintype F] in
lemma base_zero {p : Frame L k} (hc : (baseC p).val = 0) :
    p.2.val = 1 ∧ p.1.1 = p.1.2 := by
  have h := (sg_prop p.2).2.2
  change -p.2.val 1 0 = 0 at hc
  rw [hc,fits_zero] at h
  refine ⟨?_,h.2.2.2.symm⟩
  have hc' := neg_eq_zero.mp hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h.1,h.2.1,h.2.2.1,hc']

omit [Fintype F] in
lemma base_same {p q : Frame L k} (he : baseC p = baseC q)
    (hs : p.1.1 = q.1.1) (ht : p.1.2 = q.1.2) : p = q := by
  have h₁ : p.1 = q.1 := Prod.ext hs ht
  obtain ⟨r,p⟩ := p
  obtain ⟨r',q⟩ := q
  change r = r' at h₁
  subst r'
  exact congrArg (Sigma.mk r) (sg_unique p q (congrArg Subtype.val he))

omit [Fintype F] in
lemma base_uniq {p q : Frame L k} (hc : (baseC p).val ≠ 0)
    (he : baseC p = baseC q) (hs : p.1.1 = q.1.1) : p = q := by
  have h (p : Frame L k) (hp : (baseC p).val ≠ 0) :
      Rel (-(baseC p).val) p.1.1 p.1.2 := by
    have hd := sg_prop p.2
    exact rel_symm ⟨_,_,((fits_link hp hd.1).mp hd.2.2).2⟩
  have hp := h p hc
  have hq := h q (by rwa [← he])
  rw [← he,← hs] at hq
  exact base_same he hs (rel_unique (neg_ne_zero.mpr hc) hp hq)

omit [Fintype F] in
lemma base_equal {p q : Frame L k} (he : baseC p = baseC q) (hs : p.1.1 = q.1.1) : p = q := by
  by_cases hc : (baseC p).val = 0
  · exact base_same he hs ((base_zero hc).2.symm.trans (hs.trans (base_zero (p := q) (he ▸ hc)).2))
  exact base_uniq hc he hs

abbrev Location (L : F[X]) (k r d : ℕ) :=
  Frame L k × (V F r × V F r) × (V F d × V F d)

def locations (L : F[X]) (k r d : ℕ) : Finset (Location L k r d) :=
  frames L k ×ˢ univ

def countAt (z : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Location L k r d) :=
  cell z T D p.1.2.val a p.2.1.1.val B p.2.1.2.val p.1.1.1 p.1.1.2 p.2.2.1 p.2.2.2

def Supports (z : ℕ) (T : Finset F[X]) (D a B G : F[X]) (p : Location L k r d) :=
  (countAt z T D a B p).Nonempty ∧ G ∣ word p.2.2.1

lemma labels_determine (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    {p q : Location L k r d} (hp : Supports z T D a B G p) (hq : Supports z T D a B G q)
    (hf : p.1 = q.1) (hi : p.2.2.1 = q.2.2.1) (hj : p.2.2.2 = q.2.2.2) : p = q := by
  obtain ⟨x,hx⟩ := hp.1
  obtain ⟨y,hy⟩ := hq.1
  obtain ⟨ht₁,_,hx,hx'⟩ := member.mp hx
  obtain ⟨ht₂,_,hy,hy'⟩ := member.mp hy
  rw [hi,hf] at hx
  rw [hj,hf] at hx'
  exact Prod.ext hf (Prod.ext (Prod.ext (residue_unique hd hr (ht _ ht₁) (ht _ ht₂) hx hy)
    (residue_unique hd hr (ht _ ht₁) (ht _ ht₂) hx' hy')) (Prod.ext hi hj))

lemma support_low (ht : ∀ P ∈ T, IsCoprime P D)
    {p : Location L k r d} (hp : Supports z T D a B G p) :
    X^k ∣ offset a p.1.1.1 p.2.2.1 ∧ X^k ∣ offset B p.1.1.2 p.2.2.2 := by
  obtain ⟨x,hx⟩ := hp.1
  obtain ⟨ht₁,_,hx,hx'⟩ := member.mp hx
  exact ⟨reaches_low (ht _ ht₁) hx,reaches_low (ht _ ht₁) hx'⟩


variable {S : Finset (Location L k r d)}

lemma support_fixed (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hk : k ≤ d) (hs : ∀ p ∈ S, Supports z T D a B G p)
    (hi : ∀ p ∈ S, ∀ q ∈ S, p.2.2.1 = q.2.2.1)
    (hf : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1) :
    S.card ≤ Fintype.card F ^ (d-k) := by
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  apply le_trans _ (high_count hk B p.1.1.2)
  refine card_le_card_of_injOn (fun q => q.2.2.2) ?_ ?_
  · intro q hq
    have h := (support_low ht (hs q hq)).2
    rw [hf q hq p hp] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  intro q hq u hu he
  exact labels_determine ht hd hr (hs q hq) (hs u hu) (hf q hq u hu) (hi q hq u hu) he

lemma support_base (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hk : k ≤ d) (hs : ∀ p ∈ S, Supports z T D a B G p)
    (hi : ∀ p ∈ S, ∀ q ∈ S, p.2.2.1 = q.2.2.1)
    (hf : ∀ p ∈ S, ∀ q ∈ S, p.1.1.1 = q.1.1.1) :
    S.card ≤ Fintype.card F^k * Fintype.card F^(d-k) := by
  rw [← card_V,← card_univ]
  refine fibre_count _ _ (fun p => baseC p.1) _ (fun _ _ => mem_univ _) ?_
  intro c _
  refine support_fixed ht hd hr hk (fun x hx => hs x (mem_filter.mp hx).1) ?_ ?_
  · exact fun p hp q hq => hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_filter.mp hp
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  exact base_equal (ep.trans eq.symm) (hf p hp q hq)

lemma support_first {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hk : k ≤ d) (hs : ∀ p ∈ S, Supports z T D a B G p)
    (i : V F d) (hi : ∀ p ∈ S, p.2.2.1 = i) :
    S.card ≤ Fintype.card F ^ ell a k * Fintype.card F^(d-k) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (low_count a k i))
  refine fibre_count _ _ (fun p => p.1.1.1) _ ?_ ?_
  · intro p hp
    have hh := (support_low ht (hs p hp)).1
    rw [hi p hp] at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  intro s _
  refine support_fixed ht hd hr hk (fun x hx => hs x (mem_filter.mp hx).1) ?_ ?_
  · exact fun p hp q hq => (hi p (mem_filter.mp hp).1).trans (hi q (mem_filter.mp hq).1).symm
  intro p hp q hq
  exact base_equal ((h₀ p (mem_filter.mp hp).1).trans (h₀ q (mem_filter.mp hq).1).symm)
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

theorem support_bound {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hk : k ≤ d) (hs : ∀ p ∈ S, Supports z T D a B G p)
    (hg : G.Monic) (hgd : G.natDegree ≤ d) :
    S.card ≤ Fintype.card F^(d-G.natDegree + (ell a k + (d-k))) := by
  rw [pow_add,pow_add _ (ell a k)]
  apply le_trans _ (Nat.mul_le_mul_right _ (label_count hg hgd))
  refine fibre_count _ _ (fun p => p.2.2.1) _ ?_ ?_
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _,(hs p hp).2⟩
  exact fun i _ => support_first (fun x hx => h₀ x (mem_filter.mp hx).1) ht hd hr hk (fun x hx => hs x (mem_filter.mp hx).1)
    i (fun _ hp => (mem_filter.mp hp).2)

end DswBreach.Cells
end
end

/- SquareCells -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def detAt (a B : F[X]) (p : Location L k r d) :=
  obstruction p.1.2.val p.1.2.2.1 a B p.1.1.1 p.1.1.2 p.2.2.1 p.2.2.2

def Regular (a B : F[X]) (p : Location L k r d) :=
  detAt a B p ≠ 0

def cost (K q : ℕ) (G : F[X]) := K^2 * q^(2*G.natDegree)

def accepted (z : ℕ) (T : Finset F[X]) (D a B G : F[X]) (p : Location L k r d) :=
  G ∣ B ∧ Supports z T D a B G p

lemma regular_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (p : Location L k r d) (hp : Regular a B p)
    (ha : a ≠ 0) (hb : (monicDivisors (detAt a B p)).card ≤ K) :
    (countAt z T D a B p).card ^ 2 ≤
    ∑ G ∈ monicDivisors a, if accepted z T D a B G p then cost K (Fintype.card F) G else 0 := by
  rcases (countAt z T D a B p).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨e,hm,hn⟩ := max_bound ht p.1.2.2.1 hp he
  obtain ⟨ht',_,hx,_⟩ := member.mp hm
  obtain ⟨hh,hc⟩ := ht _ ht'
  let G := common e.1 a B
  have hg : G ∈ divisors3 e.1 a B := common_mem hh.1 a B
  obtain ⟨mg,pg,ag,bg⟩ := (mem_divisors3 hh.1.ne_zero).mp hg
  have hi : G ∈ monicDivisors a := (mem_monicDivisors_iff ha).mpr ⟨mg,ag⟩
  have hgood : accepted z T D a B G p :=
    ⟨bg,he,reaches_div hc hx pg ag⟩
  apply le_trans _ (single_le_sum (f := fun G => if accepted z T D a B G p then
    cost K (Fintype.card F) G else 0) (fun _ _ => Nat.zero_le _) hi)
  rw [ite_eq_left hgood,cost,mul_comm 2 G.natDegree,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (hn.trans (Nat.mul_le_mul_right _ hb)) _

lemma one_divisor (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic)
    (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (G : F[X]) (hg : G.Monic) (hgd : G.natDegree ≤ d)
    (a B : F[X]) (K : ℕ) :
    (∑ p ∈ S, if accepted z T D a B G p then cost K (Fintype.card F) G else 0) ≤
      if G ∣ B then K^2 * Fintype.card F^(d+(d-k)+ell a k+G.natDegree) else 0 := by
  by_cases h : G ∣ B
  · simp only [accepted,h,true_and,ite_true]
    rw [← sum_filter,sum_const,smul_eq_mul]
    have hs := support_bound (a := a) (B := B) (S := S.filter (Supports z T D a B G))
      (fun x hx => h₀ x (mem_filter.mp hx).1) ht hd hr hk (fun x hx => (mem_filter.mp hx).2) hg hgd
    apply (Nat.mul_le_mul_right _ hs).trans_eq
    rw [cost,mul_left_comm,← pow_add]
    congr 2
    omega
  simp [accepted,h]


def ordinary (z : ℕ) (T : Finset F[X]) (D a B : F[X])
    (S : Finset (Location L k r d)) :=
  ∑ p ∈ S.filter (Regular a B), (countAt z T D a B p).card ^ 2

lemma single_pair (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c)
    (ha : a ≠ 0) (had : a.natDegree ≤ d)
    (hb : ∀ p ∈ S, Regular a B p → (monicDivisors (detAt a B p)).card ≤ K) :
    ordinary z T D a B S ≤
      ∑ G ∈ monicDivisors a, if G ∣ B then K^2 * Fintype.card F^(d+(d-k)+ell a k+G.natDegree) else 0 := by
  apply (sum_le_sum (s := S.filter (Regular a B)) (fun p hp =>
    regular_bound ht p (mem_filter.mp hp).2 ha (hb p (mem_filter.mp hp).1 (mem_filter.mp hp).2))).trans
  rw [sum_comm]
  refine sum_le_sum fun G hG => ?_
  obtain ⟨hm,hg⟩ := (mem_monicDivisors_iff ha).mp hG
  exact one_divisor (fun P hp => (ht P hp).2) hd hr hk _ (fun x hx => h₀ x (mem_filter.mp hx).1) G hm
    ((natDegree_le_of_dvd hg ha).trans had) a B K

lemma freq_degree {a : V F m} (ha : a ∈ frequencies F m) : a.val.natDegree < m :=
  (natDegree_lt_iff_degree_lt (mem_filter.mp ha).2).mpr (mem_degreeLT.mp a.property)

lemma pay_factor (hg : G.Monic) (hm : G.natDegree ≤ m) (K e : ℕ) :
    (∑ b ∈ frequencies F m, if G ∣ b.val then K*Fintype.card F^(e+G.natDegree) else 0) ≤
      K*Fintype.card F^(e+m) := by
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (multiple_count hg hm _)).trans_eq
  rw [mul_left_comm,← pow_add,show m-G.natDegree+(e+G.natDegree) = e+m by omega]

lemma single_frequency (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (hm : m ≤ d+1)
    {a : V F m} (ha : a ∈ frequencies F m) (hτ : (monicDivisors a.val).card ≤ K)
    (hb : ∀ b ∈ frequencies F m, ∀ p ∈ S, Regular a.val b.val p →
      (monicDivisors (detAt a.val b.val p)).card ≤ K) :
    (∑ b ∈ frequencies F m, ordinary z T D a.val b.val S) ≤
      K^3 * Fintype.card F^(d+(d-k)+m) * Fintype.card F^ell a.val k := by
  have han := (mem_filter.mp ha).2
  have had := freq_degree ha
  apply (sum_le_sum fun b hb₀ => single_pair ht hd hr hk S h₀ han (by omega) (hb b hb₀)).trans
  rw [sum_comm]
  apply le_trans (b := (monicDivisors a.val).card * (K^2*Fintype.card F^(d+(d-k)+ell a.val k+m)))
  · refine sum_le_card_nsmul _ _ _ fun G hG => ?_
    obtain ⟨hg,he⟩ := (mem_monicDivisors_iff han).mp hG
    exact pay_factor hg ((natDegree_le_of_dvd he han).trans had.le) _ _
  apply (Nat.mul_le_mul_right _ hτ).trans_eq
  rw [show d+(d-k)+ell a.val k+m = d+(d-k)+m+ell a.val k by omega,pow_add _ (d+(d-k)+m)]
  ring

lemma sum_ell (F : Type) [Field F] [Fintype F] (k m : ℕ) :
    (∑ a ∈ frequencies F m, Fintype.card F^ell a.val k) ≤
      (monicDivisors ((X:F[X])^k)).card * Fintype.card F^m := by
  let U := monicDivisors ((X:F[X])^k)
  have h (a : V F m) : Fintype.card F^ell a.val k ≤
      ∑ G ∈ U, if G ∣ a.val then 1*Fintype.card F^(0+G.natDegree) else 0 := by
    have hg := common_mem (monic_X_pow k) a.val a.val
    apply le_trans _ (single_le_sum (f := fun G : F[X] =>
      if G ∣ a.val then 1*Fintype.card F^(0+G.natDegree) else 0) (fun _ _ => Nat.zero_le _)
      (mem_filter.mp hg).1)
    rw [ite_eq_left (mem_filter.mp hg).2.1,zero_add,one_mul]
    exact le_rfl
  apply (sum_le_sum fun a _ => h a).trans
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ fun G hG => ?_
  have hg := ((mem_monicDivisors_iff (monic_X_pow k).ne_zero).mp hG).1
  by_cases hle : G.natDegree ≤ m
  · simpa only [zero_add,one_mul] using pay_factor hg hle 1 0
  refine le_trans (sum_eq_zero ?_).le (Nat.zero_le _)
  intro a ha
  exact ite_eq_right fun he =>
    hle ((natDegree_le_of_dvd he (mem_filter.mp ha).2).trans (freq_degree ha).le)


theorem ordinary_sum (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (hm : m ≤ d+1)
    (hx : (monicDivisors ((X:F[X])^k)).card ≤ K)
    (hτ : ∀ a ∈ frequencies F m, (monicDivisors a.val).card ≤ K)
    (hb : ∀ a ∈ frequencies F m, ∀ b ∈ frequencies F m, ∀ p ∈ S, Regular a.val b.val p →
      (monicDivisors (detAt a.val b.val p)).card ≤ K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, ordinary z T D a.val b.val S) ≤
      K^4 * Fintype.card F^(d+(d-k)+2*m) := by
  apply (sum_le_sum fun a ha => single_frequency ht hd hr hk S h₀ hm ha (hτ a ha) (hb a ha)).trans
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ ((sum_ell F k m).trans (Nat.mul_le_mul_right _ hx))).trans_eq
  rw [show d+(d-k)+2*m = d+(d-k)+m+m by omega,pow_add _ _ m]
  ring

lemma board_cell (T : Finset F[X]) (D : F[X]) (g : Mat F[X]) (H z : ℕ) (s t : Fin k → F)
    (u v : Tag F b r) (i j : V F d) :
    board z H d T D g s t u v (some i) (some j) =
      ((cell z T D g u.1.val u.2.val v.1.val v.2.val s t i j).card:ℝ) *
        (Fintype.card F:ℝ)^(H+H) := by
  rw [board,Table.joint,← nsmul_eq_mul,← sum_const,cell,sum_filter,pow_add]
  refine sum_congr rfl fun p _ => ?_
  simp only [Table.observe,obsL,obsR,markWeight,Reaches]
  split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto

end DswBreach.Cells
end
end
