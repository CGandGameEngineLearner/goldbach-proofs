import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

section
open Finset
namespace PeriodicOperator

abbrev Table := ℕ → ℚ

def Period (n : ℕ) (f : Table) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ≡ y [MOD n] → f x = f y

def Match (n k : ℕ) (f : Table) : Prop :=
  ∀ ⦃x y : ℕ⦄, n ∣ x+y → f y = (-1:ℚ)^k * f x

def weight (p k : ℕ) : ℚ := ((p:ℚ)⁻¹)^k

def step (p k : ℕ) (f : Table) : Table :=
  fun x => f x - weight p k * f (p*x)

def shift (t : ℕ) (f : Table) : Table := fun x => f (t*x)

def chain (k : ℕ) : List ℕ → Table → Table
  | [], f => f
  | p::l, f => step p k (chain k l f)

variable {n k p t : ℕ} {f g : Table}

lemma Period.mod (hf : Period n f) (x : ℕ) : f (x % n) = f x :=
  hf (Nat.mod_modEq x n)

lemma Period.shift (hf : Period n f) (t : ℕ) : Period n (shift t f) :=
  fun _ _ h => hf (h.mul_left t)

lemma Period.step (hf : Period n f) (p k : ℕ) : Period n (step p k f) := by
  intro x y h
  unfold PeriodicOperator.step
  rw [hf h, hf (h.mul_left p)]

lemma Match.step (hf : Match n k f) (p : ℕ) : Match n k (step p k f) := by
  intro x y h
  unfold PeriodicOperator.step
  have h' : n ∣ p*x+p*y := by rw [← mul_add]; exact dvd_mul_of_dvd_right h p
  rw [hf h, hf h']
  ring

lemma Period.chain (hf : Period n f) (k : ℕ) (l : List ℕ) : Period n (chain k l f) := by
  induction l with
  | nil => exact hf
  | cons p l ih => exact ih.step p k

lemma Match.chain (hf : Match n k f) (l : List ℕ) : Match n k (chain k l f) := by
  induction l with
  | nil => exact hf
  | cons p l ih => exact ih.step p

lemma weight_small (hp : 1 < p) (hk : 0 < k) : 0 < weight p k ∧ weight p k < 1 := by
  have h : (1:ℚ) < p := by exact_mod_cast hp
  exact ⟨pow_pos (inv_pos.mpr (by linarith)) k,
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h) hk.ne'⟩

lemma max_zero {α : Type*} (u : Finset α) (z : α → ℚ) {r : ℚ}
    (hr : 0 < r) (hs : r < 1)
    (rel : ∀ x ∈ u, ∃ y ∈ u, z x = r * z y) : ∀ x ∈ u, z x = 0 := by
  intro x hx
  obtain ⟨a,ha,hm⟩ := u.exists_max_image (fun i => |z i|) ⟨x,hx⟩
  by_contra ne
  have pos := lt_of_lt_of_le (abs_pos.mpr ne) (hm x hx)
  obtain ⟨b,hb,he⟩ := rel a ha
  have ht := (mul_le_mul_of_nonneg_left (hm b hb) hr.le).trans_lt (mul_lt_of_lt_one_left pos hs)
  exact (ne_of_lt ht) (by rw [← abs_of_pos hr, ← abs_mul, ← he])

lemma step_zero (hn : 0 < n) (hp : 1 < p) (hk : 0 < k)
    (hf : Period n f) (he : ∀ x, step p k f x = 0) : ∀ x, f x = 0 := by
  have hw := weight_small hp hk
  have rel (x : ℕ) (_ : x ∈ range n) : ∃ y ∈ range n, f x = weight p k * f y := by
    refine ⟨(p*x) % n, mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rw [hf.mod]
    exact sub_eq_zero.mp (he x)
  intro x
  rw [← hf.mod x]
  exact max_zero _ _ hw.1 hw.2 rel _ (mem_range.mpr (Nat.mod_lt _ hn))

theorem onto (hn : 0 < n) (hp : 1 < p) (hk : 0 < k) (hf : Period n f) :
    ∃ g, Period n g ∧ step p k g = f := by
  let m (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt _ hn⟩
  let A : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun z i => z i - weight p k * z (m (p*i.val))
      map_add' := by intro x y; ext i; simp only [Pi.add_apply]; ring
      map_smul' := by intro c y; ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have inj : Function.Injective A := by
    intro z w e
    have hw := weight_small hp hk
    let d (i : Fin n) := z i - w i
    have rel (i : Fin n) (_ : i ∈ univ) : ∃ j ∈ univ, d i = weight p k * d j := by
      refine ⟨m (p*i.val), mem_univ _, ?_⟩
      have eq := congrFun e i
      change z i - weight p k * z (m (p*i.val)) = w i - weight p k * w (m (p*i.val)) at eq
      unfold d
      linarith
    ext i
    exact sub_eq_zero.mp (max_zero _ _ hw.1 hw.2 rel i (mem_univ _))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj (fun i => f i.val)
  refine ⟨fun x => z (m x), ?_, ?_⟩
  · intro x y he
    exact congrArg z (Fin.ext he)
  · ext x
    have e := congrFun hz (m x)
    change z (m x) - weight p k * z (m (p*(x % n))) = f (x % n) at e
    have em : m (p*(x % n)) = m (p*x) := Fin.ext ((Nat.mod_modEq x n).mul_left p)
    rwa [em, hf.mod] at e

theorem match_of_step (hn : 0 < n) (hp : 1 < p) (hk : 0 < k) (hf : Period n f)
    (he : Match n k (step p k f)) : Match n k f := by
  let u := ((range n) ×ˢ (range n)).filter (fun a => n ∣ a.1 + a.2)
  let d (a : ℕ × ℕ) := f a.2 - (-1:ℚ)^k * f a.1
  have mem (x y : ℕ) (h : n ∣ x+y) : (x % n,y % n) ∈ u := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),
      mem_range.mpr (Nat.mod_lt _ hn)⟩, ?_⟩
    exact (((Nat.mod_modEq x n).add (Nat.mod_modEq y n)).dvd_iff dvd_rfl).mpr h
  have rel (a : ℕ × ℕ) (ha : a ∈ u) : ∃ b ∈ u, d a = weight p k * d b := by
    have h : n ∣ a.1+a.2 := (mem_filter.mp ha).2
    refine ⟨_, mem (p*a.1) (p*a.2) (by rw [← mul_add]; exact dvd_mul_of_dvd_right h p), ?_⟩
    have e := he h
    simp only [d, hf.mod]
    unfold step at e
    linarith
  have hw := weight_small hp hk
  intro x y h
  have e := max_zero _ _ hw.1 hw.2 rel _ (mem _ _ h)
  simp only [d, hf.mod, sub_eq_zero] at e
  exact e

theorem solve (hn : 0 < n) (hk : 0 < k) (hf : Period n f) (hm : Match n k f)
    (l : List ℕ) (hl : ∀ p ∈ l, 1 < p) :
    ∃ g, Period n g ∧ Match n k g ∧ chain k l g = f := by
  induction l generalizing f with
  | nil => exact ⟨f, hf, hm, rfl⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    obtain ⟨h,hh,rfl⟩ := onto hn hp hk hf
    obtain ⟨g,hg,gm,ge⟩ := ih hh (match_of_step hn hp hk hh hm)
      (fun q hq => hl q (List.mem_cons_of_mem p hq))
    exact ⟨g,hg,gm,by rw [chain, ge]⟩

def Hidden (n k : ℕ) (l : List ℕ) (f : Table) : Prop :=
  ∃ g, Period n g ∧ (∀ x, x.Coprime n → g x = 0) ∧ chain k l g = f

def mix (t : ℕ) (r : ℚ) (g : Table) : Table := fun x => g x - r * g (t*x)

lemma Period.mix (hg : Period n g) (t : ℕ) (r : ℚ) : Period n (mix t r g) := by
  intro x y he
  unfold PeriodicOperator.mix
  rw [hg he, hg (he.mul_left t)]

lemma chain_mix (k : ℕ) (l : List ℕ) (t : ℕ) (r : ℚ) (g : Table) :
    chain k l (mix t r g) = mix t r (chain k l g) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [chain, chain, ih]
    ext x
    simp only [step, mix, mul_left_comm t p x]
    ring

lemma Hidden.mix {l : List ℕ} (hf : Hidden n k l f) (ht : t.Coprime n) (r : ℚ) :
    Hidden n k l (mix t r f) := by
  obtain ⟨g,hg,hu,rfl⟩ := hf
  refine ⟨mix t r g, hg.mix t r, ?_, chain_mix _ _ _ _ _⟩
  intro x hx
  simp [PeriodicOperator.mix, hu x hx, hu _ (ht.mul_left hx)]

lemma weight_mul (p q k : ℕ) : weight (p*q) k = weight p k * weight q k := by
  simp [weight, mul_pow, mul_comm]

lemma weight_pow (p j k : ℕ) : weight (p^j) k = (weight p k)^j := by
  simp only [weight, Nat.cast_pow, inv_pow]
  rw [← pow_mul, ← pow_mul, mul_comm j k]

def Stops (p a t : ℕ) (r : ℚ) (f : Table) : Prop :=
  ∀ x, f (p^(a+1)*x) = r * f (p^a*(t*x))

lemma Stops.under {a : ℕ} {r : ℚ} (hf : Stops p a t r f) (s : ℕ) :
    Stops p a t r (shift s f) := by
  intro x
  simp only [shift, mul_left_comm s]
  exact hf (s*x)

lemma stops_of_step {a : ℕ} {r : ℚ} (hn : 0 < n) (hp : 1 < p) (hk : 0 < k)
    (hf : Period n f) (he : Stops p a t r (step p k f)) : Stops p a t r f := by
  let b (x : ℕ) := f (p^(a+1)*x) - r * f (p^a*(t*x))
  have hb : Period n b := by
    intro x y h
    unfold b
    rw [hf (h.mul_left (p^(a+1))), hf ((h.mul_left t).mul_left (p^a))]
  have hz (x : ℕ) : step p k b x = 0 := by
    have e := he x
    simp only [b, step] at e ⊢
    rw [mul_left_comm (p^(a+1)) p x, mul_left_comm t p, mul_left_comm (p^a) p]
    linarith
  intro x
  exact sub_eq_zero.mp (step_zero hn hp hk hb hz x)

def layer (p t : ℕ) (r : ℚ) : ℕ → Table → Table
  | 0, f => f
  | j+1, f => fun x => f (p^(j+1)*x) - r * f (p^j*(t*x))

def numerator (p a t k : ℕ) (r : ℚ) (f : Table) : Table :=
  fun x => ∑ j ∈ range (a+1), layer p t r j f x * (weight p k)^j

lemma telescope (p a t k : ℕ) (r : ℚ) (f : Table) (x : ℕ) :
    numerator p a t k r (step p k f) x =
      mix t (weight p k * r) f x -
        (weight p k)^(a+1) * (f (p^(a+1)*x) - r * f (p^a*(t*x))) := by
  unfold numerator
  induction a with
  | zero =>
    simp [layer, step, mix]
    ring
  | succ a ih =>
    rw [sum_range_succ, ih, layer]
    simp only [step, pow_succ' p, mul_assoc]
    ring

theorem Hidden.remove {a : ℕ} {r : ℚ} {l : List ℕ} (hf : Hidden n k (p::l) f)
    (hn : 0 < n) (hp : 1 < p) (hk : 0 < k) (ht : t.Coprime n)
    (he : Stops p a t r f) : Hidden n k l (numerator p a t k r f) := by
  obtain ⟨g,hg,hu,rfl⟩ := hf
  rw [chain] at he ⊢
  have hs := stops_of_step hn hp hk (hg.chain k l) he
  have heq : numerator p a t k r (step p k (chain k l g)) =
      PeriodicOperator.mix t (weight p k * r) (chain k l g) := by
    ext x
    rw [telescope, hs x, sub_self, mul_zero, sub_zero]
  rw [heq]
  exact Hidden.mix ⟨g,hg,hu,rfl⟩ ht _

lemma Period.layer (hf : Period n f) (p t : ℕ) (r : ℚ) (j : ℕ) :
    Period n (layer p t r j f) := by
  cases j with
  | zero => exact hf
  | succ j =>
    intro x y h
    simp only [PeriodicOperator.layer, hf (h.mul_left (p^(j+1))),
      hf ((h.mul_left t).mul_left (p^j))]

lemma Stops.layer {a : ℕ} {r : ℚ} (hf : Stops p a t r f) (q s : ℕ) (w : ℚ) (j : ℕ) :
    Stops p a t r (layer q s w j f) := by
  cases j with
  | zero => exact hf
  | succ j =>
    intro x
    have h := hf.under (q^(j+1)) x
    have h' := (hf.under (q^j)).under s x
    simp only [shift] at h h'
    simp only [PeriodicOperator.layer, h, h']
    ring

theorem recover {a : ℕ} {r : ℚ} {R : ℕ → Prop} (he : Stops p a t r f)
    (ht : ∀ x, R x → R (t*x))
    (hz : ∀ j ≤ a, ∀ x, R x → layer p t r j f x = 0) :
    ∀ j x, R x → f (p^j*x) = 0 := by
  intro j
  induction j with
  | zero =>
    intro x hx
    simpa only [pow_zero, one_mul, layer] using hz 0 (Nat.zero_le _) x hx
  | succ j ih =>
    intro x hx
    by_cases h : j+1 ≤ a
    · have eq := hz (j+1) h x hx
      simpa only [layer, ih _ (ht _ hx), mul_zero, sub_zero] using eq
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
    have eq : f (p^(j+1)*x) = r * f (p^j*(t*x)) := by
      rw [hb, show a+b+1 = a+1+b by omega, pow_add, mul_assoc, he, pow_add,
        mul_assoc, mul_left_comm t (p^b) x]
    rw [eq, ih _ (ht _ hx), mul_zero]

end PeriodicOperator
end

section
open Complex Filter Topology HurwitzZeta
namespace CotangentPath
variable {x s : ℝ}

lemma difference_bound (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (1:ℝ) 2)
    {m : ℝ} (hm : 1 ≤ m) :
    ‖(m+x)^(-s) - (m+1-x)^(-s)‖ ≤ 2 * (1 / m^2) := by
  have diff : ∀ z ∈ Set.Ici m,
      HasDerivWithinAt (fun z : ℝ => z ^ (-s)) (-s*z^(-s-1)) (Set.Ici m) z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [Set.mem_Ici.mp hz] :
      z ≠ 0))).hasDerivWithinAt
  have ctrl : ∀ z ∈ Set.Ici m, ‖-s*z^(-s-1)‖ ≤ 2 * (1 / m^2) := by
    intro z hz
    have zm := Set.mem_Ici.mp hz
    have pos : 0 < z := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith [hs.1] : 0 < s),
      abs_of_pos (Real.rpow_pos_of_pos pos _)]
    refine mul_le_mul hs.2 ?_ (by positivity) (by norm_num)
    calc
      _ ≤ z ^ (-(2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (hm.trans zm) (by linarith [hs.1])
      _ = 1 / z^2 := by rw [Real.rpow_neg pos.le, Real.rpow_two, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos (by linarith) 2)
        (pow_le_pow_left₀ (by linarith) zm _)
  have h := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le diff ctrl
    (show m+1-x ∈ Set.Ici m by exact Set.mem_Ici.mpr (by linarith [hx.2]))
    (show m+x ∈ Set.Ici m by exact Set.mem_Ici.mpr (by linarith [hx.1]))
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

noncomputable def pairTerm (x s : ℝ) (m : ℕ) : ℂ :=
  (((m:ℝ)+x)^(-s) - ((m:ℝ)+1-x)^(-s) : ℝ)

noncomputable def majorant (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then x^(-(2:ℝ)) + (1-x)^(-(2:ℝ)) else 2 * (1 / (m:ℝ)^2)

lemma majorant_sum (x : ℝ) : Summable (majorant x) := by
  rw [← summable_nat_add_iff 1]
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 2
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by simp [majorant]

lemma pair_bound (hx : x ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Icc (1:ℝ) 2)
    (m : ℕ) : ‖pairTerm x s m‖ ≤ majorant x m := by
  rw [pairTerm, Complex.norm_real, majorant]
  split
  next e =>
    subst m
    rw [Nat.cast_zero, zero_add, zero_add]
    refine (norm_sub_le _ _).trans ?_
    have pos : 0 < 1-x := sub_pos.mpr hx.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
      abs_of_pos (Real.rpow_pos_of_pos pos _)]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [hs.2]))
      (Real.rpow_le_rpow_of_exponent_ge pos (by linarith [hx.1]) (by linarith [hs.2]))
  next ne =>
    exact difference_bound ⟨hx.1.le,hx.2.le⟩ hs (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne)

lemma pair_summable (hx : x ∈ Set.Ioo (0:ℝ) 1) : Summable (pairTerm x 1) :=
  Summable.of_norm_bounded (majorant_sum x) (pair_bound hx ⟨le_rfl,by norm_num⟩)

lemma pair_eq (hx : x ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (s : ℝ) :
    pairTerm x s m = 1 / ((m:ℂ) + x)^(s:ℂ) - 1 / ((m:ℂ)+1-x)^(s:ℂ) := by
  have hp : 0 ≤ (m:ℝ)+x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
  have hq : 0 ≤ (m:ℝ)+1-x := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) m]
  rw [pairTerm, Real.rpow_neg hp, Real.rpow_neg hq, Complex.ofReal_sub, Complex.ofReal_inv,
    Complex.ofReal_inv, Complex.ofReal_cpow hp, Complex.ofReal_cpow hq]
  push_cast
  simp only [one_div]

theorem odd_limit (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∑' m, pairTerm x 1 m = 2 * hurwitzZetaOdd (x : UnitAddCircle) 1 := by
  have h : Tendsto (fun s : ℝ => ∑' m, pairTerm x s m) (𝓝[>] 1)
      (𝓝 (∑' m, pairTerm x 1 m)) := by
    refine tendsto_tsum_of_dominated_convergence (majorant_sum x) ?_ ?_
    · intro m
      apply tendsto_nhdsWithin_of_tendsto_nhds
      suffices ContinuousAt (fun s => pairTerm x s m) (1:ℝ) from this.tendsto
      have ha : (m:ℝ)+x ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have hb : (m:ℝ)+1-x ≠ 0 := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) m]
      exact Complex.continuous_ofReal.continuousAt.comp
        (((Real.continuousAt_const_rpow ha).comp continuousAt_id.neg).sub
          ((Real.continuousAt_const_rpow hb).comp continuousAt_id.neg))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1:ℝ) < 2)] with s hs
      exact pair_bound hx ⟨hs.1.le,hs.2.le⟩
  have cont : Continuous (fun s : ℝ => 2 * hurwitzZetaOdd (x : UnitAddCircle) s) :=
    continuous_const.mul ((differentiable_hurwitzZetaOdd _).continuous.comp
      Complex.continuous_ofReal)
  have lim := cont.continuousAt (x := 1) |>.continuousWithinAt (s := Set.Ioi 1)
  rw [ContinuousWithinAt, Complex.ofReal_one] at lim
  apply tendsto_nhds_unique h
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have high := hasSum_nat_hurwitzZetaOdd_of_mem_Icc
    (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
    (show 1 < (s:ℂ).re by simpa using (show 1 < s from hs))
  exact ((high.mul_left 2).congr_fun (g := pairTerm x s) (fun m => by
    rw [pair_eq hx]
    ring)).tsum_eq.symm

end CotangentPath
end

section
open Complex Filter Topology HurwitzZeta Finset
namespace CotangentPath
variable {x : ℝ}

noncomputable def reciprocal (x : ℝ) (m : ℕ) : ℂ :=
  1 / ((m:ℂ)+x) - 1 / ((m:ℂ)+1-x)

noncomputable def cotValue (x : ℝ) : ℂ :=
  (Real.pi:ℂ) * Complex.cot (Real.pi * (x:ℂ))

lemma at_one (x : ℝ) : pairTerm x 1 = reciprocal x := by
  funext m
  rw [pairTerm, Real.rpow_neg_one, Real.rpow_neg_one, reciprocal]
  push_cast
  simp only [one_div]

lemma summable_reciprocal (hx : x ∈ Set.Icc (0:ℝ) 1) : Summable (reciprocal x) := by
  rw [← at_one]
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [pairTerm, Complex.norm_real]
  exact difference_bound hx ⟨le_rfl,by norm_num⟩ (by exact_mod_cast hm)

lemma interior_not_int (hx : x ∈ Set.Ioo (0:ℝ) 1) : (x:ℂ) ∈ integerComplement := by
  rw [mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have ne : (n:ℝ) = x := by exact_mod_cast congrArg Complex.re hn
  have lo : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by rw [ne]; exact hx.1)
  have hi : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by rw [ne]; exact hx.2)
  omega

lemma end_limit (x : ℝ) :
    Tendsto (fun m : ℕ => (1:ℂ) / ((m:ℂ)+x)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop)
  have e := (Complex.continuous_ofReal.tendsto _).comp h
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_zero, one_div] using e

lemma cot_tail (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (cotTerm x) (cotValue x - 1 / (x:ℂ)) := by
  rcases hx.1.eq_or_lt with e | lo
  · subst x
    simp only [cotValue, ofReal_zero, mul_zero, div_zero, sub_zero, Complex.cot, cos_zero,
      sin_zero]
    refine hasSum_zero.congr_fun (fun m => ?_)
    simp only [cotTerm, zero_sub, zero_add, div_neg, neg_add_cancel]
  have hz := interior_not_int ⟨lo,hx.2⟩
  rw [cotValue, cot_series_rep' hz]
  exact (summable_cotTerm hz).hasSum

theorem reciprocal_sum (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (reciprocal x) (cotValue x) := by
  have sum := summable_reciprocal ⟨hx.1,hx.2.le⟩
  apply (sum.hasSum_iff_tendsto_nat).mpr
  let f : ℕ → ℂ := fun n => 1 / ((n:ℂ)+x)
  have lim : Tendsto (fun n => f 0 - f n) atTop (𝓝 (f 0 - 0)) :=
    tendsto_const_nhds.sub (end_limit x)
  have val : cotValue x = cotValue x - 1/(x:ℂ) + (f 0 - 0) := by simp [f]
  rw [val]
  refine ((cot_tail hx).tendsto_sum_nat.add lim).congr (fun n => ?_)
  rw [← sum_range_sub' f n, ← sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  have sign : 1 / ((x:ℂ) - (m+1)) = -(1 / ((m:ℂ)+1-x)) := by
    rw [← div_neg, neg_sub]
  unfold cotTerm reciprocal f
  rw [sign, Nat.cast_add, Nat.cast_one, add_comm (x:ℂ) (m+1)]
  ring

theorem cot_odd (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    cotValue x = 2 * hurwitzZetaOdd (x : UnitAddCircle) 1 := by
  rw [← odd_limit hx, at_one]
  exact (reciprocal_sum ⟨hx.1.le,hx.2⟩).tsum_eq.symm

end CotangentPath
end

section
open Finset
namespace CotangentPath

def large (x : ℚ) : Prop := x = 0 ∨ 1 < |x|

def pulse (l : ℕ) (a : ℕ → ℚ) : Prop :=
  (∀ i < l, large (a i)) ∧
  ∀ i < l, ∀ j < l, a i ≠ 0 → a j ≠ 0 → i = j

lemma fixed {x a : ℚ} (ha : large a) (h : x = a*x) : x = 0 := by
  by_contra ne
  have e : a = 1 := mul_right_cancel₀ ne (h.symm.trans (one_mul x).symm)
  rcases ha with z | t
  · rw [z] at e
    exact zero_ne_one e
  · rw [e, abs_one] at t
    exact (lt_irrefl 1) t

lemma large.mul {a b : ℚ} (ha : large a) (hb : large b) : large (a*b) := by
  rcases ha with h | h
  · exact Or.inl (by rw [h, zero_mul])
  rcases hb with k | k
  · exact Or.inl (by rw [k, mul_zero])
  right
  rw [abs_mul]
  exact one_lt_mul_of_lt_of_le h k.le

theorem columns {x y a b c d : ℚ}
    (ha : large a) (hb : large b) (hc : large c) (hd : large d)
    (col₁ : a = 0 ∨ c = 0) (col₂ : b = 0 ∨ d = 0)
    (top : x = a*x+b*y) (bottom : y = c*x+d*y) : x = 0 ∧ y = 0 := by
  rcases col₁ with e | e
  · rw [e, zero_mul, zero_add] at top
    rcases col₂ with t | t
    · rw [t, zero_mul] at top
      rw [top, mul_zero, zero_add] at bottom
      exact ⟨top, fixed hd bottom⟩
    rw [t, zero_mul, add_zero] at bottom
    have h := fixed (hb.mul hc) (x := x) (by calc
      x = b*y := top
      _ = b*(c*x) := by rw [← bottom]
      _ = b*c*x := (mul_assoc _ _ _).symm)
    exact ⟨h, by rw [bottom, h, mul_zero]⟩
  rw [e, zero_mul, zero_add] at bottom
  have h := fixed hd bottom
  rw [h, mul_zero, add_zero] at top
  exact ⟨fixed ha top, h⟩

lemma split {l k : ℕ} {a : ℕ → ℚ} (ha : pulse l a) (hk : k ≤ l) :
    large (∑ i ∈ range k, a i) ∧ large (-(∑ i ∈ Ico k l, a i)) ∧
    ((∑ i ∈ range k, a i) = 0 ∨ -(∑ i ∈ Ico k l, a i) = 0) := by
  have neg {x : ℚ} (h : large x) : large (-x) := by simpa [large] using h
  by_cases nonempty : ∃ i < l, a i ≠ 0
  · obtain ⟨i, hi, ne⟩ := nonempty
    have unique (j : ℕ) (hj : j < l) (d : j ≠ i) : a j = 0 := by
      by_contra h
      exact d (ha.2 j hj i hi h ne)
    by_cases left : i < k
    · have z : ∑ j ∈ Ico k l, a j = 0 := by
        apply sum_eq_zero
        intro j hj
        obtain ⟨u, v⟩ := mem_Ico.mp hj
        exact unique j v (by omega)
      rw [sum_eq_single_of_mem i (mem_range.mpr left)
        (fun j hj => unique j (lt_of_lt_of_le (mem_range.mp hj) hk)), z, neg_zero]
      exact ⟨ha.1 i hi, Or.inl rfl, Or.inr rfl⟩
    have z : ∑ j ∈ range k, a j = 0 := by
      apply sum_eq_zero
      intro j hj
      have h := mem_range.mp hj
      exact unique j (by omega) (by omega)
    rw [sum_eq_single_of_mem i (mem_Ico.mpr ⟨le_of_not_gt left, hi⟩)
      (fun j hj => unique j (mem_Ico.mp hj).2), z]
    exact ⟨Or.inl rfl, neg (ha.1 i hi), Or.inl rfl⟩
  have e (i : ℕ) (hi : i < l) : a i = 0 := by
    by_contra h
    exact nonempty ⟨i, hi, h⟩
  have t : ∑ i ∈ range k, a i = 0 :=
    sum_eq_zero fun i hi => e _ (lt_of_lt_of_le (mem_range.mp hi) hk)
  have u : ∑ i ∈ Ico k l, a i = 0 :=
    sum_eq_zero fun i hi => e _ (mem_Ico.mp hi).2
  rw [t, u, neg_zero]
  exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

theorem vanish {l k : ℕ} (u a b : ℕ → ℚ) (hk : k ≤ l) (hz : u k = 0)
    (ha : pulse l a) (hb : pulse l b)
    (diff : ∀ i < l, u i - u (i+1) = a i*u 0 + b i*u l) :
    ∀ i ≤ l, u i = 0 := by
  have partSum (m : ℕ) (hm : m ≤ l) :
      u 0 - u m = (∑ i ∈ range m, a i)*u 0 + (∑ i ∈ range m, b i)*u l := by
    rw [← sum_range_sub' u m, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => diff _ (lt_of_lt_of_le (mem_range.mp hi) hm)
  have x := partSum k hk
  rw [hz, sub_zero] at x
  have y : u l = (-(∑ i ∈ Ico k l, a i))*u 0 + (-(∑ i ∈ Ico k l, b i))*u l := by
    rw [sum_Ico_eq_sub a hk, sum_Ico_eq_sub b hk]
    linarith only [partSum l le_rfl, x]
  obtain ⟨ta, ua, ca⟩ := split ha hk
  obtain ⟨tb, ub, cb⟩ := split hb hk
  obtain ⟨h, g⟩ := columns ta tb ua ub ca cb x y
  intro i hi
  have e := partSum i hi
  rw [h, g, mul_zero, mul_zero] at e
  linarith

end CotangentPath
end

section
namespace CotangentPath

abbrev Residue (l : ℕ) := ZMod (2*l+1)

variable {l : ℕ}

def tag (l a : ℕ) : Residue l := ↑(2*a+1 : ℕ)

def node (q : Residue l) (i : ℕ) : Residue l := tag l i * q

def mark (σ : ℚ) (v x : Residue l) : ℚ :=
  (if x = v then 1 else 0) + (if -x = v then σ else 0)

lemma two_unit (l : ℕ) : IsUnit (2 : Residue l) := by
  have e : (2 : ℕ).Coprime (2*l+1) := Nat.coprime_two_left.mpr ⟨l, by omega⟩
  simpa using (ZMod.isUnit_iff_coprime 2 (2*l+1)).mpr e

@[simp] lemma first (q : Residue l) : node q 0 = q := by simp [node, tag]
@[simp] lemma last (q : Residue l) : node q l = 0 := by
  unfold node tag
  rw [ZMod.natCast_self, zero_mul]

lemma next (q : Residue l) (i : ℕ) : node q (i+1) = node q i + 2*q := by
  unfold node tag
  push_cast
  ring

lemma val_tag {i : ℕ} (hi : i < l) : (tag l i).val = 2*i+1 :=
  ZMod.val_natCast_of_lt (by omega)

lemma tag_ne {i : ℕ} (hi : i < l) : tag l i ≠ 0 := by
  intro e
  have h := val_tag hi
  rw [e, ZMod.val_zero] at h
  omega

lemma node_ne {q : Residue l} (unit : IsUnit q) {i : ℕ} (hi : i < l) :
    node q i ≠ 0 := by
  intro e
  exact tag_ne hi (unit.mul_right_cancel (e.trans (zero_mul q).symm))

lemma node_inj {q : Residue l} (unit : IsUnit q) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e : node q i = node q j) : i = j := by
  have h : tag l i = tag l j := unit.mul_right_cancel e
  have k := congrArg ZMod.val h
  rw [val_tag hi, val_tag hj] at k
  omega

lemma node_anti {q : Residue l} (unit : IsUnit q) {i j : ℕ} (hi : i < l) (hj : j < l) :
    node q i ≠ -node q j := by
  intro e
  unfold node at e
  rw [← neg_mul] at e
  have h : tag l i = -tag l j := unit.mul_right_cancel e
  have k := congrArg ZMod.val h
  let _ : NeZero (tag l j) := ⟨tag_ne hj⟩
  rw [val_tag hi, ZMod.val_neg_of_ne_zero, val_tag hj] at k
  omega

lemma cover {q : Residue l} (unit : IsUnit q) (y : Residue l) :
    ∃ i ≤ l, node q i = y ∨ node q i = 2*q-y := by
  obtain ⟨a, inv⟩ := ((two_unit l).mul unit).exists_right_inv
  let z := a*(y-q)
  have root : 2*q*z = y-q := by
    rw [show z = a*(y-q) by rfl, ← mul_assoc, inv, one_mul]
  have linear (i : ℕ) : node q i = q + 2*q*(i : Residue l) := by
    unfold node tag
    push_cast
    ring
  by_cases small : z.val ≤ l
  · refine ⟨z.val, small, Or.inl ?_⟩
    rw [linear, ZMod.natCast_zmod_val, root, add_sub_cancel]
  have nz : z ≠ 0 := fun h => small (by rw [h, ZMod.val_zero]; omega)
  let _ : NeZero z := ⟨nz⟩
  have bound : (-z).val ≤ l := by rw [ZMod.val_neg_of_ne_zero]; omega
  refine ⟨(-z).val, bound, Or.inr ?_⟩
  rw [linear, ZMod.natCast_zmod_val, mul_neg, root]
  ring

lemma pulse_mark {q : Residue l} (unit : IsUnit q) (v : Residue l)
    {σ c : ℚ} (sign : |σ| = 1) (hc : 1 < |c|) :
    pulse l (fun i => c*mark σ v (node q i)) := by
  constructor
  · intro i hi
    have ne := node_anti unit hi hi
    by_cases hit : node q i = v
    · have miss : -node q i ≠ v := fun eq => ne (hit.trans eq.symm)
      right
      simpa only [mark, ite_eq_left hit, ite_eq_right miss, add_zero, mul_one] using hc
    by_cases neg : -node q i = v
    · right
      simpa only [mark, ite_eq_right hit, ite_eq_left neg, zero_add, abs_mul, sign, mul_one] using hc
    left
    simp [mark, hit, neg]
  have hit (i : ℕ) (h : c*mark σ v (node q i) ≠ 0) : node q i = v ∨ -node q i = v := by
    by_contra! no
    exact h (by simp [mark, no.1, no.2])
  intro i hi j hj a b
  rcases hit i a with x | x <;> rcases hit j b with y | y
  · exact node_inj unit hi hj (x.trans y.symm)
  · exact (node_anti unit hi hj (x.trans y.symm)).elim
  · exact (node_anti unit hj hi (y.trans x.symm)).elim
  · exact node_inj unit hi hj (neg_injective (x.trans y.symm))

theorem cycle {q : Residue l} (unit : IsUnit q)
    (U : Residue l → ℚ) {σ A B : ℚ} (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B) (v : Residue l)
    (empty₁ : U (q+1) = 0) (empty₂ : U (q-1) = 0)
    (reflect : ∀ x, x ≠ q → U (2*q-x) = -σ * U x)
    (relation : ∀ x ≠ 0, U x + σ * U (-x) =
      B * U q * mark σ 1 x - A * U 0 * mark σ v x) :
    ∀ x, U x = 0 := by
  obtain ⟨k, hk, blank⟩ := cover unit (q+1)
  have zero : U (node q k) = 0 := by
    rcases blank with e | e
    · rw [e, empty₁]
    rw [e, show 2*q-(q+1) = q-1 by ring, empty₂]
  have a := pulse_mark unit 1 sign (c := B) (by rw [abs_of_pos (by linarith)]; exact hb)
  have b := pulse_mark unit v sign (c := -A) (by rw [abs_neg, abs_of_pos (by linarith)]; exact ha)
  have all : ∀ i ≤ l, U (node q i) = 0 := by
    apply vanish (fun j => U (node q j)) _ _ hk zero a b
    intro i hi
    have ne : -node q i ≠ q := by
      intro h
      apply node_anti unit (show 0 < l by omega) hi
      rw [first, h]
    have step := reflect _ ne
    rw [sub_neg_eq_add, add_comm, ← next] at step
    have data := relation _ (node_ne unit hi)
    rw [first, last, step]
    linarith only [data]
  intro x
  obtain ⟨i, hi, meet⟩ := cover unit x
  rcases meet with h | h
  · rw [← h]
    exact all i hi
  by_cases eq : x = q
  · rw [eq, ← first q]
    simpa using all 0 (Nat.zero_le _)
  have e := all i hi
  rw [h, reflect x eq] at e
  have nz : -σ ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, abs_zero] at sign; exact zero_ne_one sign)
  exact (mul_eq_zero.mp e).resolve_left nz

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m a b : ℕ} {F : ℕ → ℚ} {σ A : ℚ}

def band (l m : ℕ) := Ico (m+1-l) (m+l)

def read (l m : ℕ) (F : ℕ → ℚ) (x : Residue l) : ℚ :=
  ∑ j ∈ band l m, if x = tag l j then F j else 0

def jump (l a : ℕ) := (2*l+1)*a+l

def localLaw (l m : ℕ) (F : ℕ → ℚ) (σ A : ℚ) : Prop :=
  ∀ a < m, F a + σ * F (2*m-a) = A * F (jump l a)

lemma short_inj {l m a b : ℕ} (ha : m-l ≤ a) (ha' : a ≤ m+l) (hb : m-l ≤ b)
    (hb' : b ≤ m+l) (e : tag l a = tag l b) : a = b := by
  unfold tag at e
  push_cast at e
  have h := (two_unit l).mul_left_cancel (add_right_cancel e)
  have k : a ≡ b [MOD 2*l+1] := (ZMod.natCast_eq_natCast_iff ..).mp h
  rcases le_total a b with t | t
  · have dv := (Nat.modEq_iff_dvd' t).mp k
    by_cases eq : a = b
    · exact eq
    have := Nat.le_of_dvd (show 0 < b-a by omega) dv
    omega
  have dv := (Nat.modEq_iff_dvd' t).mp k.symm
  by_cases eq : a = b
  · exact eq
  have := Nat.le_of_dvd (show 0 < a-b by omega) dv
  omega

lemma at_tag (F : ℕ → ℚ) (ha : a ∈ band l m) :
    read l m F (tag l a) = F a := by
  unfold read
  rw [sum_eq_single_of_mem a ha]
  · simp
  intro b hb ne
  obtain ⟨z, t⟩ := mem_Ico.mp ha
  obtain ⟨u, v⟩ := mem_Ico.mp hb
  exact ite_eq_right fun e => ne (short_inj (m := m) (by omega) (by omega)
    (by omega) (by omega) e.symm)

lemma empty_at (hl : 0 < l) (hm : l < m) (F : ℕ → ℚ)
    (ha : a = m-l ∨ a = m+l) : read l m F (tag l a) = 0 := by
  unfold read
  refine sum_eq_zero ?_
  intro b hb
  obtain ⟨u, v⟩ := mem_Ico.mp hb
  apply ite_eq_right
  intro e
  have := short_inj (m := m) (by omega) (by omega) (by omega) (by omega) e
  omega

lemma blanks (hl : 0 < l) (hm : l < m) (F : ℕ → ℚ) :
    read l m F (tag l m + 1) = 0 ∧ read l m F (tag l m - 1) = 0 := by
  have mod : 2*(l : Residue l)+1 = 0 := by
    have e := ZMod.natCast_self (2*l+1)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
    exact e
  have e : tag l m + 1 = tag l (m-l) := by
    unfold tag
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm.le]
    push_cast
    calc
      _ = 2*(m : Residue l) + (2*l+1) - 2*l + 1 := by ring
      _ = _ := by rw [mod]; ring
  have g : tag l m - 1 = tag l (m+l) := by
    unfold tag
    push_cast
    calc
      _ = 2*(m : Residue l) + 0 := by ring
      _ = _ := by rw [← mod]; ring
  rw [e, g]
  exact ⟨empty_at hl hm F (Or.inl rfl), empty_at hl hm F (Or.inr rfl)⟩

lemma below (hm : l < m) (hl : 0 < l) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) : F a = A * F (jump l a) := by
  have e := law a (by omega)
  rw [outside (2*m-a) (by omega), mul_zero, add_zero] at e
  exact e

lemma mirrored (hl : 0 < l) (hm : l < m) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (ha : a ∈ band l m) (ne : a ≠ m) : F (2*m-a) = -σ * F a := by
  obtain ⟨lo, hi⟩ := mem_Ico.mp ha
  have mid (b : ℕ) (h₁ : m+1-l ≤ b) (h₂ : b < m) :
      F b + σ * F (2*m-b) = 0 := by
    have bound : m+l ≤ jump l b := by
      unfold jump
      have t : l ≤ 2*l*b := by nlinarith [show 1 ≤ b by omega]
      nlinarith [show m+1 ≤ b+l by omega]
    rw [law _ h₂, outside _ bound, mul_zero]
  rcases lt_or_gt_of_ne ne with h | h
  · have e := mid _ lo h
    have sq : σ^2 = 1 := by rw [← sq_abs, sign]; norm_num
    calc
      _ = σ^2 * F (2*m-a) := by rw [sq, one_mul]
      _ = -σ * F a := by rw [eq_neg_of_add_eq_zero_left e]; ring
  have e := mid (2*m-a) (by omega) (by omega)
  rw [show 2*m-(2*m-a) = a by omega] at e
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left e

lemma read_reflect (hl : 0 < l) (hm : l < m) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (x : Residue l) (ne : x ≠ tag l m) :
    read l m F (2*tag l m-x) = -σ * read l m F x := by
  have close (b : ℕ) (hb : b ∈ band l m) : 2*m-b ∈ band l m := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have inv (b : ℕ) (hb : b ∈ band l m) : 2*m-(2*m-b) = b := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    omega
  unfold read
  rw [mul_sum]
  refine (sum_bij' (fun b _ => 2*m-b) (fun b _ => 2*m-b) close close inv inv ?_).symm
  intro b hb
  have bound : b ≤ 2*m := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    omega
  have eq : tag l (2*m-b) = 2*tag l m - tag l b := by
    unfold tag
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub bound]
    push_cast
    ring
  simp only [eq, sub_right_inj]
  by_cases e : x = tag l b
  · rw [ite_eq_left e, ite_eq_left e]
    exact (mirrored hl hm sign outside law hb (fun t => ne (t ▸ e))).symm
  simp [e]

lemma middle_sum (l m : ℕ) (F : ℕ → ℚ) (σ : ℚ) (x : Residue l) :
    ∑ j ∈ band l m, F j * mark σ (tag l j) x = read l m F x + σ * read l m F (-x) := by
  unfold read
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold mark
  split_ifs <;> ring

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m a b : ℕ} {F : ℕ → ℚ} {σ A : ℚ}

lemma reach {a : ℕ} (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) (ne : F a ≠ 0) :
    ∃ j ∈ band l m, tag l j = 0 ∧ ∃ k : ℕ, k ≠ 0 ∧
      2*j+1 = (2*l+1)^k*(2*a+1) ∧ F a = A^k * F j := by
  let b := jump l a
  have inc : a < b := by
    unfold b jump
    nlinarith
  have step : 2*b+1 = (2*l+1)*(2*a+1) := by unfold b jump; ring
  have val : F a = A * F b := below hm hl outside law ha
  have live : F b ≠ 0 := fun z => ne (by rw [val, z, mul_zero])
  have limit : b < m+l := lt_of_not_ge (fun h => live (outside _ h))
  by_cases early : b < m+1-l
  · obtain ⟨j, hj, hit, k, _, pos, data⟩ := reach hl hm outside law early live
    refine ⟨j, hj, hit, k+1, by omega, ?_, ?_⟩
    · rw [pos, step, pow_succ, mul_assoc]
    rw [val, data, pow_succ', mul_assoc]
  refine ⟨b, mem_Ico.mpr ⟨le_of_not_gt early, limit⟩, ?_, 1, one_ne_zero, ?_, ?_⟩
  · exact (ZMod.natCast_eq_zero_iff ..).mpr ⟨2*a+1, step⟩
  · rw [pow_one, step]
  rw [pow_one, val]
termination_by m+1-l-a
decreasing_by omega

lemma power_index {k r : ℕ} (ha : tag l a ≠ 0)
    (same : (2*l+1)^k*(2*a+1) = (2*l+1)^r*(2*b+1)) : r ≤ k := by
  by_contra! h
  obtain ⟨u, t⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ r by omega)
  rw [t, pow_add, pow_succ, mul_assoc ((2*l+1)^k), mul_assoc] at same
  have e := Nat.eq_of_mul_eq_mul_left (show 0 < (2*l+1)^k by positivity) same
  rw [mul_assoc] at e
  exact ha ((ZMod.natCast_eq_zero_iff ..).mpr ⟨_, e⟩)

lemma unique_tail (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (ha : a < m+1-l) (hb : b < m+1-l)
    (na : F a ≠ 0) (nb : F b ≠ 0) (ua : tag l a ≠ 0) (ub : tag l b ≠ 0) :
    a = b := by
  obtain ⟨i, hi, ti, k, _, si, _⟩ := reach hl hm outside law ha na
  obtain ⟨j, hj, tj, r, _, sj, _⟩ := reach hl hm outside law hb nb
  obtain ⟨ia, ib⟩ := mem_Ico.mp hi
  obtain ⟨ja, jb⟩ := mem_Ico.mp hj
  have eq : i = j := short_inj (m := m) (by omega) (by omega) (by omega) (by omega)
    (ti.trans tj.symm)
  subst j
  have e := si.symm.trans sj
  have s := le_antisymm (power_index ua e) (power_index ub e.symm)
  subst r
  have := Nat.eq_of_mul_eq_mul_left (show 0 < (2*l+1)^k by positivity) e
  omega

lemma missed (l : ℕ) (σ : ℚ) (x : Residue l) (ne : x ≠ 0) :
    mark σ 0 x = 0 := by simp [mark, ne]

theorem tail (hl : 0 < l) (hm : l < m) (outside : ∀ a ≥ m+l, F a = 0)
    (law : localLaw l m F σ A) (big : 1 < A) :
    ∃ c : ℚ, 1 < c ∧ ∃ v : Residue l, ∀ x ≠ 0,
      ∑ j ∈ range (m+1-l), F j * mark σ (tag l j) x =
        c * read l m F 0 * mark σ v x := by
  by_cases seen : ∃ a < m+1-l, F a ≠ 0 ∧ tag l a ≠ 0
  · obtain ⟨a, ha, na, ua⟩ := seen
    obtain ⟨j, hj, eq, k, pos, _, data⟩ := reach hl hm outside law ha na
    refine ⟨A^k, one_lt_pow₀ big pos, tag l a, ?_⟩
    intro x ne
    rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · have h := at_tag F hj
      rw [eq] at h
      rw [h, data]
    intro b hb different
    by_cases nb : F b = 0
    · rw [nb, zero_mul]
    by_cases ub : tag l b = 0
    · rw [ub, missed l σ x ne, mul_zero]
    exact (different (unique_tail hl hm outside law (mem_range.mp hb) ha nb na ub ua)).elim
  refine ⟨A, big, 0, ?_⟩
  intro x ne
  rw [missed l σ x ne, mul_zero]
  refine sum_eq_zero ?_
  intro b hb
  by_cases nb : F b = 0
  · rw [nb, zero_mul]
  by_cases ub : tag l b = 0
  · rw [ub, missed l σ x ne, mul_zero]
  exact (seen ⟨b, mem_range.mp hb, nb, ub⟩).elim

theorem center_zero (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (outside : ∀ a ≥ m+l, F a = 0) (law : localLaw l m F σ A)
    (big : 1 < A) {B : ℚ} (wide : 1 < B)
    (folded : ∀ x : Residue l, x ≠ 0 →
      ∑ j ∈ range (m+l), F j * mark σ (tag l j) x =
        B * F m * mark σ 1 x) :
    F = 0 := by
  obtain ⟨c, hc, v, small⟩ := tail hl hm outside law big
  obtain ⟨e, g⟩ := blanks hl hm F
  have unit : IsUnit (tag l m) := (ZMod.isUnit_iff_coprime ..).mpr cop
  have mid : m ∈ band l m := mem_Ico.mpr ⟨by omega, by omega⟩
  have total : ∀ x, read l m F x = 0 := by
    refine cycle unit (read l m F) sign hc wide v e g (read_reflect hl hm sign outside law) ?_
    intro x ne
    have h := folded x ne
    rw [← sum_range_add_sum_Ico _ (show m+1-l ≤ m+l by omega),
      small x ne, ← show band l m = Ico (m+1-l) (m+l) from rfl, middle_sum] at h
    rw [at_tag F mid]
    linarith only [h]
  have zero (j : ℕ) (hj : j ∈ band l m) : F j = 0 := (at_tag F hj).symm.trans (total _)
  funext a
  change F a = 0
  by_cases endpt : m+l ≤ a
  · exact outside a endpt
  by_cases early : a < m+1-l
  · by_contra nz
    obtain ⟨j, hj, _, k, _, _, data⟩ := reach hl hm outside law early nz
    exact nz (by rw [data, zero j hj, mul_zero])
  exact zero a (mem_Ico.mpr ⟨by omega, by omega⟩)

end CotangentPath
end

section
open Finset
namespace CotangentPath

def law (p q : ℕ) (A : ℚ) (T : ℕ → ℚ) : Prop :=
  ∀ a < q, ∑ j ∈ range p, T (a+q*j) = A * T (p*a)

def reflect (n : ℕ) (σ : ℚ) (T : ℕ → ℚ) : Prop :=
  ∀ a, 0 < a → a < n → T (n-a) = σ * T a

def early (w : ℕ) (T : ℕ → ℚ) : Prop :=
  ∀ j, 0 < j → j ≤ w → T j = 0

def half (l m : ℕ) := 2*l*m+l+m

def centered (l m : ℕ) (T : ℕ → ℚ) (a : ℕ) : ℚ :=
  if a < half l m then T (half l m-a) else 0

variable {l m h : ℕ} {T : ℕ → ℚ} {σ A B : ℚ}

lemma half_eq (l m : ℕ) : (2*l+1)*(2*m+1) = 2*half l m+1 := by
  unfold half
  ring

lemma outside (small : early (2*l*m) T) : ∀ a ≥ m+l, centered l m T a = 0 := by
  intro a ha
  unfold centered half
  split
  · exact small _ (by omega) (by omega)
  rfl

lemma move (hl : 0 < l) (hm : l < m) (small : early (2*l*m) T)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (one : law (2*l+1) (2*m+1) A T) :
    localLaw l m (centered l m T) σ A := by
  have big : 2*m ≤ 2*l*m := by nlinarith
  simp only [reflect, half_eq, half] at symm
  intro a ha
  have e := one (m-a) (by omega)
  have step (j : ℕ) (hj : j ∈ range (2*l+1)) :
      T (m-a+(2*m+1)*j) =
      (if j = l then centered l m T a else 0) +
      (if j = l+1 then σ * centered l m T (2*m-a) else 0) := by
    have lim := mem_range.mp hj
    have pos : 0 < m-a+(2*m+1)*j := by omega
    have up := Nat.mul_le_mul_left (2*m+1) (show j ≤ 2*l by omega)
    have bound : m-a+(2*m+1)*j < 2*(2*l*m+l+m)+1 := by
      have cut := Nat.sub_add_cancel ha.le
      nlinarith
    by_cases first : j = l
    · subst j
      rw [ite_eq_left rfl, ite_eq_right (show l ≠ l+1 by omega), add_zero]
      unfold centered half
      rw [ite_eq_left (show a < 2*l*m+l+m by omega)]
      congr 1
      have eq : (2*m+1)*l = 2*l*m+l := by ring
      omega
    rw [ite_eq_right first, zero_add]
    by_cases second : j = l+1
    · subst j
      rw [ite_eq_left rfl]
      unfold centered half
      rw [ite_eq_left (show 2*m-a < 2*l*m+l+m by omega)]
      have eq : (2*m+1)*(l+1) = 2*l*m+l+2*m+1 := by ring
      have t := symm (2*l*m+l+m-(2*m-a)) (by omega) (by omega)
      rw [← t]
      congr 1
      omega
    rw [ite_eq_right second]
    by_cases lt : j < l
    · have k := Nat.mul_le_mul_left (2*m+1) (show j+1 ≤ l by omega)
      have eq : (2*m+1)*l = 2*l*m+l := by ring
      rw [Nat.mul_add, Nat.mul_one, eq] at k
      exact small _ pos (by omega)
    have k := Nat.mul_le_mul_left (2*m+1) (show l+2 ≤ j by omega)
    have eq : (2*m+1)*(l+2) = 2*l*m+l+4*m+2 := by ring
    rw [eq] at k
    have t := symm (2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) (by omega) (by omega)
    rw [show 2*(2*l*m+l+m)+1-(2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) =
          m-a+(2*m+1)*j by omega,
      small (2*(2*l*m+l+m)+1-(m-a+(2*m+1)*j)) (by omega) (by omega), mul_zero] at t
    exact t
  rw [sum_congr rfl step, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_range.mpr (show l < 2*l+1 by omega)),
    ite_eq_left (mem_range.mpr (show l+1 < 2*l+1 by omega))] at e
  rw [e]
  have eq : (2*l+1)*(m-a)+jump l a = half l m := by
    unfold jump half
    rw [← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel ha.le]
    ring
  have pos : 0 < (2*l+1)*(m-a) := Nat.mul_pos (by omega) (by omega)
  unfold centered
  rw [ite_eq_left (show jump l a < half l m by omega),
    show half l m-jump l a = (2*l+1)*(m-a) by omega]

lemma fiber (l q c : ℕ) (hc : c < 2*l+1) (T : ℕ → ℚ) :
    ∑ i ∈ range ((2*l+1)*q), (if (i : Residue l) = ↑c then T i else 0) =
      ∑ j ∈ range q, T (c+(2*l+1)*j) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun j _ => c+(2*l+1)*j) (fun i _ => i/(2*l+1)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := Nat.mul_le_mul_left (2*l+1) (show j+1 ≤ q from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one] at h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  · intro i hi
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp (mem_filter.mp hi).1))
  · intro j _
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  · intro i hi
    have eq := congrArg ZMod.val (mem_filter.mp hi).2
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hc] at eq
    exact eq ▸ Nat.mod_add_div i (2*l+1)
  · intros
    rfl

lemma sum_paired (f : ℕ → ℚ) (h : ℕ) (z : f 0 = 0) :
    ∑ j ∈ range (2*h+1), f j = ∑ a ∈ range h, (f (h-a) + f (h+1+a)) := by
  rw [sum_range_succ', z, add_zero, two_mul, sum_range_add,
    ← sum_range_reflect (fun j => f (j+1)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [show h-1-a+1 = h-a by omega, show h+a+1 = h+1+a by omega]

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {l m c : ℕ} {T : ℕ → ℚ} {σ A B : ℚ}

lemma cast_self (l : ℕ) : 2*(l : Residue l)+1 = 0 := by
  have e := ZMod.natCast_self (2*l+1)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
  exact e

lemma cast_inj {p a b : ℕ} (ha : a < p) (hb : b < p) (e : (a : ZMod p) = b) : a = b :=
  ((ZMod.natCast_eq_natCast_iff ..).mp e).eq_of_lt_of_lt ha hb

lemma right_side (hl : 0 < l) (hm : l < m) (hc : 0 < c) (hc' : c < 2*l+1)
    (small : early (2*l*m) T) (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (x : Residue l) (hx : x = -(2*c)) :
    T ((2*m+1)*c) = centered l m T m * mark σ 1 x := by
  have peak : m < half l m := by unfold half; omega
  have top : half l m - m = (2*m+1)*l := by
    unfold half
    rw [Nat.add_sub_cancel]
    ring
  have left : x = 1 ↔ c = l := by
    have t : -(2*(l : Residue l)) = 1 := by
      exact neg_eq_of_add_eq_zero_left ((add_comm ..).trans (cast_self l))
    rw [hx, ← t, neg_inj]
    exact ⟨fun e => cast_inj hc' (by omega) ((two_unit l).mul_left_cancel e),
      fun e => by rw [e]⟩
  have right : -x = 1 ↔ c = l+1 := by
    have t : 2*((l+1 : ℕ) : Residue l) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      calc
        _ = (2*(l : Residue l)+1)+1 := by ring
        _ = _ := by rw [cast_self, zero_add]
    rw [hx, neg_neg, ← t]
    exact ⟨fun e => cast_inj hc' (by omega) ((two_unit l).mul_left_cancel e),
      fun e => by rw [e]⟩
  unfold centered mark
  rw [ite_eq_left peak, top]
  simp only [left, right]
  by_cases t : c = l
  · subst c
    simp
  rw [ite_eq_right t, zero_add]
  by_cases u : c = l+1
  · subst c
    rw [ite_eq_left rfl, mul_comm _ σ]
    have h := symm ((2*m+1)*l) (by positivity) (by nlinarith)
    rw [← h, show (2*l+1)*(2*m+1)-(2*m+1)*l = (2*m+1)*(l+1) by
      apply Nat.sub_eq_of_eq_add; ring]
  rw [ite_eq_right u, mul_zero]
  have low (j : ℕ) (pos : 0 < j) (lt : j < l) : T ((2*m+1)*j) = 0 := by
    have e := Nat.mul_le_mul_left (2*m+1) (show j+1 ≤ l by omega)
    exact small _ (by positivity) (by nlinarith)
  by_cases lt : c < l
  · exact low _ hc lt
  have eq := symm ((2*m+1)*(2*l+1-c)) (Nat.mul_pos (by omega) (by omega))
    (by rw [mul_comm (2*l+1)]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  rw [low _ (by omega) (by omega), mul_zero] at eq
  rw [show (2*l+1)*(2*m+1)-(2*m+1)*(2*l+1-c) = (2*m+1)*c by
    rw [mul_comm (2*l+1), ← Nat.mul_sub, Nat.sub_sub_self hc'.le]] at eq
  exact eq

lemma pair_weight (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (x : Residue l) (a : ℕ) (ha : a < half l m) :
    (if x = -(2*((half l m-a : ℕ) : Residue l)) then T (half l m-a) else 0) +
    (if x = -(2*((half l m+1+a : ℕ) : Residue l)) then T (half l m+1+a) else 0) =
      centered l m T a * mark σ (tag l a) x := by
  have ht : 2*(half l m : Residue l)+1 = 0 := by
    have h : (((2*l+1)*(2*m+1) : ℕ) : Residue l) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [half_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    exact h
  have left : -(2*((half l m-a : ℕ) : Residue l)) = tag l a := by
    rw [Nat.cast_sub ha.le]
    unfold tag
    push_cast
    calc
      _ = 2*(a : Residue l)+1 - (2*half l m+1) := by ring
      _ = _ := by rw [ht, sub_zero]
  have right : -(2*((half l m+1+a : ℕ) : Residue l)) = -tag l a := by
    unfold tag
    push_cast
    calc
      _ = -(2*(a : Residue l)+1) - (2*half l m+1) := by ring
      _ = _ := by rw [ht, sub_zero]
  rw [reflect, half_eq] at symm
  have e := symm (half l m-a) (by omega) (by omega)
  rw [show 2*half l m+1-(half l m-a) = half l m+1+a by omega] at e
  rw [left, right, e]
  have t : x = -tag l a ↔ -x = tag l a := by rw [neg_eq_iff_eq_neg]
  simp only [t, centered, ite_eq_left ha, mark]
  split_ifs <;> ring

lemma second (hl : 0 < l) (hm : l < m) (small : early (2*l*m) T)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (two : law (2*m+1) (2*l+1) B T) (x : Residue l) (ne : x ≠ 0) :
    ∑ j ∈ range (m+l), centered l m T j * mark σ (tag l j) x =
      B * centered l m T m * mark σ 1 x := by
  obtain ⟨v, inv⟩ := (two_unit l).exists_right_inv
  let c := (-(v*x)).val
  have hc' : c < 2*l+1 := ZMod.val_lt _
  have hx : x = -(2*(c : Residue l)) := by
    unfold c
    rw [ZMod.natCast_zmod_val, mul_neg, neg_neg, ← mul_assoc, inv, one_mul]
  have hc : 0 < c := by
    by_contra! h
    have z : c = 0 := by omega
    exact ne (by simpa only [z, Nat.cast_zero, mul_zero, neg_zero] using hx)
  let f := fun j : ℕ => if x = -(2*(j : Residue l)) then T j else 0
  have e : ∑ i ∈ range ((2*l+1)*(2*m+1)), f i = B * T ((2*m+1)*c) := by
    rw [← two _ hc', ← fiber l (2*m+1) c hc' T]
    refine sum_congr rfl ?_
    intro i _
    have eq : x = -(2*(i : Residue l)) ↔ (i : Residue l) = ↑c := by
      rw [hx, neg_inj]
      exact ⟨fun h => ((two_unit l).mul_left_cancel h).symm, fun h => by rw [h]⟩
    simp only [f, eq]
  have z : f 0 = 0 := by simp [f, ne]
  rw [half_eq, sum_paired f _ z, right_side hl hm hc hc' small symm x hx, ← mul_assoc] at e
  rw [← e]
  symm
  have h := sum_congr (s₁ := range (half l m)) rfl
    (fun j hj => pair_weight symm x j (mem_range.mp hj))
  rw [show ∑ a ∈ range (half l m), (f (half l m-a) + f (half l m+1+a)) = _ from h]
  symm
  apply sum_subset (range_mono (show m+l ≤ half l m by unfold half; omega))
  intro j _ hj
  rw [outside small j (by simpa using hj), zero_mul]

theorem distribution (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B)
    (symm : reflect ((2*l+1)*(2*m+1)) σ T)
    (one : law (2*l+1) (2*m+1) A T) (two : law (2*m+1) (2*l+1) B T)
    (small : early (2*l*m) T) :
    ∀ j < (2*l+1)*(2*m+1), T j = 0 := by
  have e := center_zero hl hm cop sign (outside small) (move hl hm small symm one) ha hb
    (second hl hm small symm two)
  have low (i : ℕ) (hi : 0 < i) (up : i ≤ half l m) : T i = 0 := by
    have h : centered l m T (half l m-i) = 0 := by rw [e]; rfl
    rwa [centered, ite_eq_left (show half l m-i < half l m by omega), Nat.sub_sub_self up] at h
  have pos (j : ℕ) (hj : j < (2*l+1)*(2*m+1)) (live : 0 < j) : T j = 0 := by
    by_cases h : j ≤ half l m
    · exact low _ live h
    have t := half_eq l m
    have u := symm ((2*l+1)*(2*m+1)-j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj.le, low ((2*l+1)*(2*m+1)-j) (by omega) (by omega), mul_zero] at u
    exact u
  intro j hj
  by_cases nz : j = 0
  · subst j
    have h := one 0 (by omega)
    simp only [zero_add, mul_zero] at h
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero] at h
    · exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) h
    intro i hi ne
    apply pos
    · rw [mul_comm (2*l+1)]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  exact pos _ hj (by omega)

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {G : Type*} [AddCommGroup G] {p q d : ℕ} {F : ℕ → G}

def row (p d : ℕ) (F : ℕ → G) (x : ZMod p) : G :=
  ∑ j ∈ range d, if (j : ZMod p) = x then F j else 0

lemma narrow (hd : d ≤ p) (a : ℕ) (ha : a < p) (F : ℕ → G) :
    row p d F (↑a) = if a < d then F a else 0 := by
  have eq (j : ℕ) (hj : j ∈ range d) :
      (if (j : ZMod p) = ↑a then F j else 0) = if j = a then F j else 0 := by
    have e : (j : ZMod p) = ↑a ↔ j = a :=
      ⟨cast_inj (lt_of_lt_of_le (mem_range.mp hj) hd) ha, fun h => by rw [h]⟩
    simp only [e]
  unfold row
  rw [sum_congr rfl eq, sum_ite_eq']
  simp only [mem_range]

lemma shift_row (p a b : ℕ) (F : ℕ → G) (x : ZMod p) :
    row p (a+b) F x = row p a F x + row p b (fun j => F (a+j)) (x-↑a) := by
  unfold row
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  have h : ((a+j : ℕ) : ZMod p) = x ↔ (j : ZMod p) = x-↑a := by
    rw [Nat.cast_add, eq_sub_iff_add_eq, add_comm (j : ZMod p)]
  simp only [h]

lemma periodic_zero [NeZero p] {S : ZMod p → G} (cop : Nat.Coprime q p)
    (step : ∀ x, S x = S (x-↑q)) (z : S (↑(p-1 : ℕ)) = 0) (x : ZMod p) :
    S x = 0 := by
  obtain ⟨v, hv⟩ := ((ZMod.isUnit_iff_coprime q p).mpr cop).exists_right_inv
  have loop (i : ℕ) : S x = S (x-q*(i : ZMod p)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine ih.trans ?_
      rw [step (x-q*(i : ZMod p)), Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, ← sub_sub]
  have e := loop (v*(x-↑(p-1 : ℕ))).val
  rw [ZMod.natCast_zmod_val, ← mul_assoc, hv, one_mul, sub_sub_cancel] at e
  exact e.trans z

theorem two_rows (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (rp : ∀ x, row p (q+(p-1)) F x = 0)
    (rq : ∀ x, row q (q+(p-1)) F x = 0) :
    ∀ a < q+(p-1), F a = 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have rule (i : ℕ) (hi : i < q) : F i+(if i < p-1 then F (q+i) else 0) = 0 := by
    have e := rq i
    rw [shift_row, ZMod.natCast_self, sub_zero, narrow le_rfl _ hi,
      narrow (show p-1 ≤ q by omega) _ hi, ite_eq_left hi] at e
    exact e
  have stop (i : ℕ) (lo : p-1 ≤ i) (hi : i < q) : F i = 0 := by
    have e := rule i hi
    rwa [ite_eq_right (not_lt_of_ge lo), add_zero] at e
  have far (i : ℕ) (hi : i < p-1) : F (q+i) = -F i := by
    have e := rule i (by omega)
    rw [ite_eq_left hi] at e
    exact eq_neg_of_add_eq_zero_right e
  have head (x : ZMod p) : row p q F x = row p (p-1) F x := by
    unfold row
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi lo
    rw [stop i (by simpa using lo) (mem_range.mp hi)]
    simp
  have back (x : ZMod p) : row p (p-1) (fun j => F (q+j)) x = -row p (p-1) F x := by
    unfold row
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    simp only [far i (mem_range.mp hi)]
    split <;> simp
  have periodic (x : ZMod p) : row p (p-1) F x = row p (p-1) F (x-↑q) := by
    have e := rp x
    rw [shift_row, head, back, ← sub_eq_add_neg] at e
    exact sub_eq_zero.mp e
  have z : row p (p-1) F (↑(p-1 : ℕ)) = 0 := by
    rw [narrow (by omega) _ (by omega), ite_eq_right (lt_irrefl _)]
  have first (i : ℕ) (hi : i < p-1) : F i = 0 := by
    have e := periodic_zero cop periodic z (↑i)
    rwa [narrow (by omega) _ (by omega), ite_eq_left hi] at e
  intro i hi
  by_cases a : i < p-1
  · exact first i a
  by_cases b : i < q
  · exact stop i (by omega) b
  have h := far (i-q) (by omega)
  rw [Nat.add_sub_of_le (by omega : q ≤ i), first (i-q) (by omega), neg_zero] at h
  exact h

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {G : Type*} [AddCommGroup G] {T : ℕ → G} {p q h w r n : ℕ}

def holes (n k : ℕ) (T : ℕ → G) : Prop :=
  ∀ i < n, i < k ∨ n ≤ k+i → T i = 0

def nullSums (p q : ℕ) (T : ℕ → G) : Prop :=
  ∀ a < q, ∑ j ∈ range p, T (a+q*j) = 0

lemma straight (hp : 0 < p) (hr : r < h) (empty : nullSums q (h*p) T)
    (x : ZMod p) : row p (p*q) (fun j => T (r+h*j)) x = 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hx := x.val_lt
  have e := empty (r+h*x.val) (by
    have k := Nat.mul_le_mul_left h (show x.val+1 ≤ p from hx)
    rw [Nat.mul_add, Nat.mul_one] at k
    omega)
  unfold row
  rw [← sum_filter, ← e]
  symm
  refine sum_bij' (fun j _ => x.val+p*j) (fun i _ => i/p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have k := Nat.mul_le_mul_left p (show j+1 ≤ q from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one] at k
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro i hi
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp (mem_filter.mp hi).1))
  · intro j _
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]
  · intro i hi
    have eq := congrArg ZMod.val (mem_filter.mp hi).2
    rw [ZMod.val_natCast] at eq
    exact eq ▸ Nat.mod_add_div i p
  · intro j _
    congr 1
    ring

lemma trim {d : ℕ} (size : 2*w+d=n) (head : holes n w T)
    (sums : ∀ x, row p n T x = 0) (x : ZMod p) :
    row p d (fun j => T (w+j)) x = 0 := by
  have sub : Ico w (w+d) ⊆ range n := by
    intro j hj
    have k := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  let a := fun i : ℕ => if (i : ZMod p) = (w : ZMod p)+x then T i else 0
  have cut : ∑ i ∈ Ico w (w+d), a i = ∑ i ∈ range n, a i := by
    apply sum_subset sub
    intro i hi nog
    simp only [mem_Ico] at nog
    have z := head i (mem_range.mp hi) (by omega)
    simp [a, z]
  have z : ∑ i ∈ range n, a i = 0 := sums _
  rw [← cut, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at z
  unfold a at z
  simpa only [row, Nat.cast_add, add_right_inj] using z

theorem slice (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (head : holes (h*(p*q)) (h*w) T)
    (s : nullSums q (h*p) T) (t : nullSums p (h*q) T) :
    ∀ i < h*(p*q), T i = 0 := by
  have line (r : ℕ) (hr : r < h) (j : ℕ) (hj : j < p*q) : T (r+h*j) = 0 := by
    let f := fun i => T (r+h*i)
    have z : holes (p*q) w f := by
      intro i hi cond
      have k := Nat.mul_le_mul_left h (show i+1 ≤ p*q from hi)
      rw [Nat.mul_add, Nat.mul_one] at k
      apply head _ (by omega)
      rcases cond with e | e
      · left
        have g := Nat.mul_le_mul_left h (show i+1 ≤ w from e)
        rw [Nat.mul_add, Nat.mul_one] at g
        omega
      right
      have g := Nat.mul_le_mul_left h e
      rw [Nat.mul_add] at g
      omega
    have rows : ∀ x, row p (p*q) f x = 0 := straight hp hr s
    have cols : ∀ x, row q (p*q) f x = 0 := by
      rw [Nat.mul_comm p q]
      exact straight (by omega) hr t
    by_cases edge : j < w ∨ p*q ≤ w+j
    · exact z _ hj edge
    have eq := two_rows hp hq cop (trim size z rows) (trim size z cols) (j-w) (by omega)
    rw [Nat.add_sub_of_le (by omega : w ≤ j)] at eq
    exact eq
  intro i hi
  have ans := line (i % h) (Nat.mod_lt _ hh) (i/h) (Nat.div_lt_of_lt_mul hi)
  rwa [Nat.mod_add_div] at ans

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {p q n b k : ℕ} {T : ℕ → ℚ} {c : ℚ} {f : ℕ → ℤ}

def scaled (n : ℕ) (T : ℕ → ℚ) (c : ℚ) (f : ℕ → ℤ) : Prop :=
  ∀ i < n, c * T i = (f i : ℚ)

lemma clear (n : ℕ) (T : ℕ → ℚ) : ∃ c : ℚ, c ≠ 0 ∧ ∃ f, scaled n T c f := by
  let d := ∏ i ∈ range n, (T i).den
  have nonzero : d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (T i).den_nz
  refine ⟨↑d, by exact_mod_cast nonzero, fun i => ((d : ℚ)*T i).num, ?_⟩
  intro i hi
  obtain ⟨a, e⟩ := dvd_prod_of_mem (fun j => (T j).den) (mem_range.mpr hi)
  change d = (T i).den * a at e
  have eq : (d : ℚ) * T i = ((a*(T i).num : ℤ) : ℚ) := by
    rw [e, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  simp only [eq, Rat.num_intCast]

def drops (n b : ℕ) (T : ℕ → ℚ) : Prop :=
  ∀ (c : ℚ) (f : ℕ → ℤ), scaled n T c f → ∀ i < n, (f i : ZMod b) = 0

lemma smaller (big : 1 < b) (rule : drops n b T) (i : ℕ) (hi : i < n)
    {c : ℚ} {f : ℕ → ℤ} (hc : c ≠ 0) (scale : scaled n T c f) : T i = 0 := by
  by_contra ne
  have live : f i ≠ 0 := by
    intro e
    exact mul_ne_zero hc ne ((scale i hi).trans (by rw [e, Int.cast_zero]))
  have dv (j : ℕ) : ∃ a : ℤ, j < n → f j = ↑b*a := by
    by_cases h : j < n
    · obtain ⟨a, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (rule c f scale j h)
      exact ⟨a, fun _ => e⟩
    exact ⟨0, fun z => (h z).elim⟩
  choose g hg using dv
  have pos : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have sm : scaled n T (c/b) g := by
    intro j hj
    rw [div_mul_eq_mul_div, scale j hj, hg j hj, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ pos]
  have dec : (g i).natAbs < (f i).natAbs := by
    have z : g i ≠ 0 := fun h => live (by rw [hg i hi, h, mul_zero])
    rw [hg i hi, Int.natAbs_mul, Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right big (Int.natAbs_pos.mpr z)
  exact ne (smaller big rule i hi (div_ne_zero hc pos) sm)
termination_by (f i).natAbs
decreasing_by exact dec

theorem descend (big : 1 < b) (rule : drops n b T) :
    ∀ i < n, T i = 0 := by
  obtain ⟨c, hc, f, scale⟩ := clear n T
  exact fun i hi => smaller big rule i hi hc scale

lemma cast_sums {A : ℕ} (hp : 0 < p) (one : law p q (↑A) T) (scale : scaled (p*q) T c f)
    (rhs : ∀ i < q, (A : ZMod b) * (f (p*i) : ZMod b) = 0) :
    nullSums p q (fun j => (f j : ZMod b)) := by
  intro i hi
  have eq : ∑ j ∈ range p, f (i+q*j) = (A : ℤ) * f (p*i) := by
    have t : ((∑ j ∈ range p, f (i+q*j) : ℤ) : ℚ) = (((A : ℤ)*f (p*i) : ℤ) : ℚ) := by
      rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      have left : ∑ j ∈ range p, (f (i+q*j) : ℚ) = c * ∑ j ∈ range p, T (i+q*j) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro j hj
        have bound := Nat.mul_le_mul_left q (show j+1 ≤ p from mem_range.mp hj)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q p] at bound
        exact (scale _ (by omega)).symm
      rw [left, one i hi]
      rw [← scale (p*i) (Nat.mul_lt_mul_of_pos_left hi hp)]
      ring
    exact_mod_cast t
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, rhs i hi] using
    congrArg (fun z : ℤ => (z : ZMod b)) eq

lemma cast_holes (head : holes n k T) (scale : scaled n T c f) (b : ℕ) :
    holes n k (fun j => (f j : ZMod b)) := by
  intro i hi edge
  have t := scale i hi
  rw [head i hi edge, mul_zero] at t
  have e : f i = 0 := by exact_mod_cast t.symm
  simp only [e, Int.cast_zero]

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {p q h w k A B : ℕ} {σ : ℚ} {T : ℕ → ℚ}

lemma cast_null {d : ℕ} {f : ℕ → ℤ} {c : ℚ} (hp : 0 < p)
    (one : law p q (A : ℚ) T) (scale : scaled (p*q) T c f)
    (dv : d = A ∨ ∀ i < q, T (p*i) = 0) :
    nullSums p q (fun j => (f j : ZMod d)) := by
  refine cast_sums hp one scale ?_
  intro i hi
  rcases dv with e | e
  · subst d
    rw [ZMod.natCast_self, zero_mul]
  have r := scale (p*i) (Nat.mul_lt_mul_of_pos_left hi hp)
  rw [e _ hi, mul_zero] at r
  have t : f (p*i) = 0 := by exact_mod_cast r.symm
  rw [t, Int.cast_zero, mul_zero]

lemma lifted_zero (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (symm : reflect (h*(p*q)) σ T)
    (one : law p (h*q) (A : ℚ) T) (two : law q (h*p) (B : ℚ) T)
    (small : early (h*w) T)
    (zero : (∀ i < h*q, T (p*i) = 0) ∨ (∀ i < h*p, T (q*i) = 0)) :
    ∀ i < h*(p*q), T i = 0 := by
  have base : T 0 = 0 := by
    rcases zero with z | z
    · simpa using z 0 (Nat.mul_pos hh (by omega))
    simpa using z 0 (Nat.mul_pos hh hp)
  have edge : holes (h*(p*q)) (h*w) T := by
    intro i hi blank
    by_cases z : i = 0
    · rwa [z]
    rcases blank with lo | up
    · exact small _ (by omega) lo.le
    have e := symm (h*(p*q)-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, small (h*(p*q)-i) (by omega) (by omega), mul_zero] at e
    exact e
  have test (d : ℕ) (big : 1 < d)
      (dv₁ : d = A ∨ ∀ i < h*q, T (p*i) = 0)
      (dv₂ : d = B ∨ ∀ i < h*p, T (q*i) = 0) : ∀ i < h*(p*q), T i = 0 := by
    apply descend big
    intro c f scale
    have sc₁ : scaled (p*(h*q)) T c f := by rw [Nat.mul_left_comm]; exact scale
    have sc₂ : scaled (q*(h*p)) T c f := by rw [show q*(h*p) = h*(p*q) by ring]; exact scale
    exact slice hp hq cop hh size (cast_holes edge scale d)
      (cast_null (by omega) two sc₂ dv₂) (cast_null hp one sc₁ dv₁)
  rcases zero with z | z
  · exact test B hb (Or.inr z) (Or.inl rfl)
  exact test A ha (Or.inl rfl) (Or.inr z)

def good (p q w A B : ℕ) (σ : ℚ) (h : ℕ) : Prop :=
  ∀ (T : ℕ → ℚ), reflect (h*(p*q)) σ T →
    law p (h*q) (A : ℚ) T → law q (h*p) (B : ℚ) T → early (h*w) T →
    ∀ i < h*(p*q), T i = 0

lemma restrict_law {c : ℚ} (hk : 0 < k) (one : law p (k*h*q) c T) :
    law p (h*q) c (fun a => T (k*a)) := by
  intro a ha
  have out := one (k*a) (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ha hk)
  rw [Nat.mul_left_comm p k a] at out
  refine Eq.trans ?_ out
  apply sum_congr rfl
  intro j _
  change T (k*(a+h*q*j)) = _
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]

lemma lift_step (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (hh : 0 < h) (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (old : good p q w A B σ h) (which : k = p ∨ k = q) :
    good p q w A B σ (k*h) := by
  intro T symm one two small
  have hk : 0 < k := by omega
  have r : reflect (h*(p*q)) σ (fun a => T (k*a)) := by
    intro a lo hi
    have e := symm (k*a) (Nat.mul_pos hk lo)
      (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hi hk)
    rwa [Nat.mul_assoc, ← Nat.mul_sub] at e
  have s : early (h*w) (fun a => T (k*a)) := by
    intro a lo hi
    exact small _ (Nat.mul_pos hk lo) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hi)
  have z := old _ r (restrict_law hk one) (restrict_law hk two) s
  apply lifted_zero hp hq cop (Nat.mul_pos hk hh) size ha hb symm one two small
  rcases which with e | e
  · subst k
    left
    rwa [show p*h*q = h*(p*q) by ring]
  subst k
  right
  rwa [show q*h*p = h*(p*q) by ring]

theorem powers (hp : 0 < p) (hq : p ≤ q) (cop : Nat.Coprime q p)
    (size : 2*w+(q+(p-1)) = p*q)
    (ha : 1 < A) (hb : 1 < B)
    (base : good p q w A B σ 1) (u v : ℕ) :
    good p q w A B σ (p^u*q^v) := by
  have pos : 0 < q := by omega
  induction u with
  | zero =>
    rw [pow_zero, one_mul]
    induction v with
    | zero => rwa [pow_zero]
    | succ v ih =>
      rw [pow_succ']
      exact lift_step hp hq cop (by positivity) size ha hb ih (Or.inr rfl)
  | succ u ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact lift_step hp hq cop (by positivity) size ha hb ih (Or.inl rfl)

theorem odd_powers {l m : ℕ} (hl : 0 < l) (hm : l < m)
    (cop : Nat.Coprime (2*m+1) (2*l+1)) (sign : |σ| = 1)
    (ha : 1 < A) (hb : 1 < B) (u v : ℕ) :
    good (2*l+1) (2*m+1) (2*l*m) A B σ ((2*l+1)^u*(2*m+1)^v) := by
  refine powers (by omega) (by omega) cop ?_ ha hb ?_ u v
  · rw [Nat.add_sub_cancel]
    ring
  intro T
  simp only [one_mul]
  exact fun symm one two small =>
    distribution hl hm cop sign (by exact_mod_cast ha) (by exact_mod_cast hb) symm one two small

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {T : ℕ → ℚ} {p h w m : ℕ} {σ A B : ℚ}

lemma minimal (I : Finset ℕ) (big : 1 < A)
    (step : ∀ i ∈ I, T i ≠ 0 → ∃ j ∈ I, |T i| = A*|T j|) :
    ∀ i ∈ I, T i = 0 := by
  intro i hi
  by_contra z
  let s := I.filter (fun j => T j ≠ 0)
  obtain ⟨a, ha, least⟩ := exists_min_image s (fun j => |T j|) ⟨i, mem_filter.mpr ⟨hi, z⟩⟩
  obtain ⟨in_a, live⟩ := mem_filter.mp ha
  obtain ⟨b, hb, eq⟩ := step _ in_a live
  have nz : T b ≠ 0 := by
    intro e
    rw [e, abs_zero, mul_zero] at eq
    exact live (abs_eq_zero.mp eq)
  have t := least b (mem_filter.mpr ⟨hb, nz⟩)
  have bound := mul_lt_mul_of_pos_right big (abs_pos.mpr nz)
  rw [one_mul, ← eq] at bound
  exact (not_lt_of_ge t) bound

lemma two_base (hm : 0 < m) (sign : |σ| = 1) (ha : 1 < A) (hb : 1 < B)
    (symm : reflect (2*(2*m+1)) σ T)
    (one : law 2 (2*m+1) A T) (two : law (2*m+1) 2 B T)
    (small : early m T) :
    ∀ j < 2*(2*m+1), T j = 0 := by
  have pos : 0 < A := by linarith
  have low : ∀ j ∈ Ico 1 (2*m+1), T j = 0 := by
    refine minimal _ ha ?_
    intro i hi ne
    obtain ⟨lo, up⟩ := mem_Ico.mp hi
    have gt : m < i := lt_of_not_ge fun t => ne (small i (by omega) t)
    let a := 2*m+1-i
    have smallA : 0 < a ∧ a ≤ m := by unfold a; omega
    refine ⟨2*a, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have e := one a (by omega)
    rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, small a smallA.1 smallA.2,
      zero_add, show a+(2*m+1) = 2*(2*m+1)-i by unfold a; omega,
      symm _ (by omega) (by omega)] at e
    have t := congrArg abs e
    rwa [abs_mul, abs_mul, sign, abs_of_pos pos, one_mul] at t
  have good (i : ℕ) (hi : i < 2*(2*m+1)) (nz : i ≠ 0) (mid : i ≠ 2*m+1) :
      T i = 0 := by
    by_cases side : i < 2*m+1
    · exact low i (mem_Ico.mpr ⟨by omega, side⟩)
    have e := symm (2*(2*m+1)-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, low (2*(2*m+1)-i) (mem_Ico.mpr ⟨by omega, by omega⟩),
      mul_zero] at e
    exact e
  have scale : large B := Or.inr (by rw [abs_of_pos (by linarith : 0 < B)]; exact hb)
  have mid : T (2*m+1) = 0 := by
    have e := two 1 (by omega)
    rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)), mul_one,
      show 1+2*m = 2*m+1 by omega] at e
    · exact fixed scale e
    intro i hi ne
    have := mem_range.mp hi
    exact good _ (by omega) (by omega) (by omega)
  have zero : T 0 = 0 := by
    have e := two 0 (by omega)
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero, zero_add, mul_zero] at e
    · exact fixed scale e
    intro i hi ne
    have := mem_range.mp hi
    exact good _ (by omega) (by omega) (by omega)
  intro j hj
  by_cases z : j = 0
  · rwa [z]
  by_cases c : j = 2*m+1
  · rwa [c]
  exact good _ hj z c

theorem even_powers {a b : ℕ} (hm : 0 < m) (sign : |σ| = 1)
    (ha : 1 < a) (hb : 1 < b) (u v : ℕ) :
    good 2 (2*m+1) m a b σ (2^u*(2*m+1)^v) := by
  refine powers (by omega) (by omega) (Nat.coprime_two_right.mpr ⟨m, by omega⟩)
    (by omega) ha hb ?_ u v
  intro T
  simp only [one_mul]
  exact fun symm one two small =>
    two_base hm sign (by exact_mod_cast ha) (by exact_mod_cast hb) symm one two small

lemma one_gap (hp : 1 < p) (hh : 0 < h) (size : 2*w+h=p*h)
    (ha : 1 < A) (symm : reflect (p*h) σ T) (one : law p h A T)
    (small : early w T) (base : T 0 = 0) :
    ∀ i < p*h, T i = 0 := by
  have interval (i : ℕ) (hi : i < p*h) (live : T i ≠ 0) : w < i ∧ i < w+h := by
    have pos : 0 < i := by
      by_contra! e
      exact live (by rw [show i = 0 by omega, base])
    refine ⟨lt_of_not_ge fun t => live (small i pos t), ?_⟩
    by_contra! e
    have t := symm (p*h-i) (by omega) (by omega)
    rw [Nat.sub_sub_self hi.le, small (p*h-i) (by omega) (by omega), mul_zero] at t
    exact live t
  have z : ∀ j ∈ range (p*h), T j = 0 := by
    refine minimal _ ha ?_
    intro i hi ne
    have bound := mem_range.mp hi
    have part := Nat.mod_add_div i h
    have r := Nat.mod_lt i hh
    have d := (Nat.div_lt_iff_lt_mul hh).mpr bound
    refine ⟨p*(i % h), mem_range.mpr (Nat.mul_lt_mul_of_pos_left r (by omega)), ?_⟩
    have e := one _ r
    rw [sum_eq_single_of_mem (i/h) (mem_range.mpr d), part] at e
    · rw [e, abs_mul, abs_of_pos (by linarith : 0 < A)]
    intro j hj diff
    have up := Nat.mul_le_mul_left h (show j+1 ≤ p from mem_range.mp hj)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h p] at up
    by_contra nz
    have yi := interval i bound ne
    have yj := interval (i % h+h*j) (by omega) nz
    rcases lt_or_gt_of_ne diff with lt | gt
    · have k := Nat.mul_le_mul_left h (show j+1 ≤ i/h by omega)
      rw [Nat.mul_add, Nat.mul_one] at k
      omega
    have k := Nat.mul_le_mul_left h (show i/h+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at k
    omega
  exact fun i hi => z i (mem_range.mpr hi)

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {T : ℕ → ℚ} {l h m : ℕ} {σ A : ℚ}

theorem single_odd (hl : 0 < l) (hh : 0 < h) (ha : 1 < A)
    (symm : reflect ((2*l+1)*h) σ T) (one : law (2*l+1) h A T)
    (small : early (l*h) T) :
    ∀ j < (2*l+1)*h, T j = 0 := by
  apply one_gap (by omega) hh (by ring) ha symm one small
  have e := one 0 hh
  simp only [zero_add, mul_zero] at e
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero] at e
  · exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) e
  intro i hi ne
  have pos : 0 < h*i := Nat.mul_pos hh (by omega)
  by_cases close : i ≤ l
  · exact small _ pos (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_left _ close)
  have up := mem_range.mp hi
  have bound : h*i < (2*l+1)*h := by
    rw [Nat.mul_comm (2*l+1)]
    exact Nat.mul_lt_mul_of_pos_left up hh
  have t := symm ((2*l+1)*h-h*i) (by omega) (by omega)
  have k := Nat.mul_le_mul_left h (show l+1 ≤ i by omega)
  have a : (2*l+1)*h-h*i ≤ l*h := by
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  rw [Nat.sub_sub_self bound.le, small ((2*l+1)*h-h*i) (by omega) a, mul_zero] at t
  exact t

theorem single_two (hm : 0 < m) (ha : 1 < A)
    (symm : reflect (2*(2*m)) σ T) (one : law 2 (2*m) A T)
    (small : early m T) :
    ∀ j < 2*(2*m), T j = 0 := by
  apply one_gap (by omega) (by omega) (by omega) ha symm one small
  have mid := one m (by omega)
  have high := symm m hm (by omega)
  rw [small m hm le_rfl, mul_zero, show 2*(2*m)-m = m+2*m by omega] at high
  rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, high,
    small m hm le_rfl, add_zero] at mid
  have z : T (2*m) = 0 := (mul_eq_zero.mp mid.symm).resolve_left (by linarith)
  have e := one 0 (by omega)
  rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, zero_add, z, add_zero,
    mul_zero] at e
  exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) e

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {C : ℕ → V} {n p q w h a b : ℕ} {A σ : ℚ}

def start (C : ℕ → V) (w : ℕ) (i : Fin w) : V := C (i.val+1)

def spans (n w : ℕ) (C : ℕ → V) : Prop :=
  ∀ j < n, C j ∈ Submodule.span ℚ (Set.range (start C w))

def mirror (n : ℕ) (σ : ℚ) (C : ℕ → V) : Prop :=
  ∀ j, 0 < j → j < n → C (n-j) = σ • C j

def distribute (p q : ℕ) (A : ℚ) (C : ℕ → V) : Prop :=
  ∀ i < q, ∑ j ∈ range p, C (i+q*j) = A • C (p*i)

lemma mirror.map (r : mirror n σ C) (f : V →ₗ[ℚ] ℚ) : reflect n σ (f ∘ C) := by
  intro i lo hi
  simp only [Function.comp_apply, r _ lo hi, map_smul, smul_eq_mul]

lemma distribute.map (d : distribute p q A C) (f : V →ₗ[ℚ] ℚ) : law p q A (f ∘ C) := by
  intro i hi
  simpa only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
    using congrArg f (d i hi)

lemma transfer
    (unique : ∀ f : V →ₗ[ℚ] ℚ, early w (f ∘ C) → ∀ j < n, f (C j) = 0) :
    spans n w C := by
  intro j hj
  by_contra no
  obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_notMem no
  refine ne (unique f ?_ j hj)
  intro i lo hi
  have mem : C i ∈ Set.range (start C w) := by
    refine ⟨⟨i-1, by omega⟩, ?_⟩
    change C (i-1+1) = C i
    rw [Nat.sub_add_cancel lo]
  exact LinearMap.mem_ker.mp (le (Submodule.subset_span mem))

theorem span_two (data : good p q w a b σ h)
    (r : mirror (h*(p*q)) σ C) (d : distribute p (h*q) a C)
    (e : distribute q (h*p) b C) :
    spans (h*(p*q)) (h*w) C := by
  apply transfer
  intro f small
  exact data _ (r.map f) (d.map f) (e.map f) small

theorem span_odd {l : ℕ} (hl : 0 < l) (hh : 0 < h) (ha : 1 < A)
    (r : mirror ((2*l+1)*h) σ C) (d : distribute (2*l+1) h A C) :
    spans ((2*l+1)*h) (l*h) C := by
  apply transfer
  intro f small
  exact single_odd hl hh ha (r.map f) (d.map f) small

theorem span_four {m : ℕ} (hm : 0 < m) (ha : 1 < A)
    (r : mirror (2*(2*m)) σ C) (d : distribute 2 (2*m) A C) :
    spans (2*(2*m)) m C := by
  apply transfer
  intro f small
  exact single_two hm ha (r.map f) (d.map f) small

theorem change_basis (readings : spans n w C) (old : Fin w → ℕ)
    (bounds : ∀ i, old i < n) (known : LinearIndependent ℚ (C ∘ old)) :
    LinearIndependent ℚ (start C w) := by
  classical
  rw [linearIndependent_iff_notMem_span]
  intro i in_span
  let s := (univ : Finset (Fin w)).erase i
  let u := s.image (start C w)
  have eq : (u : Set V) = start C w '' (Set.univ \ {i}) := by
    rw [show u = s.image (start C w) from rfl, coe_image]
    congr 1
    ext j
    simp [s]
  let U := Submodule.span ℚ (u : Set V)
  have all : Submodule.span ℚ (Set.range (start C w)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases t : j = i
    · subst j
      unfold U
      rw [eq]
      exact in_span
    apply Submodule.subset_span
    rw [eq]
    exact Set.mem_image_of_mem _ (by simp [t])
  have lower : Submodule.span ℚ (Set.range (C ∘ old)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact all (readings _ (bounds j))
  let _ : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ u.finite_toSet
  have rank := Submodule.finrank_mono lower
  rw [finrank_span_eq_card known, Fintype.card_fin] at rank
  have up : Module.finrank ℚ U ≤ s.card :=
    (finrank_span_finset_le_card (R := ℚ) u).trans card_image_le
  have size : s.card = w-1 := by simp [s]
  have hi := i.isLt
  omega

end CotangentPath
end

section
open Finset
namespace CotangentPath

def halfUnits (n : ℕ) : Finset ℕ := (Icc 1 (n / 2)).filter (fun a => Nat.Coprime a n)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {n p q k : ℕ} {C : ℕ → V}

structure Inputs (n k : ℕ) (C : ℕ → V) : Prop where
  positive : 0 < k
  reflection : mirror n ((-1)^k) C
  grouping : ∀ p q, 1 < p → 0 < q → n = p*q → distribute p q ↑(p^k) C
  size : 2 * (halfUnits n).card = n.totient
  primitive : LinearIndependent ℚ (fun i : ↥(halfUnits n) => C i.val)

def initialBasis (n : ℕ) (C : ℕ → V) : Prop :=
  spans n (n.totient/2) C ∧ LinearIndependent ℚ (start C (n.totient/2))

inductive Shape : ℕ → Prop where
  | one {p : ℕ} (hp : p.Prime) (u : ℕ) : Shape (p^(u+1))
  | two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) (u v : ℕ) :
      Shape (p^(u+1)*q^(v+1))

lemma Inputs.finish {w : ℕ} (data : Inputs n k C) (hn : 3 ≤ n)
    (count : n.totient = 2*w) (sp : spans n w C) : initialBasis n C := by
  have card : Fintype.card ↥(halfUnits n) = w := by
    rw [Fintype.card_coe]
    have := data.size
    omega
  let e := (Fintype.equivFinOfCardEq card).symm
  unfold initialBasis
  rw [show n.totient / 2 = w by omega]
  refine ⟨sp, change_basis sp (fun i => (e i).val) ?_ (data.primitive.comp e e.injective)⟩
  intro i
  have := (mem_Icc.mp (mem_filter.mp (e i).property).1).2
  omega

lemma Inputs.step (data : Inputs n k C) (hp : 1 < p) : 1 < p^k :=
  Nat.one_lt_pow data.positive.ne' hp

theorem Inputs.one (hp : p.Prime) (u : ℕ) (hn : 3 ≤ p^(u+1))
    (data : Inputs (p^(u+1)) k C) : initialBasis (p^(u+1)) C := by
  have ht := Nat.totient_prime_pow hp (show 0 < u+1 by omega)
  rw [Nat.add_sub_cancel] at ht
  rcases hp.eq_two_or_odd with e | odd
  · subst p
    cases u with
    | zero => norm_num at hn
    | succ u =>
      have eq : 2^(u+1+1) = 2*(2*2^u) := by ring
      apply data.finish hn (w := 2^u)
      · rw [ht, pow_succ]
        ring
      rw [eq] at data ⊢
      exact span_four (by positivity) (A := ↑((2:ℕ)^k))
        (by exact_mod_cast data.step (show 1 < 2 by decide)) data.reflection
        (data.grouping 2 _ (by decide) (by positivity) rfl)
  · obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ p = 2*l+1 :=
      ⟨p/2, by have := hp.two_le; omega, by omega⟩
    have eq : (2*l+1)^(u+1) = (2*l+1)*(2*l+1)^u := by ring
    apply data.finish hn (w := l*(2*l+1)^u)
    · rw [ht, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_odd hl (by positivity) (A := ↑((2*l+1)^k))
      (by exact_mod_cast data.step hp.one_lt) data.reflection
      (data.grouping _ _ hp.one_lt (by positivity) rfl)

theorem Inputs.two (hp : p.Prime) (hq : q.Prime) (lt : p < q) (u v : ℕ)
    (hn : 3 ≤ p^(u+1)*q^(v+1)) (data : Inputs (p^(u+1)*q^(v+1)) k C) :
    initialBasis (p^(u+1)*q^(v+1)) C := by
  have ht : (p^(u+1)*q^(v+1)).totient = p^u*(p-1)*(q^v*(q-1)) := by
    rw [Nat.totient_mul (Nat.coprime_pow_primes _ _ hp hq lt.ne),
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  have sign : |(-1 : ℚ)^k| = 1 := by simp [abs_pow]
  have cp := Nat.coprime_primes hq hp |>.mpr lt.ne'
  have eq : p^(u+1)*q^(v+1) = p^u*q^v*(p*q) := by ring
  have hp0 := hp.pos
  have hq0 := hq.pos
  have d := data.grouping p (p^u*q^v*q) hp.one_lt (by positivity) (by ring)
  have e := data.grouping q (p^u*q^v*p) hq.one_lt (by positivity) (by ring)
  have lo := hp.two_le
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ q = 2*m+1 :=
    ⟨q/2, by omega, by have := hq.eq_two_or_odd; omega⟩
  rcases hp.eq_two_or_odd with rfl | odd
  · apply data.finish hn (w := 2^u*(2*m+1)^v*m)
    · rw [ht, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_two (even_powers hm sign (data.step hp.one_lt) (data.step hq.one_lt) u v)
      data.reflection d e
  · obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ p = 2*l+1 := ⟨p/2, by omega, by omega⟩
    apply data.finish hn (w := (2*l+1)^u*(2*m+1)^v*(2*l*m))
    · rw [ht, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_two (odd_powers hl (by omega) cp sign (data.step hp.one_lt)
      (data.step hq.one_lt) u v) data.reflection d e

theorem Inputs.basis (hn : 3 ≤ n) (shape : Shape n) (data : Inputs n k C) :
    initialBasis n C := by
  cases shape with
  | one hp u => exact data.one hp u hn
  | two hp hq lt u v => exact data.two hp hq lt u v hn

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {k n p q : ℕ}

noncomputable def hurwitz (k : ℕ) (x : ℝ) : ℂ :=
  ∑' m : ℕ, 1 / ((m : ℂ) + x)^k

noncomputable def bilateral (n k a : ℕ) : ℂ :=
  hurwitz k (a / (n : ℝ)) + (-1)^k * hurwitz k (1 - a / (n : ℝ))

def summableRows (k : ℕ) : Prop :=
  ∀ x : ℝ, Summable fun m : ℕ => (1 : ℂ) / ((m : ℂ) + x)^k

lemma residue_sum [NeZero p] (f : ℕ → ℂ) :
    ∑ j ∈ range p, f j = ∑ j : ZMod p, f j.val := by
  exact sum_bij' (fun i _ => (i : ZMod p)) (fun j _ => j.val)
    (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr (ZMod.val_lt j))
    (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
    (fun j _ => ZMod.natCast_zmod_val j)
    (fun i hi => congrArg f (ZMod.val_natCast_of_lt (mem_range.mp hi)).symm)

lemma hurwitz_multiply (s : summableRows k) (hp : 0 < p) (x : ℝ) :
    ∑ j ∈ range p, hurwitz k ((x+j)/p) = (p:ℂ)^k * hurwitz k x := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [residue_sum, hurwitz, Nat.sumByResidueClasses (s x) p, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [hurwitz, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq : (m : ℂ) + (((x + j.val) / p : ℝ) : ℂ) =
      ((↑(j.val + p*m) : ℂ) + x) / p := by
    push_cast
    field_simp
    ring
  rw [eq, div_pow, one_div_div, mul_one_div]

lemma bilateral_reflection (hn : 0 < n) (k : ℕ) :
    mirror n ((-1)^k) (bilateral n k) := by
  intro a _ ha
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : ((n-a : ℕ) : ℝ) / n = 1 - a/(n:ℝ) := by
    rw [Nat.cast_sub ha.le, sub_div, div_self hn']
  have e : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
  rw [bilateral, eq, sub_sub_cancel, bilateral, Rat.smul_def]
  push_cast
  rw [mul_add, ← mul_assoc, e, one_mul, add_comm]

theorem bilateral_grouping (s : summableRows k) (hp : 0 < p) (hq : 0 < q) :
    distribute p q ↑(p^k) (bilateral (p*q) k) := by
  intro a _
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have shift : ∀ j : ℕ, (↑(a+q*j) : ℝ) / ↑(p*q) = (a/(q:ℝ) + j) / p := by
    intro j
    push_cast
    field_simp
  have endpoint : (↑(p*a) : ℝ) / ↑(p*q) = a / (q:ℝ) := by
    push_cast
    field_simp
  have rev : ∑ j ∈ range p, hurwitz k (1 - (a/(q:ℝ) + j) / p) =
      ∑ j ∈ range p, hurwitz k ((1 - a/(q:ℝ) + j) / p) := by
    rw [← sum_range_reflect _ p]
    refine sum_congr rfl (fun j hj => congrArg (hurwitz k) ?_)
    have := mem_range.mp hj
    rw [Nat.cast_sub (show j ≤ p-1 by omega), Nat.cast_sub hp, Nat.cast_one]
    field_simp
    ring
  simp only [bilateral, shift, endpoint, sum_add_distrib, ← mul_sum]
  rw [rev, hurwitz_multiply s hp, hurwitz_multiply s hp, Rat.smul_def]
  push_cast
  ring

end CotangentPath
end

section
open Finset
namespace CotangentPath
variable {p q n a : ℕ} {x : ℝ}

noncomputable def firstRow (n a : ℕ) : ℂ := cotValue (a/(n:ℝ))

lemma fraction (ha : a < n) : a / (n:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨by positivity, (div_lt_one hn).2 (by exact_mod_cast ha)⟩

lemma reciprocal_split (hp : 0 < p) (x : ℝ) (m : ℕ) :
    ∑ j ∈ range p, reciprocal ((x+j)/p) m =
      (p:ℂ) * ∑ j ∈ range p, reciprocal x (j+p*m) := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [reciprocal, sum_sub_distrib]
  rw [← sum_range_reflect (fun j : ℕ => (1:ℂ) / ((m:ℂ)+1-↑((x+j)/(p:ℝ)))) p,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have h := mem_range.mp hj
  have f : (m:ℂ) + ↑((x+j)/(p:ℝ)) = (↑(j+p*m) + (x:ℂ))/p := by
    push_cast
    field_simp
    ring
  have b : (m:ℂ)+1 - ↑((x+↑(p-1-j))/(p:ℝ)) = (↑(j+p*m) + 1 - (x:ℂ))/p := by
    rw [Nat.cast_sub (show j ≤ p-1 by omega), Nat.cast_sub hp]
    push_cast
    field_simp
    ring
  rw [f, b, one_div_div, one_div_div, mul_sub, mul_one_div, mul_one_div]

theorem first_multiply (hp : 0 < p) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∑ j ∈ range p, cotValue ((x+j)/p) = (p:ℂ) * cotValue x := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have good : ∀ j ∈ range p, (x+j)/(p:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
    intro j hj
    have h : (j:ℝ) + 1 ≤ p := by exact_mod_cast mem_range.mp hj
    have hx0 := hx.1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [hx.2])⟩
  have s := (reciprocal_sum hx).summable
  have steps : ∀ j ∈ range p, Summable (fun m : ℕ => reciprocal x (j+p*m)) := by
    intro j _
    exact s.comp_injective (fun m n h =>
      Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h))
  calc
    _ = ∑ j ∈ range p, ∑' m, reciprocal ((x+j)/p) m :=
      sum_congr rfl (fun j hj => (reciprocal_sum (good j hj)).tsum_eq.symm)
    _ = ∑' m, ∑ j ∈ range p, reciprocal ((x+j)/p) m :=
      (Summable.tsum_finsetSum (fun j hj => (reciprocal_sum (good j hj)).summable)).symm
    _ = (p:ℂ) * ∑ j ∈ range p, ∑' m, reciprocal x (j+p*m) := by
      simp_rw [reciprocal_split hp, tsum_mul_left, Summable.tsum_finsetSum steps]
    _ = _ := by rw [← (reciprocal_sum hx).tsum_eq, Nat.sumByResidueClasses s p, residue_sum]

theorem first_grouping (hp : 0 < p) (hq : 0 < q) :
    distribute p q (p:ℚ) (firstRow (p*q)) := by
  intro a ha
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have shift : ∀ j : ℕ, (↑(a+q*j) : ℝ) / ↑(p*q) = (a/(q:ℝ) + j) / p := by
    intro j
    push_cast
    field_simp
  have endpt : (↑(p*a) : ℝ) / ↑(p*q) = a / (q:ℝ) := by
    push_cast
    field_simp
  simp only [firstRow, shift, endpt, Rat.smul_def, Rat.cast_natCast]
  exact first_multiply hp (fraction ha)

theorem first_reflection (n : ℕ) : mirror n (-1) (firstRow n) := by
  intro a lo hi
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have rev : reciprocal ((n-a:ℕ)/(n:ℝ)) = fun m => -reciprocal ((a:ℝ)/n) m := by
    funext m
    rw [Nat.cast_sub hi.le, sub_div, div_self hn, reciprocal, reciprocal]
    push_cast
    rw [add_sub_assoc, sub_sub_cancel, neg_sub, add_sub_assoc]
  have one := reciprocal_sum (fraction hi)
  have two := reciprocal_sum (fraction (show n-a < n by omega))
  rw [rev] at two
  rw [neg_one_smul]
  exact two.unique one.neg

end CotangentPath
end

section
open Finset Filter Topology
namespace CotangentPath
variable {n w k : ℕ}

lemma block_sum (f : ℕ → ℂ) (n m : ℕ) :
    ∑ t ∈ range (n*m), f t = ∑ j ∈ range m, ∑ i ∈ range n, f (n*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ m]

theorem from_blocks {f : ℕ → ℂ} {z : ℂ} (hn : 0 < n)
    (whole : HasSum (fun m => ∑ i ∈ range n, f (n*m+i)) z)
    (tail : ∀ i < n, Tendsto (fun m => f (n*m+i)) atTop (𝓝 0)) :
    Tendsto (fun b => ∑ t ∈ range b, f t) atTop (𝓝 z) := by
  have endpt : Tendsto (fun m => ∑ t ∈ range (n*m), f t) atTop (𝓝 z) := by
    simpa only [block_sum f n] using whole.tendsto_sum_nat
  have each : ∀ r ∈ range n, Tendsto (fun m => ∑ t ∈ range (n*m+r), f t) atTop (𝓝 z) := by
    intro r hr
    have lim : Tendsto (fun m => ∑ i ∈ range r, f (n*m+i)) atTop
        (𝓝 (∑ _ ∈ range r, (0:ℂ))) :=
      tendsto_finsetSum (range r) (fun i hi =>
        tail i ((mem_range.mp hi).trans (mem_range.mp hr)))
    simpa only [sum_range_add, sum_const_zero, add_zero] using endpt.add lim
  have div : Tendsto (fun b : ℕ => b / n) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m*n)] with b hb
    exact (Nat.le_div_iff_mul_le hn).mpr hb
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  have all : ∀ᶠ m in atTop, ∀ r ∈ range n, ∑ t ∈ range (n*m+r), f t ∈ s :=
    (range n).eventually_all.mpr (fun r hr => (each r hr).eventually hs)
  filter_upwards [div.eventually all] with b hb
  simpa only [Nat.div_add_mod] using hb (b % n) (mem_range.mpr (Nat.mod_lt b hn))

def supported (n w : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ i < n, f i ≠ 0 → (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)

lemma choose_side {i : ℕ} (hi : i < n)
    (mem : (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)) :
    (∃ j : Fin w, j.val+1 = i) ∨ ∃ j : Fin w, n-(j.val+1) = i := by
  rcases mem with h | h
  · exact Or.inl ⟨⟨i-1,by omega⟩,by simp; omega⟩
  · exact Or.inr ⟨⟨n-i-1,by omega⟩,by simp; omega⟩

lemma pair_sum (hw : 2*w < n) (g : ℕ → ℂ)
    (support : ∀ i < n, g i ≠ 0 → (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)) :
    ∑ i ∈ range n, g i = ∑ j : Fin w, (g (j.val+1) + g (n-(j.val+1))) := by
  let a : Fin w → ℕ := fun j => j.val+1
  let b : Fin w → ℕ := fun j => n-(j.val+1)
  have dis : Disjoint (univ.image a) (univ.image b) := by
    apply disjoint_left.mpr
    intro i h t
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    obtain ⟨l, _, e⟩ := mem_image.mp t
    unfold a b at e
    omega
  have small : univ.image a ∪ univ.image b ⊆ range n := by
    intro i h
    obtain h|h := mem_union.mp h
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      unfold a
      exact mem_range.mpr (by omega)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      unfold b
      exact mem_range.mpr (by omega)
  have incl : ∀ i ∈ range n, i ∉ univ.image a ∪ univ.image b → g i = 0 := by
    intro i hi miss
    by_contra ne
    apply miss
    apply mem_union.mpr
    rcases choose_side (mem_range.mp hi) (support i (mem_range.mp hi) ne) with
      ⟨j,e⟩ | ⟨j,e⟩
    · exact Or.inl (mem_image.mpr ⟨j,mem_univ _,e⟩)
    · exact Or.inr (mem_image.mpr ⟨j,mem_univ _,e⟩)
  have one : Set.InjOn a (↑(univ:Finset (Fin w)) : Set (Fin w)) := by
    intro i _ j _ eq
    unfold a at eq
    exact Fin.ext (by omega)
  have two : Set.InjOn b (↑(univ:Finset (Fin w)) : Set (Fin w)) := by
    intro i _ j _ eq
    unfold b at eq
    exact Fin.ext (by omega)
  rw [← sum_subset small incl, sum_union dis, sum_image one, sum_image two, sum_add_distrib]

noncomputable def summand (n k : ℕ) (f : ℕ → ℚ) (t : ℕ) : ℂ :=
  (f (t % n) : ℂ) / (t:ℂ)^k

lemma summand_tail (hn : 0 < n) (hk : 0 < k) (f : ℕ → ℚ) (i : ℕ) :
    Tendsto (fun m => summand n k f (n*m+i)) atTop (𝓝 0) := by
  have step : Tendsto (fun m : ℕ => n*m+i) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hn).trans (Nat.le_add_right _ _))
      tendsto_id
  have inv : Tendsto (fun t : ℕ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Complex.ofReal_natCast, Complex.ofReal_inv, Function.comp_def]
      using (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [summand, Nat.mul_add_mod, div_eq_mul_inv, inv_pow, Function.comp_def,
    zero_pow hk.ne', mul_zero] using ((inv.comp step).pow k).const_mul (f (i % n):ℂ)

end CotangentPath
end

section
open Finset Filter Topology PeriodicOperator
namespace PeriodicLimits

variable {n k p q : ℕ} {f g : Table} {z : ℂ}

noncomputable def sums (k : ℕ) (f : Table) (b : ℕ) : ℂ :=
  ∑ i ∈ range b, (f (i+1) : ℂ)/(↑(i+1) : ℂ)^k

def Has (k : ℕ) (f : Table) (z : ℂ) : Prop := Tendsto (sums k f) atTop (𝓝 z)

def Converges (k : ℕ) (f : Table) : Prop := ∃ z, Has k f z

def drop (p : ℕ) (f : Table) : Table := fun x => if p ∣ x then 0 else f x

def keep (l : List ℕ) (f : Table) : Table :=
  fun x => if ∀ p ∈ l, ¬p ∣ x then f x else 0

def units (n : ℕ) (f : Table) : Table :=
  fun x => if x.Coprime n then f x else 0

lemma zero (k : ℕ) : Has k (fun _ => 0) 0 := by
  unfold Has sums
  simp

lemma match_shift (hm : Match n k f) (t : ℕ) : Match n k (shift t f) := by
  intro x y h
  apply hm
  rw [← mul_add]
  exact dvd_mul_of_dvd_right h t

lemma period_drop (hf : Period n f) (hd : p ∣ n) : Period n (drop p f) := by
  intro x y h
  simp only [drop, h.dvd_iff hd, hf h]

lemma match_drop (hm : Match n k f) (hd : p ∣ n) : Match n k (drop p f) := by
  intro x y h
  have hx := dvd_trans hd h
  have iff : p ∣ x ↔ p ∣ y := ⟨fun e => (Nat.dvd_add_iff_right e).mpr hx,
    fun e => (Nat.dvd_add_iff_left e).mpr hx⟩
  by_cases he : p ∣ y
  · simp [drop, iff, he]
  · simp [drop, iff, he, hm h]

lemma chain_drop (hp : p.Prime) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (out : p ∉ l) (f : Table) (k : ℕ) :
    drop p (chain k l f) = chain k l (drop p f) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hne : ¬p ∣ q := by
      intro e
      have eq := ((Nat.dvd_prime (hl q (by simp))).mp e).resolve_left hp.ne_one
      exact out (List.mem_cons.mpr (Or.inl eq))
    rw [chain, chain, ← ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      (fun h => out (List.mem_cons_of_mem _ h))]
    ext x
    by_cases hx : p ∣ x <;> simp [drop, step, hp.dvd_mul, hx, hne]

lemma keep_drop (p : ℕ) (l : List ℕ) (f : Table) :
    keep l (drop p f) = keep (p::l) f := by
  ext x
  by_cases h : p ∣ x <;> simp [keep, drop, h]

lemma keep_units (hn : n ≠ 0) (f : Table) :
    keep n.primeFactors.toList f = units n f := by
  ext x
  have h : (∀ p ∈ n.primeFactors.toList, ¬p ∣ x) ↔ x.Coprime n := by
    constructor
    · intro he
      apply Nat.coprime_of_dvd'
      intro p hp hd hm
      exact (he p (mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨hp,hm,hn⟩)) hd).elim
    · intro hc p hp
      have h' := Nat.mem_primeFactors.mp (mem_toList.mp hp)
      exact h'.1.coprime_iff_not_dvd.mp (hc.of_dvd_right h'.2.1).symm
  simp only [keep, units, h]

lemma convert_series (hk : 0 < k) (hf : Period n f)
    (h : Tendsto (fun b => ∑ t ∈ range b, CotangentPath.summand n k f t)
      atTop (𝓝 z)) : Has k f z := by
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  unfold Has sums
  simpa only [sum_range_succ', CotangentPath.summand, hf.mod, Nat.cast_zero,
    zero_pow hk.ne', div_zero, add_zero] using h'

lemma high (hn : 0 < n) (hk : 1 < k) (hf : Period n f) : Converges k f := by
  obtain ⟨a,_,ha⟩ := (range n).exists_max_image (fun i => ‖(f i : ℂ)‖)
    ⟨0, mem_range.mpr hn⟩
  have h : Summable (fun i : ℕ => (f i : ℂ)/(i:ℂ)^k) := by
    apply Summable.of_norm_bounded
      ((Real.summable_nat_pow_inv.mpr hk).mul_left ‖(f a : ℂ)‖)
    intro i
    have le := ha (i % n) (mem_range.mpr (Nat.mod_lt _ hn))
    rw [hf.mod] at le
    rw [Complex.norm_div, Complex.norm_pow, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  exact ⟨_, ((summable_nat_add_iff 1).mpr h).hasSum.tendsto_sum_nat⟩

lemma sums_step (p k b : ℕ) (f : Table) :
    sums k (step p k f) b = sums k f b - weight p k * sums k (shift p f) b := by
  simp only [sums, step, shift, Rat.cast_sub, Rat.cast_mul, sub_div, mul_div_assoc,
    sum_sub_distrib, mul_sum]

lemma sums_drop (_hp : 0 < p) (k b : ℕ) (f : Table) :
    sums k (drop p f) b = sums k f b - weight p k * sums k (shift p f) (b/p) := by
  induction b with
  | zero => simp [sums]
  | succ b ih =>
    have more (g : Table) (x : ℕ) :
        sums k g (x+1) = sums k g x + (g (x+1) : ℂ) / (↑(x+1):ℂ)^k := sum_range_succ _ _
    rw [more, ih, more f]
    by_cases hd : p ∣ b+1
    · have he := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at he
      rw [Nat.succ_div_of_dvd hd, more, shift, he]
      simp only [drop, hd, ↓reduceIte, Rat.cast_zero, zero_div, add_zero, weight,
        Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast]
      have rel : (↑(b+1) : ℂ) = (p:ℂ)*↑(b/p+1) := by exact_mod_cast he.symm
      rw [rel, mul_pow]
      simp only [div_eq_mul_inv, inv_pow, mul_inv]
      ring_nf
    · rw [Nat.succ_div, ite_eq_right hd, Nat.add_zero]
      simp only [drop, hd, ↓reduceIte]
      ring_nf

lemma pass (hp : 0 < p) (conv : Converges k (shift p f)) :
    Has k (step p k f) z ↔ Has k (drop p f) z := by
  obtain ⟨v,hv⟩ := conv
  unfold Has at hv ⊢
  have endpt : Tendsto (fun b : ℕ => b/p) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x*p)] with b hb
    exact (Nat.le_div_iff_mul_le hp).mpr hb
  have err := (hv.sub (hv.comp endpt)).const_mul (weight p k : ℂ)
  rw [sub_self, mul_zero] at err
  constructor
  · intro h
    have h' := h.add err
    rw [add_zero] at h'
    apply h'.congr
    intro b
    simp only [Function.comp_apply, sums_step, sums_drop hp]
    ring
  · intro h
    have h' := h.sub err
    rw [sub_zero] at h'
    apply h'.congr
    intro b
    simp only [Function.comp_apply, sums_step, sums_drop hp]
    ring

lemma transfer (reg : ∀ g, Period n g → Match n k g → Converges k g)
    (hf : Period n f) (hm : Match n k f) (l : List ℕ) (nd : l.Nodup)
    (hp : ∀ p ∈ l, p.Prime ∧ p ∣ n) :
    Has k (chain k l f) z ↔ Has k (keep l f) z := by
  induction l generalizing f with
  | nil =>
    have e : keep [] f = f := by ext x; simp [keep]
    rw [e, chain]
  | cons p l ih =>
    have hnd := List.nodup_cons.mp nd
    have h := hp p (by simp)
    have rem (q : ℕ) (hq : q ∈ l) := hp q (List.mem_cons_of_mem p hq)
    rw [chain, pass h.1.pos (reg _ ((hf.chain k l).shift p) (match_shift (hm.chain l) p)),
      chain_drop h.1 l (fun q hq => (rem q hq).1) hnd.1,
      ih (period_drop hf h.2) (match_drop hm h.2) hnd.2 rem, keep_drop]

theorem reduce (hn : 0 < n) (hk : 0 < k)
    (reg : ∀ g, Period n g → Match n k g → Converges k g)
    (hf : Period n f) (hm : Match n k f) :
    ∃ g, Period n g ∧ Match n k g ∧ chain k n.primeFactors.toList g = f ∧
      ∀ v, Has k f v ↔ Has k (units n g) v := by
  have hp (p : ℕ) (he : p ∈ n.primeFactors.toList) : p.Prime ∧ p ∣ n := by
    have d := Nat.mem_primeFactors.mp (mem_toList.mp he)
    exact ⟨d.1,d.2.1⟩
  obtain ⟨g,hg,gm,rfl⟩ := solve hn hk hf hm n.primeFactors.toList
    (fun p he => (hp p he).1.one_lt)
  refine ⟨g,hg,gm,rfl,fun v => ?_⟩
  rw [transfer reg hg gm _ (nodup_toList _) hp, keep_units hn.ne']

theorem units_period (hf : Period n f) : Period n (units n f) := by
  intro x y h
  simp only [units, Nat.coprime_iff_gcd_eq_one, h.gcd_eq, hf h]

theorem units_match (hm : Match n k f) : Match n k (units n f) := by
  intro x y h
  have rel {a b : ℕ} (e : n ∣ a+b) (ha : a.Coprime n) : b.Coprime n := by
    apply Nat.coprime_of_dvd'
    intro p _ hd hd'
    have hh : p ∣ a := (Nat.dvd_add_iff_left hd).mpr (dvd_trans hd' e)
    exact ha.gcd_eq_one ▸ Nat.dvd_gcd hh hd'
  have iff : x.Coprime n ↔ y.Coprime n := ⟨rel h, rel (by rwa [add_comm])⟩
  by_cases he : y.Coprime n
  · rw [units, units, ite_eq_left he, ite_eq_left (iff.mpr he), hm h]
  · simp only [units, iff, he, ↓reduceIte, mul_zero]

lemma one_sign (f : Table) (k : ℕ) (hs : ∀ i, 0 ≤ f 1 * f i)
    (hz : Has k f 0) : f 1 = 0 := by
  let c := (f 1:ℝ)
  have lim : Tendsto (fun b => c * (sums k f b).re) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto _).comp hz
    simpa only [Function.comp_def, Complex.zero_re, mul_zero] using h.const_mul c
  have step (b : ℕ) : c*c ≤ c * (sums k f (b+1)).re := by
    induction b with
    | zero => simp [sums,c]
    | succ b ih =>
      have ht : 0 ≤ c * ((f (b+1+1) : ℂ)/(↑(b+1+1) : ℂ)^k).re := by
        have h : 0 ≤ c * (f (b+1+1):ℝ) := by unfold c; exact_mod_cast hs (b+1+1)
        rw [← Complex.ofReal_ratCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          ← Complex.ofReal_div, Complex.ofReal_re, ← mul_div_assoc]
        exact div_nonneg h (by positivity)
      rw [sums, sum_range_succ, Complex.add_re, mul_add]
      exact le_add_of_le_of_nonneg ih ht
  have bound : c*c ≤ 0 :=
    ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr lim) (Eventually.of_forall step)
  have eq : c = 0 := by nlinarith
  unfold c at eq
  exact_mod_cast eq

lemma small (hn : 0 < n) (low : n ≤ 2) (hf : Period n f)
    (hz : Has k (units n f) 0) : ∀ x : ℕ, x.Coprime n → f x = 0 := by
  have rel (x : ℕ) (hx : x.Coprime n) : f x = f 1 := by
    apply hf
    by_cases h : n = 1
    · subst n
      exact Nat.modEq_zero_iff_dvd.mpr (one_dvd x) |>.trans
        (Nat.modEq_zero_iff_dvd.mpr (one_dvd 1)).symm
    · have he : n = 2 := by omega
      subst n
      exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hx)
  have z : units n f 1 = 0 := by
    refine one_sign _ _ ?_ hz
    intro i
    by_cases h : i.Coprime n
    · simp only [units, ite_eq_left h, ite_eq_left (Nat.coprime_one_left _), rel i h]
      exact mul_self_nonneg _
    · simp [units,h]
  rw [units, ite_eq_left (Nat.coprime_one_left _)] at z
  exact fun x hx => (rel x hx).trans z

end PeriodicLimits
end
