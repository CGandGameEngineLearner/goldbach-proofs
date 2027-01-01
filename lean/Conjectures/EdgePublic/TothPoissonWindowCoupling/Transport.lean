import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion

/-! ## Finite-atomic transport, exact marginals and the common Poisson clock -/

section
open MeasureTheory
noncomputable section
namespace ClockTransport

structure Alloc (ι Y : Type) [Fintype ι] [MeasurableSpace Y] where
  w : ι → Y → ℝ
  meas : ∀ i, Measurable (w i)
  nn : ∀ i y, 0 ≤ w i y
  total : ∀ y, ∑ i, w i y = 1

variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y]

def mass (ν : Measure Y) (a : Alloc ι Y) (i : ι) := ∫ y, a.w i y ∂ν

def bill (ν : Measure Y) (c : ι → Y → ℝ) (a : Alloc ι Y) :=
  ∑ i, ∫ y, a.w i y * c i y ∂ν

lemma Alloc.le_one (a : Alloc ι Y) (i : ι) (y : Y) : a.w i y ≤ 1 :=
  (Finset.single_le_sum (f := fun j => a.w j y) (fun j _ => a.nn j y)
    (Finset.mem_univ i)).trans_eq (a.total y)

lemma Alloc.int (a : Alloc ι Y) (ν : Measure Y) [IsFiniteMeasure ν] (i : ι) :
    Integrable (a.w i) ν :=
  Integrable.of_bound (a.meas i).aestronglyMeasurable 1 (ae_of_all ν fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (a.nn i y)]
    exact a.le_one i y)

lemma Alloc.int_mul (a : Alloc ι Y) (ν : Measure Y) [IsFiniteMeasure ν] (i : ι)
    {g : Y → ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    Integrable (fun y => a.w i y * g y) ν :=
  Integrable.of_bound ((a.meas i).mul hg).aestronglyMeasurable 1 (ae_of_all ν fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a.nn i y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a.le_one i y)).trans (hb y))

end ClockTransport

namespace WindowCoupling
abbrev Y := ℕ → ℝ
abbrev H (n : ℕ) := Fin (n+1) → Y
def cube {n : ℕ} (x : H n) : Prop := ∀ j i, x j i ∈ Set.Icc (0:ℝ) 1
def extractPath (n : ℕ) (z : List Y) : H n := fun j => (z[j.val]?).getD 0
def scaled {n : ℕ} (η : ℝ) (x : H n) : H n := fun j i => η * x j i
def gap {n : ℕ} (η : ℝ) (p : H n × H n) (j : Fin (n+1)) (i : ℕ) :=
  |p.1 j i - η*p.2 j i|
def cost {n : ℕ} (η : ℝ) (p : H n × H n) :=
  sSup {v : ℝ | ∃ j i, v = gap η p j i}
def tests {n : ℕ} (F : H n → ℝ) : Prop :=
  Measurable F ∧ (∀ x, |F x| ≤ 1) ∧
    ∀ x y (r : ℝ), 0 ≤ r → (∀ j i, |x j i - y j i| ≤ r) → |F x - F y| ≤ r
end WindowCoupling
end
end

section
open MeasureTheory
open scoped Classical
noncomputable section
namespace ClockTransport
namespace Separation
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y]

def fixed (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) : Alloc ι Y :=
  ⟨fun i _ => r i, fun _ => measurable_const, fun i _ => hr i, fun _ => hs⟩

def blend (a b : Alloc ι Y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    Alloc ι Y where
  w i y := s*a.w i y + t*b.w i y
  meas i := ((a.meas i).const_mul s).add ((b.meas i).const_mul t)
  nn i y := add_nonneg (mul_nonneg hs (a.nn i y)) (mul_nonneg ht (b.nn i y))
  total y := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a.total,
    b.total, mul_one, mul_one, hst]

variable (ν : Measure Y) [IsProbabilityMeasure ν] (c : ι → Y → ℝ)

lemma mass_fixed (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    mass ν (fixed r hr hs) = r := by
  funext i
  simp [mass, fixed]

lemma mass_blend (a b : Alloc ι Y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (i : ι) :
    mass ν (blend a b hs ht hst) i = s * mass ν a i + t * mass ν b i := by
  unfold mass
  simp only [blend]
  rw [integral_add ((a.int ν i).const_mul s) ((b.int ν i).const_mul t),
    integral_const_mul, integral_const_mul]

lemma bill_blend (hc : ∀ i, Measurable (c i)) (hb : ∀ i y, |c i y| ≤ 1)
    (a b : Alloc ι Y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    bill ν c (blend a b hs ht hst) = s * bill ν c a + t * bill ν c b := by
  unfold bill
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [blend, add_mul, mul_assoc]
  rw [integral_add ((a.int_mul ν i (hc i) (hb i)).const_mul s)
    ((b.int_mul ν i (hc i) (hb i)).const_mul t), integral_const_mul, integral_const_mul]

lemma bill_le (hc : ∀ i, Measurable (c i)) (hb : ∀ i y, |c i y| ≤ 1)
    (a : Alloc ι Y) : bill ν c a ≤ 1 := by
  calc
    _ ≤ ∑ i, ∫ y, a.w i y ∂ν := Finset.sum_le_sum fun i _ =>
      integral_mono (a.int_mul ν i (hc i) (hb i)) (a.int ν i) fun y =>
        mul_le_of_le_one_right (a.nn i y) ((le_abs_self _).trans (hb i y))
    _ = 1 := by
      rw [← integral_finsetSum _ (fun i _ => a.int ν i)]
      simp [a.total]

def room : Set ((ι → ℝ) × ℝ) :=
  {z | ∃ a : Alloc ι Y, bill ν c a < z.2 ∧ ∀ i, z.1 i < mass ν a i}

omit [IsProbabilityMeasure ν] in
lemma room_open : IsOpen (room ν c) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨a,ha,hz⟩
  refine ⟨{u | bill ν c a < u.2} ∩ ⋂ i, {u | u.1 i < mass ν a i},
    fun u hu => ⟨a, hu.1, Set.mem_iInter.mp hu.2⟩,
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_iInter_of_finite ?_),
    ⟨ha, Set.mem_iInter.mpr hz⟩⟩
  exact fun i => isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const

lemma mix_lt {x y u v s t : ℝ} (hx : x < u) (hy : y < v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) : s*x + t*y < s*u + t*v := by
  rcases hs.eq_or_lt with h | h
  · rw [← h,zero_add] at hst
    simpa [← h,hst] using hy
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le ht)

lemma room_convex (hc : ∀ i, Measurable (c i)) (hb : ∀ i y, |c i y| ≤ 1) :
    Convex ℝ (room ν c) := by
  rintro x ⟨a,ha,hx⟩ y ⟨b,hb',hy⟩ s t hs ht hst
  refine ⟨blend a b hs ht hst, ?_, fun i => ?_⟩
  · rw [bill_blend ν c hc hb]
    exact mix_lt ha hb' hs ht hst
  · rw [mass_blend]
    exact mix_lt (hx i) (hy i) hs ht hst

variable [Nonempty ι]

lemma slack (hc : ∀ i, Measurable (c i)) (hc0 : ∀ i y, 0 ≤ c i y)
    (hb : ∀ i y, |c i y| ≤ 1) {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (a : Alloc ι Y) {t : ℝ} (ht : bill ν c a + δ < t) :
    ((1-δ) • mass ν a, t) ∈ room ν c := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u := fun _ : ι => 1 / (Fintype.card ι : ℝ)
  have hu (i : ι) : 0 < u i := one_div_pos.mpr hn
  have hs : (∑ i, u i) = 1 := by simp [u, div_eq_inv_mul, hn.ne']
  let b : Alloc ι Y := fixed u (fun i => (hu i).le) hs
  refine ⟨blend a b (sub_nonneg.mpr hd1.le) hd.le (sub_add_cancel _ _), ?_, fun i => ?_⟩
  · rw [bill_blend ν c hc hb]
    have h0 : 0 ≤ bill ν c a := Finset.sum_nonneg (fun i _ =>
      integral_nonneg fun y => mul_nonneg (a.nn i y) (hc0 i y))
    change _ < t
    linarith only [ht, mul_nonneg hd.le h0, mul_le_mul_of_nonneg_left (bill_le ν c hc hb b) hd.le]
  · rw [mass_blend, show mass ν b = u from mass_fixed ν u _ hs]
    exact lt_add_of_pos_right _ (mul_pos hd (hu i))


/-- One measurable minimizer for a finite family. Repetitions in the enumeration
are harmless: a tied minimum is decided by its first occurrence. -/
lemma select_min (f : ι → Y → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∃ a : Alloc ι Y, ∀ y, (∑ i, a.w i y * f i y) =
      Finset.univ.inf' Finset.univ_nonempty (fun i => f i y) := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let P (y : Y) (n : ℕ) := ∀ i, f (e n) y ≤ f i y
  have hx (y) : ∃ n, P y n := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i y)
    obtain ⟨n,hn⟩ := he i
    refine ⟨n,fun j => ?_⟩
    rw [hn,← hi]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have hm (n) : MeasurableSet {y | P y n} := by
    simp only [P, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hf _) (hf i))
  let j (y : Y) := e (Nat.find (hx y))
  let w (i : ι) (y : Y) := if j y = i then (1:ℝ) else 0
  have hw (i) : Measurable (w i) :=
    (measurable_of_countable (fun n : ℕ => if e n = i then (1:ℝ) else 0)).comp
      (measurable_find hx hm)
  refine ⟨⟨w, hw, ?_, ?_⟩, ?_⟩
  · intro i y; unfold w; split <;> norm_num
  · intro y; simp [w]
  · intro y
    simp only [w, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    exact le_antisymm (Finset.le_inf' _ _ (fun i _ => Nat.find_spec (hx y) i))
      (Finset.inf'_le _ (Finset.mem_univ (j y)))

lemma paid_min (hc : ∀ i, Measurable (c i)) (hb : ∀ i y, |c i y| ≤ 1) (p : ι → ℝ) :
    ∃ a : Alloc ι Y, (∫ y, Finset.univ.inf' Finset.univ_nonempty (fun i => p i + c i y) ∂ν)
      = (∑ i, mass ν a i * p i) + bill ν c a := by
  obtain ⟨a,ha⟩ := select_min (fun i y => p i + c i y) (fun i => measurable_const.add (hc i))
  refine ⟨a, ?_⟩
  have hi (i) : Integrable (fun y => a.w i y * (p i + c i y)) ν := by
    simp_rw [mul_add]
    exact ((a.int ν i).mul_const (p i)).add (a.int_mul ν i (hc i) (hb i))
  refine (integral_congr_ae (ae_of_all ν (fun y => (ha y).symm))).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i), bill, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_add]
  rw [integral_add ((a.int ν i).mul_const (p i)) (a.int_mul ν i (hc i) (hb i)),
    integral_mul_const, mass]

omit [Nonempty ι] in
lemma dual_linear (L : StrongDual ℝ ((ι → ℝ) × ℝ)) (s : ℝ) (m : ι → ℝ) (t : ℝ) :
    L (s • m, t) = (∑ i, m i * L (s • Pi.single i 1, 0)) + t * L (0,1) := by
  have he : (s • m, t) = (∑ i, m i • ((s • Pi.single i (1:ℝ) : ι → ℝ), (0:ℝ))) +
      t • ((0 : ι → ℝ), (1:ℝ)) := by
    apply Prod.ext
    · funext i
      simp [Finset.sum_apply, Pi.single_apply, mul_ite, Prod.fst_sum, mul_comm]
    · simp [Prod.snd_sum]
  rw [he, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]


/-- Separate the open set of strictly affordable demands from a shrunken demand.
The uniform mixture in `slack` makes every row strict even if its price vanishes.
Testing the separator on the constant allocation rules out a vertical price. -/
lemma affordable (hc : ∀ i, Measurable (c i)) (hc0 : ∀ i y, 0 ≤ c i y)
    (hc1 : ∀ i y, c i y ≤ 1) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    {B : ℝ} (hB : 0 ≤ B)
    (htest : ∀ p : ι → ℝ, (∫ y, Finset.univ.inf' Finset.univ_nonempty
        (fun i => p i + c i y) ∂ν) ≤ (∑ i, r i * p i) + B)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ a : Alloc ι Y, bill ν c a < B+2*δ ∧ ∀ i, (1-δ)*r i < mass ν a i := by
  have hb (i y) : |c i y| ≤ 1 := (abs_of_nonneg (hc0 i y)).trans_le (hc1 i y)
  change ((1-δ) • r,B+2*δ) ∈ room ν c
  by_contra h
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_open (room_convex ν c hc hb) (room_open ν c) h
  have hl : 0 < L (0,1) := by
    have he := slack ν c hc hc0 hb hd hd1 (fixed r hr hs)
      (t:=B+2*δ+1) (by linarith only [hB,hd,bill_le ν c hc hb (fixed r hr hs)])
    rw [mass_fixed] at he
    have z := hL _ he
    rw [dual_linear, dual_linear] at z
    linarith only [z]
  let p (i : ι) := L ((1-δ) • Pi.single i 1, 0) / L (0,1)
  obtain ⟨a,ha⟩ := paid_min ν c hc hb p
  have z := hL _ (slack ν c hc hc0 hb hd hd1 a (t := bill ν c a+2*δ) (by linarith only [hd]))
  rw [dual_linear, dual_linear] at z
  have hp (m : ι → ℝ) : (∑ i, m i * p i) * L (0,1) =
      ∑ i, m i * L ((1-δ) • Pi.single i 1, 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold p
    rw [mul_assoc, div_mul_cancel₀ _ hl.ne']
  have hh := htest p
  rw [ha] at hh
  have ht := mul_le_mul_of_nonneg_right hh hl.le
  rw [add_mul,add_mul, hp,hp] at ht
  linarith only [ht,z]

end Separation
end ClockTransport
end
end

section
open MeasureTheory

noncomputable section
namespace ClockTransport

variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y]

theorem trim
    (ν : Measure Y) [IsProbabilityMeasure ν] (c : ι → Y → ℝ)
    (hc : ∀ i, Measurable (c i)) (hc0 : ∀ i y, 0 ≤ c i y)
    (hc1 : ∀ i y, c i y ≤ 1) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = 1) {δ : ℝ} (_hd : 0 < δ) (hd1 : δ < 1)
    (a : Alloc ι Y) (ha : ∀ i, (1 - δ) * r i < mass ν a i) :
    ∃ b : Alloc ι Y, (∀ i, mass ν b i = r i) ∧
      bill ν c b ≤ bill ν c a + δ := by
  classical
  have hδpos : 0 < 1 - δ := sub_pos.mpr hd1
  let m : ι → ℝ := fun i => mass ν a i
  have hm : ∀ i, 0 < m i := fun i =>
    lt_of_le_of_lt (mul_nonneg hδpos.le (hr i)) (ha i)
  let D : ι → ℝ := fun i => (1 - δ) * r i / m i
  have hD0 : ∀ i, 0 ≤ D i := fun i =>
    div_nonneg (mul_nonneg hδpos.le (hr i)) (hm i).le
  have hD1 : ∀ i, D i < 1 := fun i => by
    dsimp only [D]
    rw [div_lt_one (hm i)]
    exact ha i
  have hDle : ∀ i, D i ≤ 1 := fun i => (hD1 i).le
  have hDm : ∀ i, D i * m i = (1 - δ) * r i := fun i => by
    dsimp only [D]
    exact div_mul_cancel₀ _ (ne_of_gt (hm i))
  let S : Y → ℝ := fun y => ∑ j, D j * a.w j y
  have hSmeas : Measurable S := by
    have h := Finset.measurable_sum (s := (Finset.univ : Finset ι))
      (f := fun j y => D j * a.w j y) (fun j _ => measurable_const.mul (a.meas j))
    simpa [S] using h
  have hS0 : ∀ y, 0 ≤ S y := fun y =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hD0 j) (a.nn j y))
  have hS1 : ∀ y, S y ≤ 1 := fun y => by
    calc S y = ∑ j, D j * a.w j y := rfl
      _ ≤ ∑ j, 1 * a.w j y := Finset.sum_le_sum
            (fun j _ => mul_le_mul_of_nonneg_right (hDle j) (a.nn j y))
      _ = ∑ j, a.w j y := by simp
      _ = 1 := a.total y
  have hSint : Integrable S ν :=
    Integrable.of_bound hSmeas.aestronglyMeasurable 1 (ae_of_all ν fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS0 y)]
      exact hS1 y)
  have hIntS : ∫ y, S y ∂ν = 1 - δ := by
    calc ∫ y, S y ∂ν
        = ∫ y, (∑ j, D j * a.w j y) ∂ν := rfl
      _ = ∑ j, ∫ y, D j * a.w j y ∂ν :=
            integral_finsetSum (Finset.univ : Finset ι)
              (f := fun j y => D j * a.w j y)
              (fun j _ => (a.int ν j).const_mul (D j))
      _ = ∑ j, D j * ∫ y, a.w j y ∂ν := by
            apply Finset.sum_congr rfl
            intro j _
            rw [integral_const_mul]
      _ = ∑ j, D j * m j := rfl
      _ = ∑ j, (1 - δ) * r j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hDm j]
      _ = (1 - δ) * ∑ j, r j := by rw [Finset.mul_sum]
      _ = 1 - δ := by rw [hs]; ring
  have h1Sint : Integrable (fun y => 1 - S y) ν :=
    (integrable_const (1 : ℝ)).sub hSint
  have hInt1S : ∫ y, (1 - S y) ∂ν = δ := by
    have h1 : ∫ y, (1 : ℝ) ∂ν = 1 := by
      rw [integral_const, probReal_univ]
      simp
    rw [integral_sub (integrable_const (1 : ℝ)) hSint, h1, hIntS]
    ring
  let bW : ι → Y → ℝ := fun i y => D i * a.w i y + r i * (1 - S y)
  have hb_meas : ∀ i, Measurable (bW i) := fun i => by
    have h1 : Measurable (fun y => D i * a.w i y) := measurable_const.mul (a.meas i)
    have h2 : Measurable (fun y => r i * (1 - S y)) :=
      measurable_const.mul (measurable_const.sub hSmeas)
    exact h1.add h2
  have hb_nonneg : ∀ i y, 0 ≤ bW i y := fun i y => by
    have h1 : 0 ≤ 1 - S y := by linarith [hS1 y]
    exact add_nonneg (mul_nonneg (hD0 i) (a.nn i y)) (mul_nonneg (hr i) h1)
  have hb_total : ∀ y, ∑ i, bW i y = 1 := fun y => by
    have hsum : ∑ i, bW i y = S y + (∑ i, r i) * (1 - S y) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsum, hs]
    ring
  let b : Alloc ι Y := ⟨bW, hb_meas, hb_nonneg, hb_total⟩
  have hbmass : ∀ i, mass ν b i = r i := fun i => by
    have hIntDai : Integrable (fun y => D i * a.w i y) ν :=
      (a.int ν i).const_mul (D i)
    have hIntr1S : Integrable (fun y => r i * (1 - S y)) ν :=
      h1Sint.const_mul (r i)
    have hIntb : ∫ y, bW i y ∂ν = D i * m i + r i * δ := by
      calc ∫ y, bW i y ∂ν
          = ∫ y, (D i * a.w i y + r i * (1 - S y)) ∂ν := rfl
        _ = (∫ y, D i * a.w i y ∂ν) + (∫ y, r i * (1 - S y) ∂ν) :=
              integral_add hIntDai hIntr1S
        _ = D i * (∫ y, a.w i y ∂ν) + r i * (∫ y, (1 - S y) ∂ν) := by
              rw [integral_const_mul, integral_const_mul]
        _ = D i * m i + r i * δ := by
              rw [hInt1S]
              rfl
    change ∫ y, bW i y ∂ν = r i
    rw [hIntb, hDm i]
    ring
  let A : ι → ℝ := fun i => ∫ y, a.w i y * c i y ∂ν
  let B : ι → ℝ := fun i => ∫ y, (1 - S y) * c i y ∂ν
  have hA_nonneg : ∀ i, 0 ≤ A i := fun i =>
    integral_nonneg (fun y => mul_nonneg (a.nn i y) (hc0 i y))
  have hBint : ∀ i, Integrable (fun y => (1 - S y) * c i y) ν := fun i =>
    Integrable.of_bound ((measurable_const.sub hSmeas).mul (hc i)).aestronglyMeasurable 1
      (ae_of_all ν fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hS1 y]) (hc0 i y))]
      have h := mul_le_mul (by linarith [hS0 y] : 1 - S y ≤ 1) (hc1 i y)
        (hc0 i y) zero_le_one
      simpa using h)
  have hB_le : ∀ i, B i ≤ δ := fun i => by
    calc B i = ∫ y, (1 - S y) * c i y ∂ν := rfl
      _ ≤ ∫ y, (1 - S y) ∂ν := by
            apply integral_mono (hBint i) h1Sint
            intro y
            have h := mul_le_mul_of_nonneg_left (hc1 i y)
              (by linarith [hS1 y] : 0 ≤ 1 - S y)
            simpa using h
      _ = δ := hInt1S
  have hbill_i : ∀ i, ∫ y, bW i y * c i y ∂ν = D i * A i + r i * B i := fun i => by
    have hAcint : Integrable (fun y => a.w i y * c i y) ν :=
      a.int_mul ν i (hc i) (fun y => by
        rw [abs_of_nonneg (hc0 i y)]
        exact hc1 i y)
    have hDacint : Integrable (fun y => D i * (a.w i y * c i y)) ν :=
      hAcint.const_mul (D i)
    have hrScint : Integrable (fun y => r i * ((1 - S y) * c i y)) ν :=
      (hBint i).const_mul (r i)
    calc ∫ y, bW i y * c i y ∂ν
        = ∫ y, (D i * (a.w i y * c i y) + r i * ((1 - S y) * c i y)) ∂ν := by
            apply integral_congr_ae
            filter_upwards with y
            simp only [bW]
            ring
      _ = (∫ y, D i * (a.w i y * c i y) ∂ν) +
            (∫ y, r i * ((1 - S y) * c i y) ∂ν) :=
            integral_add hDacint hrScint
      _ = D i * A i + r i * B i := by
            rw [integral_const_mul, integral_const_mul]
  have hbill_b : bill ν c b = ∑ i, (D i * A i + r i * B i) := by
    show ∑ i, ∫ y, bW i y * c i y ∂ν = ∑ i, (D i * A i + r i * B i)
    exact Finset.sum_congr rfl (fun i _ => hbill_i i)
  have hsumD : ∑ i, D i * A i ≤ ∑ i, A i := by
    apply Finset.sum_le_sum
    intro i _
    calc D i * A i ≤ 1 * A i := mul_le_mul_of_nonneg_right (hDle i) (hA_nonneg i)
      _ = A i := one_mul _
  have hsumB : ∑ i, r i * B i ≤ δ := by
    calc ∑ i, r i * B i ≤ ∑ i, r i * δ := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hB_le i) (hr i)
      _ = (∑ i, r i) * δ := by rw [Finset.sum_mul]
      _ = δ := by rw [hs]; ring
  refine ⟨b, hbmass, ?_⟩
  calc bill ν c b = ∑ i, (D i * A i + r i * B i) := hbill_b
    _ = ∑ i, D i * A i + ∑ i, r i * B i := Finset.sum_add_distrib
    _ ≤ ∑ i, A i + δ := add_le_add hsumD hsumB
    _ = bill ν c a + δ := rfl

end ClockTransport
end
end

section
open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ClockTransport

theorem graph {ι X Y : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (x : ι → X) (a : Alloc ι Y) :
    ∃ γ : Measure (X × Y), IsProbabilityMeasure γ ∧
      (∀ F : X × Y → ℝ, Measurable F → (∀ p, |F p| ≤ 1) →
        (∫ p, F p ∂γ) = bill ν (fun i y => F (x i, y)) a) ∧
      (∀ F : X → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ p, F p.1 ∂γ) = ∑ i, mass ν a i * F (x i)) ∧
      (∀ F : Y → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ p, F p.2 ∂γ) = ∫ y, F y ∂ν) ∧
      (∀ P : X × Y → Prop, (∀ i, ∀ᵐ y ∂ν, P (x i, y)) → ∀ᵐ p ∂γ, P p) := by
  classical
  let μ : ι → Measure (X × Y) := fun i =>
    (ν.withDensity (fun y => ENNReal.ofReal (a.w i y))).map (fun y => (x i, y))
  have hμuniv : ∀ i, μ i Set.univ = ENNReal.ofReal (mass ν a i) := by
    intro i
    dsimp only [μ]
    rw [(measurableEmbedding_prodMk_left (x i)).map_apply _ _]
    rw [Set.preimage_univ]
    rw [withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (a.int ν i) (ae_of_all ν (a.nn i))]
    rfl
  have htotal : ∑ i, ∫ y, a.w i y ∂ν = 1 := by
    have h := (integral_finsetSum (μ := ν) (s := Finset.univ)
      (f := fun i y => a.w i y) (hf := fun i _ => a.int ν i)).symm
    simpa [a.total, integral_const] using h
  have hInt : ∀ (G : X × Y → ℝ), Measurable G → (∀ p, |G p| ≤ 1) →
      ∀ i, Integrable G (μ i) := by
    intro G hG hb i
    have : IsFiniteMeasure (μ i) := ⟨by rw [hμuniv i]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hG.aestronglyMeasurable 1
      (ae_of_all (μ i) fun p => by rw [Real.norm_eq_abs]; exact hb p)
  have heval : ∀ (G : X × Y → ℝ), Measurable G → (∀ p, |G p| ≤ 1) →
      ∫ p, G p ∂Measure.sum μ = ∑ i, ∫ y, a.w i y * G (x i, y) ∂ν := by
    intro G hG hb
    have hGint : ∀ i, Integrable G (μ i) := hInt G hG hb
    rw [Measure.sum_fintype]
    rw [integral_finsetSum_measure (s := Finset.univ) (μ := μ) (f := G)
      (hf := fun i _ => hGint i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [μ]
    rw [(measurableEmbedding_prodMk_left (x i)).integral_map G]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun y => ENNReal.ofReal (a.w i y))
      (f_meas := (a.meas i).ennreal_ofReal)
      (hf_lt_top := ae_of_all ν (fun y => ENNReal.ofReal_lt_top))
      (g := fun y => G (x i, y))]
    have hto : ∀ y, (ENNReal.ofReal (a.w i y)).toReal = a.w i y :=
      fun y => ENNReal.toReal_ofReal (a.nn i y)
    simp_rw [hto, smul_eq_mul]
  refine ⟨Measure.sum μ, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [hμuniv, mass]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (a.nn i))]
    rw [htotal]
    simp
  · intro F hF hb
    rw [heval F hF hb]
    rfl
  · intro F hF hb
    rw [heval (fun p => F p.1) (hF.comp measurable_fst) (fun p => hb p.1)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mass, integral_mul_const]
  · intro F hF hb
    rw [heval (fun p => F p.2) (hF.comp measurable_snd) (fun p => hb p.2)]
    have h := (integral_finsetSum (μ := ν) (s := Finset.univ)
      (f := fun i y => a.w i y * F y)
      (hf := fun i _ => a.int_mul ν i hF hb)).symm
    rw [h]
    apply integral_congr_ae
    exact ae_of_all ν (fun y => by
      dsimp only
      rw [← Finset.sum_mul, a.total y, one_mul])
  · intro P hP
    rw [Measure.ae_sum_iff]
    intro i
    dsimp only [μ]
    rw [(measurableEmbedding_prodMk_left (x i)).ae_map_iff]
    rw [ae_iff]
    exact (withDensity_absolutelyContinuous ν (fun y => ENNReal.ofReal (a.w i y)))
      (ae_iff.mp (hP i))

end ClockTransport
end
end

section
namespace WindowCoupling

private lemma card_filter_val_le {n m : ℕ} (hm : m < n) :
    (Finset.univ.filter (fun a : Fin n => (a : ℕ) ≤ m)).card = m + 1 := by
  have h : (Finset.univ.filter (fun a : Fin n => (a : ℕ) ≤ m))
      = (Finset.univ.filter (fun a : Fin n => (a : ℕ) < m + 1)) := by
    ext a
    simp
  rw [h, Fin.card_filter_val_lt]
  have hle : m + 1 ≤ n := Nat.succ_le_of_lt hm
  omega

private lemma exists_s_count {n : ℕ} {T : ℝ} {t : Fin n → ℝ} (hT : 0 ≤ T)
    (ht : StrictMono t) (htb : ∀ j, 0 < t j ∧ t j ≤ T) :
    ∀ k : ℕ, k ≤ n → ∃ s ∈ Set.Icc (0:ℝ) T,
      (Finset.univ.filter (fun a : Fin n => t a ≤ s)).card = k := by
  intro k hk
  cases k with
  | zero =>
      refine ⟨0, ⟨le_rfl, hT⟩, ?_⟩
      have hemp : (Finset.univ.filter (fun a : Fin n => t a ≤ (0:ℝ))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _
        exact not_le.mpr (htb a).1
      simp [hemp]
  | succ m =>
      have hm : m < n := by omega
      let b : Fin n := ⟨m, hm⟩
      refine ⟨t b, ⟨(htb b).1.le, (htb b).2⟩, ?_⟩
      have hval : (Finset.univ.filter (fun a : Fin n => t a ≤ t b))
          = (Finset.univ.filter (fun a : Fin n => (a : ℕ) ≤ m)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hle
          by_contra hgt
          have hltval : m < (a : ℕ) := by omega
          have hlt : b < a := by
            rw [Fin.lt_def]
            simpa [b] using hltval
          have h := ht hlt
          linarith
        · intro hle
          have hba : a ≤ b := by
            rw [Fin.le_def]
            simpa [b] using hle
          exact ht.monotone hba
      rw [hval, card_filter_val_le hm]

theorem timed {n : ℕ} (η : ℝ) (p : H n × H n) (T : ℝ) (hT : 0 ≤ T) (t : Fin n → ℝ)
    (ht : StrictMono t) (htb : ∀ j, 0 < t j ∧ t j ≤ T) :
    cost η p = sSup {v : ℝ | ∃ s ∈ Set.Icc (0:ℝ) T, ∃ i : ℕ,
      let j : Fin (n+1) := Fin.ofNat (n+1) ((Finset.univ.filter (fun a => t a ≤ s)).card)
      v = gap η p j i} := by
  unfold cost
  congr 1
  ext v
  constructor
  · rintro ⟨j, i, hv⟩
    rw [hv]
    obtain ⟨s, hs, hcnt⟩ := exists_s_count (n := n) hT ht htb j.val (by omega)
    refine ⟨s, hs, i, ?_⟩
    have hj : (Fin.ofNat (n+1) ((Finset.univ.filter (fun a => t a ≤ s)).card) : Fin (n+1)) = j := by
      rw [hcnt]
      exact Fin.ofNat_val_eq_self j
    dsimp only
    rw [hj]
  · rintro ⟨s, hs, rest⟩
    obtain ⟨i, hv⟩ := rest
    refine ⟨Fin.ofNat (n+1) ((Finset.univ.filter (fun a => t a ≤ s)).card), ?_⟩
    exact ⟨i, by simpa using hv⟩

private lemma exp_eq_tsum_div_real (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma nat_succ_mul_pow_div_factorial (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))
      = x * (x ^ n / (n.factorial : ℝ)) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_nat_mul_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * (x ^ n / (n.factorial : ℝ))) := by
  have hfun : (fun n : ℕ => (fun k : ℕ => (k : ℝ) * (x ^ k / (k.factorial : ℝ))) (n + 1))
      = fun n : ℕ => x * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact nat_succ_mul_pow_div_factorial x n
  have hg' : Summable (fun n : ℕ => (fun k : ℕ => (k : ℝ) * (x ^ k / (k.factorial : ℝ))) (n + 1)) := by
    rw [hfun]
    exact (Real.summable_pow_div_factorial x).mul_left x
  exact (summable_nat_add_iff 1).mp hg'

private lemma tsum_nat_mul_pow_div_factorial (x : ℝ) :
    (∑' n : ℕ, (n : ℝ) * (x ^ n / (n.factorial : ℝ))) = x * Real.exp x := by
  have hg := summable_nat_mul_pow_div_factorial x
  rw [hg.tsum_eq_zero_add]
  have hzero : ((0 : ℕ) : ℝ) * (x ^ 0 / ((0 : ℕ).factorial : ℝ)) = 0 := by norm_num
  rw [hzero, zero_add]
  have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      = fun n : ℕ => x * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact nat_succ_mul_pow_div_factorial x n
  rw [hfun]
  rw [tsum_mul_left]
  rw [exp_eq_tsum_div_real x]

theorem poisson (C R : ℝ) (f : ℕ → ℝ) (hn : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ C*(1+(n:ℝ))*R) (T : ℝ) (hT : 0 ≤ T) :
    let term := fun n : ℕ => Real.exp (-T) * T^n/(n.factorial:ℝ) * f n;
    Summable term ∧ (∑' n, term n) ≤ C*(1+T)*R := by
  dsimp only
  let s : ℕ → ℝ := fun n => T ^ n / (n.factorial : ℝ)
  let e : ℝ := Real.exp (-T)
  let term : ℕ → ℝ := fun n => e * s n * f n
  have hterm_eq : (fun n : ℕ => Real.exp (-T) * T^n/(n.factorial:ℝ) * f n) = term := by
    funext n
    simp only [term, s, e]
    ring
  rw [hterm_eq]
  have hs : Summable s := Real.summable_pow_div_factorial T
  have hg := summable_nat_mul_pow_div_factorial T
  have hts : (∑' n : ℕ, s n) = Real.exp T := by
    rw [exp_eq_tsum_div_real T]
  have htn : (∑' n : ℕ, (n : ℝ) * s n) = T * Real.exp T := by
    have := tsum_nat_mul_pow_div_factorial T
    simpa [s] using this
  have he_pos : 0 ≤ e := (Real.exp_pos _).le
  have hs_nonneg : ∀ n, 0 ≤ s n := by
    intro n
    apply div_nonneg (pow_nonneg hT n) (Nat.cast_nonneg _)
  have hw : Summable (fun n : ℕ => e * s n) := hs.mul_left e
  have h2 : Summable (fun n : ℕ => e * ((n : ℝ) * s n)) := hg.mul_left e
  have hB : Summable (fun n : ℕ => C * R * (e * s n + e * ((n : ℝ) * s n))) :=
    (hw.add h2).mul_left (C * R)
  have hterm_nonneg : ∀ n, 0 ≤ term n := by
    intro n
    exact mul_nonneg (mul_nonneg he_pos (hs_nonneg n)) (hn n)
  have hle : ∀ n, term n ≤ C * R * (e * s n + e * ((n : ℝ) * s n)) := by
    intro n
    have hwnn : 0 ≤ e * s n := mul_nonneg he_pos (hs_nonneg n)
    calc term n = (e * s n) * f n := rfl
      _ ≤ (e * s n) * (C*(1+(n:ℝ))*R) := mul_le_mul_of_nonneg_left (hb n) hwnn
      _ = C * R * (e * s n + e * ((n : ℝ) * s n)) := by ring
  have hterm_summable : Summable term := Summable.of_nonneg_of_le hterm_nonneg hle hB
  have htsum_le : (∑' n, term n) ≤ ∑' n, C * R * (e * s n + e * ((n : ℝ) * s n)) :=
    Summable.tsum_le_tsum hle hterm_summable hB
  have hB_tsum : (∑' n, C * R * (e * s n + e * ((n : ℝ) * s n)))
      = C * (1 + T) * R := by
    rw [tsum_mul_left]
    rw [Summable.tsum_add hw h2]
    rw [tsum_mul_left, tsum_mul_left]
    rw [hts, htn]
    have heT : e * Real.exp T = 1 := by
      rw [← Real.exp_add]
      have hzero : -T + T = 0 := by ring
      rw [hzero, Real.exp_zero]
    calc C * R * (e * Real.exp T + e * (T * Real.exp T))
        = C * R * ((e * Real.exp T) * (1 + T)) := by ring
      _ = C * R * (1 * (1 + T)) := by rw [heT]
      _ = C * (1 + T) * R := by ring
  rw [hB_tsum] at htsum_le
  exact ⟨hterm_summable, htsum_le⟩

end WindowCoupling
end

section
open MeasureTheory
open scoped Classical
noncomputable section
namespace WindowCoupling

variable {n : ℕ}

lemma meas_scaled (n : ℕ) (η : ℝ) : Measurable (scaled (n:=n) η) := by
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun x : H n => η * x j i)
  exact measurable_const.mul ((measurable_pi_apply (X:=fun _ : ℕ => ℝ) i).comp
    (measurable_pi_apply (X:=fun _ : Fin (n+1) => Y) j))

lemma ext_meas (n m : ℕ) : Measurable (fun x : Fin m → Y => extractPath n (List.ofFn x)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases h : j.val < m
  · simpa [extractPath,List.getElem?_ofFn,h] using
      (measurable_pi_apply (X := fun _ : Fin m => Y) (⟨j.val,h⟩ : Fin m))
  · simp [extractPath,h]

lemma ext_coord (n : ℕ) {m : ℕ} (x y : Fin m → Y) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j i, |x j i - y j i| ≤ r) (j : Fin (n+1)) (i : ℕ) :
    |extractPath n (List.ofFn x) j i - extractPath n (List.ofFn y) j i| ≤ r := by
  by_cases hj : j.val < m
  · simpa only [extractPath,List.getElem?_ofFn,dite_eq_left hj,Option.getD_some] using h ⟨j.val,hj⟩ i
  · simp [extractPath,hj,hr]

@[simp] lemma ext_exact (x : H n) : extractPath n (List.ofFn x) = x := by
  funext j
  simp only [extractPath,List.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]

lemma ext_scaled (η : ℝ) (z : List Y) :
    extractPath n (z.map (fun x i => η*x i)) = scaled η (extractPath n z) := by
  funext j i
  simp only [extractPath, scaled, List.getElem?_map]
  cases z[j.val]? <;> simp

lemma test_bound {ν : Measure (H n)} [IsProbabilityMeasure ν] {F : H n → ℝ}
    (hF : ∀ x, |F x| ≤ 1) : |∫ x, F x ∂ν| ≤ 1 := by
  exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all ν fun _ => abs_nonneg _) (integrable_const (1:ℝ)) (ae_of_all ν hF))).trans_eq
      (by simp)

lemma test_cost {ι : Type} [Fintype ι] [Nonempty ι] (ν : Measure (H n)) [IsProbabilityMeasure ν]
    (η : ℝ) (x : ι → H n) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) (B : ℝ)
    (htest : ∀ F : H n → ℝ, tests F →
      |(∑ i, r i * F (x i)) - ∫ y, F (scaled η y) ∂ν| ≤ B)
    (c : ι → H n → ℝ) (p : ι → ℝ) (F : H n → ℝ) (t : ℝ) (hf : tests F)
    (hfp : ∀ i, F (x i) + t ≤ p i)
    (he : ∀ y, F (scaled η y) + t = Finset.univ.inf' Finset.univ_nonempty (fun i => p i+c i y)) :
    (∫ y, Finset.univ.inf' Finset.univ_nonempty (fun i => p i+c i y) ∂ν) ≤ (∑ i, r i*p i)+B := by
  have hi : Integrable (fun y => F (scaled η y)) ν :=
    Integrable.of_bound (hf.1.comp (meas_scaled n η)).aestronglyMeasurable 1
      (ae_of_all ν fun y => (Real.norm_eq_abs _).trans_le (hf.2.1 _))
  have hu := (abs_le.mp (htest F hf)).1
  have hw : ∑ i, r i*(F (x i)+t) ≤ ∑ i, r i*p i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfp i) (hr i)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at hw
  rw [← funext he, integral_add hi (integrable_const t)]
  simp only [integral_const,probReal_univ,one_smul]
  linarith only [hu,hw]

end WindowCoupling
end
end

section
open MeasureTheory
noncomputable section

namespace WindowCoupling

/-- Bounded replacement for `cost`: take the supremum of `min 1 (gap ...)`
pointwise over all coordinates. -/
def clipped {n : ℕ} (η : ℝ) (p : H n × H n) : ℝ :=
  sSup {v : ℝ | ∃ j : Fin (n + 1), ∃ i : ℕ, v = min (1 : ℝ) (gap η p j i)}

lemma clipped_eq_iSup {n : ℕ} (η : ℝ) (p : H n × H n) :
    clipped η p =
      ⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap η p q.1 q.2) := by
  classical
  have hbS : BddAbove {v : ℝ |
      ∃ j : Fin (n + 1), ∃ i : ℕ, v = min (1 : ℝ) (gap η p j i)} :=
    ⟨1, by rintro v ⟨j, i, rfl⟩; exact min_le_left _ _⟩
  have hbR : BddAbove (Set.range (fun q : Fin (n + 1) × ℕ =>
      min (1 : ℝ) (gap η p q.1 q.2))) :=
    ⟨1, by rintro v ⟨q, rfl⟩; exact min_le_left _ _⟩
  unfold clipped
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨⟨0, Nat.succ_pos n⟩, 0, rfl⟩⟩
    · rintro v ⟨j, i, rfl⟩
      exact le_ciSup (f := fun q : Fin (n + 1) × ℕ =>
        min (1 : ℝ) (gap η p q.1 q.2)) hbR (j, i)
  · apply ciSup_le
    intro q
    exact le_csSup hbS ⟨q.1, q.2, rfl⟩

lemma clipped_meas {n : ℕ} (η : ℝ) : Measurable (clipped (n := n) η) := by
  have h : clipped (n := n) η = fun p : H n × H n =>
      ⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap η p q.1 q.2) := by
    funext p
    exact clipped_eq_iSup η p
  rw [h]
  apply Measurable.iSup
  intro q
  have hgap : Measurable (fun p : H n × H n => gap η p q.1 q.2) := by
    unfold gap
    have h1 : Measurable (fun p : H n × H n => p.1 q.1 q.2) := by
      have hf : Measurable (fun p : H n × H n => p.1 q.1) :=
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => Y) q.1).comp measurable_fst
      exact (measurable_pi_apply (X := fun _ : ℕ => ℝ) q.2).comp hf
    have h2 : Measurable (fun p : H n × H n => p.2 q.1 q.2) := by
      have hf : Measurable (fun p : H n × H n => p.2 q.1) :=
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => Y) q.1).comp measurable_snd
      exact (measurable_pi_apply (X := fun _ : ℕ => ℝ) q.2).comp hf
    exact (h1.sub (measurable_const.mul h2)).abs
  exact Measurable.min measurable_const hgap

lemma clipped_nn {n : ℕ} (η : ℝ) (p : H n × H n) : 0 ≤ clipped η p := by
  rw [clipped_eq_iSup]
  have hbR : BddAbove (Set.range (fun q : Fin (n + 1) × ℕ =>
      min (1 : ℝ) (gap η p q.1 q.2))) :=
    ⟨1, by rintro v ⟨q, rfl⟩; exact min_le_left _ _⟩
  have h0 : (0 : ℝ) ≤ min (1 : ℝ) (gap η p (⟨0, Nat.succ_pos n⟩) 0) :=
    le_min zero_le_one (abs_nonneg _)
  exact h0.trans (le_ciSup hbR (⟨0, Nat.succ_pos n⟩, 0))

lemma clipped_le {n : ℕ} (η : ℝ) (p : H n × H n) : clipped η p ≤ 1 := by
  rw [clipped_eq_iSup]
  apply ciSup_le
  intro q
  exact min_le_left _ _

lemma gap_le_one {n : ℕ} {η : ℝ} (he0 : 0 ≤ η) (he1 : η ≤ 1)
    {p : H n × H n} (hp : cube p.1 ∧ cube p.2)
    (j : Fin (n + 1)) (i : ℕ) : gap η p j i ≤ 1 := by
  obtain ⟨h10, h11⟩ := hp.1 j i
  obtain ⟨h20, h21⟩ := hp.2 j i
  have hηb0 : 0 ≤ η * p.2 j i := mul_nonneg he0 h20
  have hηb1 : η * p.2 j i ≤ 1 := by
    calc η * p.2 j i ≤ 1 * p.2 j i := mul_le_mul_of_nonneg_right he1 h20
      _ = p.2 j i := one_mul _
      _ ≤ 1 := h21
  unfold gap
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma clipped_eq {n : ℕ} {η : ℝ} (he : 0 ≤ η) (he1 : η ≤ 1)
    (p : H n × H n) (hp : cube p.1 ∧ cube p.2) :
    clipped η p = cost η p := by
  have hset : {v : ℝ | ∃ j : Fin (n + 1), ∃ i : ℕ,
      v = min (1 : ℝ) (gap η p j i)} =
      {v : ℝ | ∃ j : Fin (n + 1), ∃ i : ℕ, v = gap η p j i} := by
    ext v
    constructor
    · rintro ⟨j, i, rfl⟩
      exact ⟨j, i, min_eq_right (gap_le_one he he1 hp j i)⟩
    · rintro ⟨j, i, rfl⟩
      exact ⟨j, i, (min_eq_right (gap_le_one he he1 hp j i)).symm⟩
  unfold clipped cost
  rw [hset]

lemma clipped_one_self {n : ℕ} (x : H n) : clipped 1 (x, x) = 0 := by
  unfold clipped
  have hset : {v : ℝ | ∃ j : Fin (n + 1), ∃ i : ℕ,
      v = min (1 : ℝ) (gap 1 (x, x) j i)} = {0} := by
    ext v
    constructor
    · rintro ⟨j, i, rfl⟩
      simp [gap]
    · intro hv
      subst hv
      refine ⟨⟨0, Nat.succ_pos n⟩, 0, ?_⟩
      simp [gap]
  rw [hset, csSup_singleton]

lemma min_one_abs_sub_le (a b : ℝ) :
    |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max (1 : ℝ) a 1 b
  simpa using h

lemma clipped_scaled {n : ℕ} (η : ℝ) (x y : H n) :
    clipped 1 (x, scaled η y) = clipped η (x, y) := by
  simp only [clipped, gap, scaled, one_mul]

lemma clipped_one_lipschitz {n : ℕ} (x z z' : H n) {r : ℝ} (_hr : 0 ≤ r)
    (h : ∀ j i, |z j i - z' j i| ≤ r) :
    |clipped 1 (x, z) - clipped 1 (x, z')| ≤ r := by
  classical
  have hbR : BddAbove (Set.range (fun q : Fin (n + 1) × ℕ =>
      min (1 : ℝ) (gap 1 (x, z) q.1 q.2))) :=
    ⟨1, by rintro v ⟨q, rfl⟩; exact min_le_left _ _⟩
  have hbR' : BddAbove (Set.range (fun q : Fin (n + 1) × ℕ =>
      min (1 : ℝ) (gap 1 (x, z') q.1 q.2))) :=
    ⟨1, by rintro v ⟨q, rfl⟩; exact min_le_left _ _⟩
  rw [clipped_eq_iSup, clipped_eq_iSup]
  have hq (q : Fin (n+1) × ℕ) : |min (1 : ℝ) (gap 1 (x, z) q.1 q.2) -
      min (1 : ℝ) (gap 1 (x, z') q.1 q.2)| ≤ r := by
    refine (min_one_abs_sub_le _ _).trans ?_
    have hg : |gap 1 (x, z) q.1 q.2 - gap 1 (x, z') q.1 q.2| ≤
        |z q.1 q.2 - z' q.1 q.2| := by
      unfold gap
      have h0 := abs_abs_sub_abs_le_abs_sub
        (x q.1 q.2 - 1 * z q.1 q.2) (x q.1 q.2 - 1 * z' q.1 q.2)
      have heq : (x q.1 q.2 - 1 * z q.1 q.2) -
          (x q.1 q.2 - 1 * z' q.1 q.2) = -(z q.1 q.2 - z' q.1 q.2) := by
        ring
      rw [heq, abs_neg] at h0
      exact h0
    exact hg.trans (h q.1 q.2)
  apply abs_sub_le_iff.mpr
  constructor
  · have hmain :
        (⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z) q.1 q.2)) ≤
        (⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z') q.1 q.2)) + r := by
      apply ciSup_le
      intro q
      have hle : min (1 : ℝ) (gap 1 (x, z') q.1 q.2) ≤
          ⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z') q.1 q.2) :=
        le_ciSup hbR' q
      linarith [(abs_le.mp (hq q)).2]
    linarith only [hmain]
  · have hmain :
        (⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z') q.1 q.2)) ≤
        (⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z) q.1 q.2)) + r := by
      apply ciSup_le
      intro q
      have hle : min (1 : ℝ) (gap 1 (x, z) q.1 q.2) ≤
          ⨆ q : Fin (n + 1) × ℕ, min (1 : ℝ) (gap 1 (x, z) q.1 q.2) :=
        le_ciSup hbR q
      linarith [(abs_le.mp (hq q)).1]
    linarith

lemma finset_inf'_eq_neg_sup' {ι : Type*} (s : Finset ι) (H : s.Nonempty)
    (f : ι → ℝ) : s.inf' H f = - s.sup' H (fun i => - f i) := by
  apply le_antisymm
  · have h : s.sup' H (fun i => - f i) ≤ - s.inf' H f := by
      rw [Finset.sup'_le_iff]
      intro i hi
      have hle : s.inf' H f ≤ f i := Finset.inf'_le (s := s) f hi
      linarith
    linarith
  · apply Finset.le_inf' H f
    intro i hi
    have hle : - f i ≤ s.sup' H (fun i => - f i) :=
      Finset.le_sup' (fun i => - f i) hi
    linarith

lemma Finset.abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) {r : ℝ} (h : ∀ i ∈ s, |a i - b i| ≤ r) :
    |s.inf' hs a - s.inf' hs b| ≤ r := by
  apply abs_sub_le_iff.mpr
  constructor
  · obtain ⟨i0, hi0, hb⟩ := Finset.exists_mem_eq_inf' hs b
    have ha : s.inf' hs a ≤ a i0 := Finset.inf'_le (s := s) a hi0
    have hdiff : a i0 - b i0 ≤ r := (abs_le.mp (h i0 hi0)).2
    linarith
  · obtain ⟨i0, hi0, ha⟩ := Finset.exists_mem_eq_inf' hs a
    have hb : s.inf' hs b ≤ b i0 := Finset.inf'_le (s := s) b hi0
    have hdiff : -r ≤ a i0 - b i0 := (abs_le.mp (h i0 hi0)).1
    linarith

lemma envelope {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (η : ℝ) (x : ι → H n) (p : ι → ℝ) :
    ∃ (F : H n → ℝ) (t : ℝ), tests F ∧
      (∀ i, F (x i) + t ≤ p i) ∧
      (∀ y, F (scaled η y) + t =
        Finset.univ.inf' Finset.univ_nonempty (fun i => p i + clipped η (x i, y))) := by
  classical
  let t : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  let g : H n → ℝ := fun z =>
    Finset.univ.inf' Finset.univ_nonempty (fun i => p i + clipped 1 (x i, z))
  let F : H n → ℝ := fun z => g z - t
  refine ⟨F, t, ?_, ?_, ?_⟩
  · constructor
    · have hg : Measurable g := by
        have hgsup : g = fun z : H n =>
            - Finset.univ.sup' Finset.univ_nonempty
              (fun i => -(p i + clipped 1 (x i, z))) := by
          funext z
          exact finset_inf'_eq_neg_sup' Finset.univ Finset.univ_nonempty _
        have hsup_meas : Measurable (fun z : H n =>
            Finset.univ.sup' Finset.univ_nonempty
              (fun i => -(p i + clipped 1 (x i, z)))) := by
          have hrew : (fun z : H n =>
              Finset.univ.sup' Finset.univ_nonempty
                (fun i => -(p i + clipped 1 (x i, z)))) =
              Finset.univ.sup' Finset.univ_nonempty
                (fun i => fun z : H n => -(p i + clipped 1 (x i, z))) := by
            funext z
            rw [Finset.sup'_apply]
          rw [hrew]
          apply Finset.measurable_sup' Finset.univ_nonempty
          intro i hi
          have hci : Measurable (fun z : H n => clipped 1 (x i, z)) := by
            refine (clipped_meas (n := n) (1 : ℝ)).comp ?_
            exact measurable_const.prodMk measurable_id
          exact (measurable_const.add hci).neg
        rw [hgsup]
        exact hsup_meas.neg
      exact hg.sub measurable_const
    · constructor
      · intro z
        have hF : F z = g z - t := rfl
        have h0 : 0 ≤ F z := by
          rw [hF, sub_nonneg]
          dsimp [g, t]
          apply Finset.le_inf' Finset.univ_nonempty
          intro i hi
          have hpi : Finset.univ.inf' Finset.univ_nonempty p ≤ p i :=
            Finset.inf'_le (s := Finset.univ) p hi
          have hc : 0 ≤ clipped 1 (x i, z) := clipped_nn 1 (x i, z)
          linarith
        have h1 : F z ≤ 1 := by
          rw [hF]
          obtain ⟨i0, hi0, ht_eq⟩ :=
            Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty p
          have hg_le : g z ≤ p i0 + clipped 1 (x i0, z) :=
            Finset.inf'_le (s := Finset.univ)
              (fun i => p i + clipped 1 (x i, z)) hi0
          have hc_le : clipped 1 (x i0, z) ≤ 1 := clipped_le 1 (x i0, z)
          have ht_i0 : t = p i0 := by dsimp [t]; exact ht_eq
          have : g z ≤ t + 1 := by linarith
          linarith
        rw [abs_of_nonneg h0]
        exact h1
      · intro z z' r hr hdist
        have hF_eq : F z - F z' = g z - g z' := by dsimp [F]; ring
        rw [hF_eq]
        dsimp [g]
        apply Finset.abs_inf'_sub_inf'_le
        intro i hi
        have hlip : |clipped 1 (x i, z) - clipped 1 (x i, z')| ≤ r :=
          clipped_one_lipschitz (x i) z z' hr hdist
        have hdiff : |(p i + clipped 1 (x i, z)) -
            (p i + clipped 1 (x i, z'))| =
            |clipped 1 (x i, z) - clipped 1 (x i, z')| := by
          congr 1
          ring
        rw [hdiff]
        exact hlip
  · intro i
    have hFt : F (x i) + t = g (x i) := by dsimp [F]; ring
    rw [hFt]
    have hle : g (x i) ≤ p i + clipped 1 (x i, x i) :=
      Finset.inf'_le (s := Finset.univ)
        (fun k => p k + clipped 1 (x k, x i)) (Finset.mem_univ i)
    have hself : clipped 1 (x i, x i) = 0 := clipped_one_self (x i)
    simp only [hself, add_zero] at hle
    exact hle
  · intro y
    have hFt : F (scaled η y) + t = g (scaled η y) := by dsimp [F]; ring
    rw [hFt]
    dsimp [g]
    have hfun : (fun i : ι => p i + clipped 1 (x i, scaled η y)) =
        (fun i => p i + clipped η (x i, y)) := by
      funext i
      rw [clipped_scaled η (x i) y]
    rw [hfun]

end WindowCoupling
end
end

section
open MeasureTheory ClockTransport
open scoped Classical
noncomputable section
namespace WindowCoupling

/-- From the comparison of bounded path tests to an honest coupling. The cost is
clipped before forming a potential, not after integration. It agrees with the
original supremum on the almost sure joint support. -/
lemma couple {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (ν : Measure (H n)) [IsProbabilityMeasure ν] (hy : ∀ᵐ y ∂ν, cube y)
    (x : ι → H n) (hx : ∀ i, cube (x i)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = 1) {η B : ℝ} (he : 0 ≤ η) (he1 : η ≤ 1) (hB : 0 < B)
    (htest : ∀ F : H n → ℝ, tests F →
      |(∑ i, r i * F (x i)) - ∫ y, F (scaled η y) ∂ν| ≤ B) :
    ∃ γ : Measure (H n × H n), IsProbabilityMeasure γ ∧
      (∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ p, F p.1 ∂γ) = ∑ i, r i * F (x i) ∧ (∫ p, F p.2 ∂γ) = ∫ y, F y ∂ν) ∧
      (∀ᵐ p ∂γ, cube p.1 ∧ cube p.2) ∧ Integrable (cost η) γ ∧
      0 ≤ (∫ p, cost η p ∂γ) ∧ (∫ p, cost η p ∂γ) ≤ 4*B := by
  let c : ι → H n → ℝ := fun i y => clipped η (x i, y)
  have hc (i) : Measurable (c i) :=
    (clipped_meas η).comp (measurable_const.prodMk measurable_id)
  have hc0 (i y) : 0 ≤ c i y := clipped_nn _ _
  have hc1 (i y) : c i y ≤ 1 := clipped_le _ _
  have hd (p : ι → ℝ) : (∫ y, Finset.univ.inf' Finset.univ_nonempty
      (fun i => p i + c i y) ∂ν) ≤ (∑ i, r i*p i) + B := by
    obtain ⟨F,t,hf,hp,ht⟩ := envelope η x p
    exact test_cost ν η x r hr hs B htest c p F t hf hp ht
  let δ := min B (1/2)
  have hδ : 0 < δ := lt_min hB (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨a,ha,hm⟩ := Separation.affordable ν c hc hc0 hc1 r hr hs hB.le hd hδ hδ1
  obtain ⟨b,hm',hb⟩ := trim ν c hc hc0 hc1 r hr hs hδ hδ1 a hm
  obtain ⟨γ,hγ,hpay,hx',hy',hsup⟩ := ClockTransport.graph ν x b
  have hsupp := hsup (fun p => cube p.1 ∧ cube p.2)
    (fun i => hy.mono fun y h => ⟨hx i,h⟩)
  have heq : clipped η =ᵐ[γ] cost η := hsupp.mono fun p hp => clipped_eq he he1 p hp
  have hbnd (p : H n × H n) : |clipped η p| ≤ 1 :=
    (abs_of_nonneg (clipped_nn η p)).trans_le (clipped_le η p)
  have hi : Integrable (clipped η) γ :=
    Integrable.of_bound (clipped_meas η).aestronglyMeasurable 1
      (ae_of_all γ fun p => (Real.norm_eq_abs _).trans_le (hbnd p))
  refine ⟨γ,hγ,?_,hsupp,hi.congr heq,?_,?_⟩
  · intro F hf h
    refine ⟨?_,hy' F hf h⟩
    rw [hx' F hf h]
    simp only [hm']
  · rw [← integral_congr_ae heq]
    exact integral_nonneg (clipped_nn η)
  · rw [← integral_congr_ae heq,hpay _ (clipped_meas η) hbnd]
    change bill ν c b ≤ 4*B
    linarith only [ha,hb,show δ ≤ B from min_le_left _ _]

end WindowCoupling
end
end

section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion
open scoped Classical
noncomputable section
namespace WindowCoupling

abbrev WordIndex (d l n : ℕ) := Equiv.Perm (X d l) × (Fin n → E d l)

def weight (d l n : ℕ) (β : ℝ) (w : WordIndex d l n) : ℝ :=
  avgWeight d l β w.1 / ((d:ℝ)*V d l)^n

def trajectory (d l n : ℕ) (w : WordIndex d l n) : H n := fun j => ranks d l
  ((((List.finRange n).take j.val).map (fun i => step d l (w.2 i))).reverse.prod*w.1)

def physical (d l n : ℕ) (β : ℝ) (F : H n → ℝ) : ℝ := avg d l β (fun σ =>
  (∑ e : Fin n → E d l, F (fun j => ranks d l
    ((((List.finRange n).take j.val).map (fun i => step d l (e i))).reverse.prod*σ))) /
    ((d:ℝ)*V d l)^n)

lemma weight_nn (d l n : ℕ) {β : ℝ} (hb : 0 ≤ β) (w : WordIndex d l n) :
    0 ≤ weight d l n β w := div_nonneg (avgWeight_nonneg d l hb _) (by positivity)

lemma word_support (d l n : ℕ) (w : WordIndex d l n) : cube (trajectory d l n w) := by
  intro j i
  unfold trajectory ranks
  constructor
  · positivity
  · rw [div_le_one (Nat.cast_pos.mpr (V_pos d l))]
    norm_cast
    exact Finset.sup_le fun m hm => Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

lemma physical_expand (d l n : ℕ) (β : ℝ) (F : H n → ℝ) :
    physical d l n β F = ∑ w, weight d l n β w * F (trajectory d l n w) := by
  rw [physical, avg_eq_sum_avgWeight, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  change avgWeight d l β σ * ((∑ e : Fin n → E d l, F (trajectory d l n (σ,e))) /
    ((d:ℝ)*V d l)^n) = ∑ e : Fin n → E d l, (avgWeight d l β σ / ((d:ℝ)*V d l)^n) *
      F (trajectory d l n (σ,e))
  rw [← Finset.mul_sum]
  ring

lemma weight_total {d : ℕ} (hd : 3 ≤ d) (l n : ℕ) (β : ℝ) :
    ∑ w, weight d l n β w = 1 := by
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have ha := physical_expand d l n β (fun _ => 1)
  simp only [physical, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_E, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_mul, avg_const] at ha
  exact ha.symm.trans (div_self (by positivity))

lemma physical_bound {d l n : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 ≤ β)
    {F : H n → ℝ} (hf : ∀ z, |F z| ≤ 1) : |physical d l n β F| ≤ 1 := by
  rw [physical_expand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (weight_total hd l n β).le)
  refine Finset.sum_le_sum fun w _ => ?_
  rw [abs_mul, abs_of_nonneg (weight_nn d l n hb w)]
  exact mul_le_of_le_one_right (weight_nn d l n hb w) (hf _)

end WindowCoupling
end
end

section
open MeasureTheory
open scoped Classical
noncomputable section
namespace WindowCoupling

lemma all_times {d l : ℕ} (hd : 3 ≤ d) (β η C R : ℝ)
    (hz : 0 ≤ β) (he : 0 ≤ η) (he1 : η ≤ 1) (hC : 0 < C) (hR : 0 < R)
    (ideal : ∀ n, (H n → ℝ) → ℝ)
    (h : ∀ n, ∃ ρ : Measure (H n), IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, cube y) ∧
      (∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → (∫ y, F y ∂ρ) = ideal n F) ∧
      (∀ F : H n → ℝ, tests F → |physical d l n β F - ∫ y, F (scaled η y) ∂ρ| ≤
        C*(1+(n:ℝ))*R)) :
    ∃ γ : ∀ n, Measure (H n × H n),
      (∀ n, IsProbabilityMeasure (γ n) ∧
        (∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
          (∫ p, F p.1 ∂γ n) = physical d l n β F ∧ (∫ p, F p.2 ∂γ n) = ideal n F) ∧
        (∀ᵐ p ∂γ n, ∀ j i, p.1 j i ∈ Set.Icc (0:ℝ) 1 ∧ p.2 j i ∈ Set.Icc (0:ℝ) 1) ∧
        Integrable (cost η) (γ n) ∧ (∫ p, cost η p ∂γ n) ≤ 4*C*(1+(n:ℝ))*R ∧
        (∀ T : ℝ, 0 ≤ T → ∀ t : Fin n → ℝ, StrictMono t → (∀ j, 0 < t j ∧ t j ≤ T) →
          ∀ᵐ p ∂γ n, cost η p = sSup {v : ℝ | ∃ s ∈ Set.Icc (0:ℝ) T, ∃ i : ℕ,
            let j : Fin (n+1) := Fin.ofNat (n+1) ((Finset.univ.filter (fun a => t a ≤ s)).card)
            v = gap η p j i})) ∧
      ∀ T : ℝ, 0 ≤ T →
        let term := fun n : ℕ => Real.exp (-T)*T^n/(n.factorial:ℝ) * ∫ p, cost η p ∂γ n
        Summable term ∧ (∑' n, term n) ≤ 4*C*(1+T)*R := by
  have hu (n : ℕ) : ∃ γ : Measure (H n × H n), IsProbabilityMeasure γ ∧
      (∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) →
        (∫ p, F p.1 ∂γ) = physical d l n β F ∧ (∫ p, F p.2 ∂γ) = ideal n F) ∧
      (∀ᵐ p ∂γ, cube p.1 ∧ cube p.2) ∧ Integrable (cost η) γ ∧
      0 ≤ (∫ p, cost η p ∂γ) ∧ (∫ p, cost η p ∂γ) ≤ 4*C*(1+(n:ℝ))*R := by
    obtain ⟨ρ,hp,hs,hm,ht⟩ := h n
    have : Nonempty (WordIndex d l n) := ⟨1,fun _ => (0,⟨0,by omega⟩)⟩
    have hc := couple ρ hs (trajectory d l n) (word_support d l n)
      (weight d l n β) (weight_nn d l n hz) (weight_total hd l n β) he he1
      (by positivity : 0 < C*(1+(n:ℝ))*R)
    obtain ⟨γ,hγ,hmarg,hcube,hi,hn,hb⟩ := hc (fun F hf => by
      rw [← physical_expand]; exact ht F hf)
    refine ⟨γ,hγ,?_,hcube,hi,hn,hb.trans_eq (by ring)⟩
    intro F hf h1
    obtain ⟨hx,hy⟩ := hmarg F hf h1
    exact ⟨hx.trans (physical_expand _ _ _ _ _).symm,hy.trans (hm F hf h1)⟩
  choose γ hγ using hu
  refine ⟨γ,?_,?_⟩
  · intro n
    obtain ⟨hp,hm,hs,hi,_,hb⟩ := hγ n
    refine ⟨hp,hm,?_,hi,hb,?_⟩
    · exact hs.mono fun p hxy j i => ⟨hxy.1 j i,hxy.2 j i⟩
    · exact fun T hT t ht htb => ae_of_all _ fun p => timed η p T hT t ht htb
  · exact poisson (4*C) R (fun n => ∫ p, cost η p ∂γ n)
      (fun n => (hγ n).2.2.2.2.1) (fun n => (hγ n).2.2.2.2.2)

end WindowCoupling
end
end

section
open MeasureTheory ProbabilityTheory
open scoped Classical ProbabilityTheory
noncomputable section
namespace WindowCoupling

lemma measurable_cube (n : ℕ) : MeasurableSet {z : H n | cube z} := by
  simp only [cube, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
  have h : Measurable (fun z : H n => z j i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  exact h measurableSet_Icc

/-- Normalize a path kernel only on the support of the initial distribution. -/
lemma mix_law {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {n : ℕ} (κ : Kernel Θ (H n)) (L : (H n → ℝ) → Θ → ℝ)
    (h : ∀ᵐ θ ∂ν, IsProbabilityMeasure (κ θ) ∧ (∀ᵐ z ∂κ θ, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → (∫ z, F z ∂κ θ) = L F θ) :
    let ρ := κ ∘ₘ ν
    IsProbabilityMeasure ρ ∧ (∀ᵐ z ∂ρ, cube z) ∧
      ∀ F : H n → ℝ, Measurable F → (∀ z, |F z| ≤ 1) → (∫ z, F z ∂ρ) = ∫ θ, L F θ ∂ν := by
  have hprob : IsProbabilityMeasure (κ ∘ₘ ν) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    have hnorm : (fun x => κ x Set.univ) =ᵐ[ν] (fun _ => 1) :=
      h.mono fun _ hx => hx.1.measure_univ
    rw [lintegral_congr_ae hnorm]
    simp
  refine ⟨hprob,Measure.ae_comp_of_ae_ae (measurable_cube n) (h.mono fun _ hx => hx.2.1),?_⟩
  intro F hf h1
  have hi : Integrable F (κ ∘ₘ ν) := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h1 x))
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply]
  exact integral_congr_ae (h.mono fun _ hx => hx.2.2 F hf h1)

end WindowCoupling
end
end

section
open Filter Topology
namespace WindowCoupling

lemma positive_of_approx {Z a : ℕ → ℝ} (hZ : ∀ A, ∃ N, ∀ l ≥ N, A ≤ Z l)
    {r c L u : ℝ} (hr : 0 < r) (hc : 0 < c) {M N : ℕ}
    (ha : ∀ l ≥ M, c ≤ a l) (hb : ∀ l ≥ N, |a l-u| ≤ L*(Z l)^(-r)) : 0 < u := by
  have hz : Tendsto Z atTop atTop := tendsto_atTop.2 fun A =>
    eventually_atTop.2 (hZ A)
  have ht := ((tendsto_rpow_neg_atTop hr).comp hz).const_mul L
  rw [mul_zero] at ht
  obtain ⟨l,hlt,hm,hn⟩ := ((ht.eventually (gt_mem_nhds hc)).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop N))).exists
  change L*(Z l)^(-r) < c at hlt
  linarith only [ha l hm,(abs_le.mp (hb l hn)).2,hlt]

/-- The coefficient of 1/s absorbs both single-history comparisons. No loss
of a square root of the rate is needed. -/
lemma combine {J B I P L T R s w u v q η lam : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hJ : |J-B| ≤ (14*P+30)*w/s)
    (hI : |B-I| ≤ 40*w*(|η-u|+|lam-q|+1/s))
    (ht : |u-v| ≤ T*R) (hp : |v-η| ≤ L*R) (hl : |q-lam| ≤ 1/s + L*R) :
    |J-I| ≤ (14*(P+4)+59)*w/s + w*((40*(T+2*L))*R) := by
  have h1 : |η-u| ≤ T*R+L*R := by
    rw [abs_sub_comm]; exact (abs_sub_le u v η).trans (add_le_add ht hp)
  have h2 : |lam-q| ≤ 1/s + L*R := (abs_sub_comm _ _).trans_le hl
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add h1 h2) (1/s))
    (by positivity : 0 ≤ 40*w)
  refine (abs_sub_le J B I).trans ((add_le_add hJ (hI.trans h3)).trans ?_)
  have hx : 0 ≤ w/s := div_nonneg hw hs
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hx)).trans_eq (by ring)

end WindowCoupling
end
