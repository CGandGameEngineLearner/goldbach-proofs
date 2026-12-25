import Mathlib
import Conjectures.Goldbach.DswBreachCut.Reflection.Basic
import Conjectures.Goldbach.DswBreachCut.Reflection.Closure04
import Conjectures.Goldbach.DswBreachCut.Reflection.Final03
import Conjectures.Goldbach.DswBreachCut.Cusp.Selberg
import Conjectures.Goldbach.DswBreachCut.Cusp.Dispersion

-- Adapted from the verified proof by xiao-qiu-qiu, 4f319140d5.
-- Namespace and module paths changed for the progression bound.
-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.High
namespace BreachPort
section
namespace HighRatio

open Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {M D x y : F[X]}

noncomputable def leadUnit (M : F[X]) : F[X] := C M.leadingCoeff⁻¹

theorem leadUnit_unit (hm : M ≠ 0) : IsUnit (leadUnit M) :=
  Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hm)))

theorem normalized (hm : M ≠ 0) : normalize M = leadUnit M * M := by
  have h : (leadUnit M * M).Monic := by
    show (leadUnit M * M).leadingCoeff = 1
    rw [leadingCoeff_mul, leadUnit, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hm)]
  simpa only [normalize_mul, (normalize_eq_one.mpr (leadUnit_unit hm)), one_mul] using
    h.normalize_eq_self

noncomputable def e (ψ : AddChar F ℂ) (M x : F[X]) : ℂ :=
  residueChar F ψ (normalize M) (leadUnit M * x)

theorem e_monic (ψ : AddChar F ℂ) (hm : M.Monic) (x : F[X]) :
    e ψ M x = residueChar F ψ M x := by
  rw [e, hm.normalize_eq_self, leadUnit, hm.leadingCoeff, inv_one, map_one, one_mul]

theorem e_laurent (ψ : AddChar F ℂ) (hm : M ≠ 0) (x : F[X]) :
    e ψ M x = ψ ((atInfinity F x / atInfinity F M).coeff 1) := by
  rw [e, residueChar, residueCoeff_eq_laurent_atInfinity F (monic_normalize hm),
    normalized hm, map_mul, map_mul, mul_div_mul_left _ _ (atInfinity_ne_zero' (leadUnit_unit hm).ne_zero)]

theorem e_scale (ψ : AddChar F ℂ) (hm : M ≠ 0) (hd : D ≠ 0) (x : F[X]) :
    e ψ (M*D) (x*D) = e ψ M x := by
  rw [e_laurent ψ (mul_ne_zero hm hd), e_laurent ψ hm,
    map_mul, map_mul, mul_div_mul_right _ _ (atInfinity_ne_zero' hd)]

theorem e_add (ψ : AddChar F ℂ) (M x y : F[X]) :
    e ψ M (x+y) = e ψ M x * e ψ M y := by
  rw [e, mul_add, residueChar_add]
  rfl

theorem e_congr (ψ : AddChar F ℂ) (hm : M ≠ 0) (hd : M ∣ x-y) :
    e ψ M x = e ψ M y := by
  apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ (monic_normalize hm)
  rw [← mul_sub, normalized hm]
  exact mul_dvd_mul_left _ hd

theorem e_orthogonal [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hm : M ≠ 0) (x : F[X]) :
    (∑ b : V F M.natDegree, e ψ M (b.val*x)) =
      if M ∣ x then (Fintype.card F : ℂ)^M.natDegree else 0 := by
  have h : normalize M ∈ OddTwin.M F M.natDegree := ⟨monic_normalize hm, natDegree_normalize⟩
  have hd : normalize M ∣ leadUnit M*x ↔ M ∣ x := by
    rw [normalized hm, mul_dvd_mul_iff_left (leadUnit_unit hm).ne_zero]
  simp only [e, mul_left_comm (leadUnit M), sum_V_residueChar_eq_ite ψ hψ h, hd]

noncomputable def kl [Fintype F] (ψ : AddChar F ℂ) (M a b : F[X]) : ℂ :=
  polyKloostermanSum ψ (normalize M) (leadUnit M * a) (leadUnit M * b)

theorem kl_monic [Fintype F] (ψ : AddChar F ℂ) (hm : M.Monic) (a b : F[X]) :
    kl ψ M a b = polyKloostermanSum ψ M a b := by
  rw [kl, hm.normalize_eq_self, leadUnit, hm.leadingCoeff, inv_one, map_one, one_mul, one_mul]

theorem coprime_norm (hm : M ≠ 0) :
    IsCoprime x (normalize M) ↔ IsCoprime x M := by
  rw [normalized hm, IsCoprime.mul_right_iff]
  obtain ⟨d, hd⟩ := ((leadUnit_unit hm).dvd : leadUnit M ∣ (1 : F[X]))
  exact and_iff_right ⟨0, d, by rw [zero_mul, zero_add, mul_comm, ← hd]⟩

theorem modInv_norm (hm : M ≠ 0) (hx : IsCoprime x M) :
    M ∣ polyModInv (normalize M) x - polyModInv M x := by
  apply dvd_sub_polyModInv_of_mul_sub_one hx
  have hd := dvd_mul_polyModInv_sub_one ((coprime_norm hm).mpr hx)
  exact (show M ∣ normalize M by rw [normalized hm]; exact dvd_mul_left _ _).trans hd

end HighRatio
end

section
namespace HighRatio

variable {R : Type*} [CommRing R] [IsDomain R]
variable {A B L s u v i j x y : R}

def Pair (A B L s u v x y : R) : Prop :=
  A * x = B - s * u ∧ B * y = A + s * v ∧ s * L ∣ x * y - 1

theorem forward (hA : A ≠ 0) (hB : B ≠ 0)
    (hi : L*A ∣ i*u-1) (hj : L*B ∣ j*v-1) (h : L*A*B ∣ B*i-A*j-s) :
    ∃ x y, Pair A B L s u v x y := by
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨t, ht⟩ := h
  let x := j*u + L*B*(t*u-b)
  let y := i*v - L*A*(c+t*v)
  have hx : A*x = B-s*u := by
    dsimp only [x]
    linear_combination B * hb - u * ht
  have hy : B*y = A+s*v := by
    dsimp only [y]
    linear_combination A * hc + v * ht
  have hdet : B*v-A*u-s*u*v = L*A*B*(u*v*t-b*v+c*u) := by
    linear_combination u * v * ht - B * v * hb + A * u * hc
  refine ⟨x, y, hx, hy, u*v*t-b*v+c*u, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  calc
    _ = (A*x)*(B*y) - A*B := by ring
    _ = s*(B*v-A*u-s*u*v) := by rw [hx, hy]; ring
    _ = _ := by rw [hdet]; ring

theorem cross (hs : s ≠ 0) (hp : Pair A B L s u v x y) :
    ∃ t, x*v-u = B*L*t ∧ v-y*u = A*L*t := by
  obtain ⟨hx, hy, t, ht⟩ := hp
  refine ⟨t, ?_, ?_⟩
  · apply mul_left_cancel₀ hs
    linear_combination B * ht - x * hy - hx
  · apply mul_left_cancel₀ hs
    linear_combination A * ht - hy - y * hx

theorem units (hs : s ≠ 0) (hab : IsCoprime A B)
    (hp : Pair A B L s u v x y) (hu : IsCoprime u L) :
    IsCoprime u (L*A) ∧ IsCoprime v (L*B) := by
  obtain ⟨a, b, hh⟩ := hab
  obtain ⟨t, ht, _⟩ := cross hs hp
  have hv : IsCoprime v L := by
    obtain ⟨r, z, hz⟩ := hu
    exact ⟨r*x, z-r*B*t, by linear_combination hz + r * ht⟩
  have hua : IsCoprime u A :=
    ⟨b*s, a+b*x, by linear_combination hh + b * hp.1⟩
  have hvb : IsCoprime v B :=
    ⟨-a*s, b+a*y, by linear_combination hh + a * hp.2.1⟩
  exact ⟨hu.mul_right hua, hv.mul_right hvb⟩

theorem backward (hs : s ≠ 0) (hp : Pair A B L s u v x y)
    (hi : L*A ∣ i*u-1) (hj : L*B ∣ j*v-1) :
    L*A*B ∣ B*i-A*j-s := by
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨t, ht, _⟩ := cross hs hp
  have hv : IsCoprime (L*B) v := ⟨-c, j, by linear_combination hc⟩
  have hd : L*B ∣ i*x-j+s*L*b := by
    apply hv.dvd_of_dvd_mul_left
    refine ⟨i*t-c+b*y, ?_⟩
    linear_combination i * ht + hb - hc - L * b * hp.2.1
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, ?_⟩
  linear_combination A * ha - i * hp.1 + s * hb

theorem same_class {x' u' : R} (hs : s ≠ 0) (hA : A ≠ 0)
    (hx : A*x = B-s*u) (hx' : A*x' = B-s*u') :
    s*L ∣ x-x' ↔ L*A ∣ u-u' := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    apply mul_left_cancel₀ hs
    linear_combination hx - hx' - A * hc
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    apply mul_left_cancel₀ hA
    linear_combination hx - hx' - s * hc

omit [IsDomain R] in
theorem phase (hp : Pair A B L s u v x y) :
    s*(B*u-A*v) = B^2+A^2-A*B*(x+y) := by
  linear_combination B * hp.1 + A * hp.2.1

theorem same_pair {u' v' x' y' : R}
    (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hp : Pair A B L s u v x y) (hq : Pair A B L s u' v' x' y') :
    (s*L ∣ x-x' ∧ s*L ∣ y-y') ↔ (L*A ∣ u-u' ∧ L*B ∣ v-v') := by
  have hy : B*y = A - s*(-v) := by rw [hp.2.1]; ring
  have hy' : B*y' = A - s*(-v') := by rw [hq.2.1]; ring
  rw [same_class hs hA hp.1 hq.1, same_class hs hB hy hy']
  rw [show -v - -v' = -(v-v') by ring, dvd_neg]

def Shift (A B L s u v : R) : Prop :=
  ∃ i j, L*A ∣ i*u-1 ∧ L*B ∣ j*v-1 ∧ L*A*B ∣ B*i-A*j-s

def Ratio (A B L s x y : R) : Prop :=
  s*L ∣ x*y-1 ∧ ∃ u, A*x = B-s*u ∧ IsCoprime u L

theorem shift_iff (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hab : IsCoprime A B) :
    Shift A B L s u v ↔ ∃ x y, Pair A B L s u v x y ∧ IsCoprime u L := by
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    obtain ⟨x, y, hp⟩ := forward hA hB hi hj h
    obtain ⟨z, hz⟩ := hi
    exact ⟨x, y, hp, i, -A*z, by linear_combination hz⟩
  · rintro ⟨x, y, hp, hu⟩
    obtain ⟨⟨i, b, hi⟩, ⟨j, c, hj⟩⟩ := units hs hab hp hu
    have hi' : L*A ∣ i*u-1 := ⟨-b, by linear_combination hi⟩
    have hj' : L*B ∣ j*v-1 := ⟨-c, by linear_combination hj⟩
    exact ⟨i, j, hi', hj', backward hs hp hi' hj'⟩

omit [IsDomain R] in
theorem ratio_iff :
    Ratio A B L s x y ↔ ∃ u v, Pair A B L s u v x y ∧ IsCoprime u L := by
  constructor
  · rintro ⟨h, u, hx, hu⟩
    obtain ⟨t, ht⟩ := h
    refine ⟨u, A*L*t + u*y, ⟨hx, ?_, t, ht⟩, hu⟩
    linear_combination A * ht - y * hx
  · rintro ⟨u, v, hp, hu⟩
    exact ⟨hp.2.2, u, hp.1, hu⟩

omit [IsDomain R] in
theorem Shift.move {u' v' : R} (h : Shift A B L s u v)
    (hu : L*A ∣ u-u') (hv : L*B ∣ v-v') : Shift A B L s u' v' := by
  obtain ⟨i, j, hi, hj, ht⟩ := h
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  exact ⟨i, j, ⟨b-i*p, by linear_combination hb - i * hp⟩,
    ⟨c-j*q, by linear_combination hc - j * hq⟩, ht⟩

omit [IsDomain R] in
theorem Ratio.move {x' y' : R} (h : Ratio A B L s x y)
    (hx : s*L ∣ x-x') (hy : s*L ∣ y-y') : Ratio A B L s x' y' := by
  obtain ⟨⟨t, ht⟩, u, hu, b, c, hc⟩ := h
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨⟨t-p*y-q*x', ?_⟩, u+A*L*p, ?_, b, c-b*A*p, ?_⟩
  · linear_combination ht - y * hp - x' * hq
  · linear_combination hu - A * hp
  · linear_combination hc

end HighRatio
end

section
namespace HighCorner

def weight (a H r : ℝ) : ℝ :=
  min (4 * H) (min (2 * (a + H) - r) (max 0 (r + H - a)))

def gap (u v a s w : ℝ) : ℝ :=
  weight a (1 - u - v + s + w) (1 - u + w) -
    (a + 4 * (1 - u - v) - (1 - v) + w)

theorem ceiling_margins {u v a s w e : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hb : a + e ≤ 1 - v)
    (hl : 2 - 3 * u - v + e ≤ a)
    (hr : 2 * a + e ≤ 2 * (u + v - 1 / 2)) :
    e ≤ gap u v a s w := by
  unfold gap weight
  rw [le_sub_iff_add_le, le_min_iff, le_min_iff]
  refine ⟨by linarith, by linarith, ?_⟩
  exact le_trans (by linarith) (le_max_right _ _)

def usable (u v a e : ℝ) : Prop :=
  (1 - v) / 2 ≤ a ∧ a + e ≤ 1 - v ∧
    1 - u - v + e ≤ a ∧ 1 - v - a + e ≤ 1 - u ∧
    ∀ s w : ℝ, 0 ≤ s → 0 ≤ w → e ≤ gap u v a s w

theorem heavier {u v e a : ℝ}
    (he : 0 < e) (hu : 3 / 7 + e ≤ u) (huv : u ≤ v) (hv : 9 * v + 2 * u ≤ 5)
    (ha : (1 - v) / 2 ≤ a) (hb : a ≤ u + v - 1 / 2 - e) :
    usable u v a e := by
  refine ⟨ha, by linarith, by linarith, by linarith, fun s w hs hw => ?_⟩
  exact ceiling_margins hs hw (by linarith) (by linarith) (by linarith)

private theorem peel {m : Multiset ℝ} (hm : 0 < m.card) :
    ∃ a : ℝ, ∃ t : Multiset ℝ, m = a ::ₘ t := by
  induction m using Multiset.induction_on with
  | empty => simp at hm
  | @cons a t _ => exact ⟨a, t, rfl⟩

private theorem sum_nonneg {m : Multiset ℝ} (hm : ∀ a ∈ m, 0 ≤ a) : 0 ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_nonneg (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))

theorem split_even {u v e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100)
    (hu : 3 / 7 + e ≤ u) (huv : u ≤ v) (hv : 9 * v + 2 * u ≤ 5)
    (m : Multiset ℝ) (hm : m.sum = 1 - v)
    (hmin : ∀ a ∈ m, 1 - 2 * u - e ≤ a) (hpar : Even m.card) :
    (∃ A B : Multiset ℝ, m = A + B ∧ usable u v A.sum e) ∨
    (∃ z y : ℝ, m = {z, y} ∧ z ≤ y ∧
      1 - 2 * u - e ≤ z ∧ z ≤ 3 / 2 - u - 2 * v + e) := by
  have hpos : 0 < m.card := by
    by_contra! h
    have hz : m = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [hz, Multiset.sum_zero] at hm
    linarith
  obtain ⟨k, hk⟩ := hpar
  obtain ⟨x, m₁, rfl⟩ := peel hpos
  rw [Multiset.card_cons] at hk
  obtain ⟨y, m₂, rfl⟩ := peel (show 0 < m₁.card by omega)
  rw [Multiset.card_cons] at hk
  have hx := hmin x (by simp)
  have hy := hmin y (by simp)
  by_cases hempty : m₂ = 0
  · subst m₂
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hm
    rcases le_total x y with hxy | hyx
    · by_cases hx' : x ≤ 3 / 2 - u - 2 * v + e
      · exact Or.inr ⟨x, y, rfl, hxy, hx, hx'⟩
      left
      refine ⟨{y}, {x}, by simp [add_comm], ?_⟩
      rw [Multiset.sum_singleton]
      exact heavier he hu huv hv (by linarith) (by linarith)
    · by_cases hy' : y ≤ 3 / 2 - u - 2 * v + e
      · exact Or.inr ⟨y, x, Multiset.cons_swap _ _ _, hyx, hy, hy'⟩
      left
      refine ⟨{x}, {y}, by simp, ?_⟩
      rw [Multiset.sum_singleton]
      exact heavier he hu huv hv (by linarith) (by linarith)
  have hcard : 0 < m₂.card := Multiset.card_pos.mpr hempty
  obtain ⟨z, m₃, rfl⟩ := peel hcard
  rw [Multiset.card_cons] at hk
  obtain ⟨b, m₄, rfl⟩ := peel (show 0 < m₃.card by omega)
  have hz := hmin z (by simp)
  have hb := hmin b (by simp)
  have htail : 0 ≤ m₄.sum := sum_nonneg fun a ha =>
    le_trans (by linarith) (hmin a (by simp [ha]))
  simp only [Multiset.sum_cons] at hm
  have hxy : x ::ₘ y ::ₘ z ::ₘ b ::ₘ m₄ = (x ::ₘ y ::ₘ (0 : Multiset ℝ)) + (z ::ₘ b ::ₘ m₄) := by
    rw [Multiset.cons_add, Multiset.cons_add, zero_add]
  left
  rcases le_total (x + y) (z + (b + m₄.sum)) with h | h
  · refine ⟨z ::ₘ b ::ₘ m₄, x ::ₘ y ::ₘ 0, hxy.trans (add_comm _ _), ?_⟩
    simp only [Multiset.sum_cons]
    exact heavier he hu huv hv (by linarith) (by linarith)
  · refine ⟨x ::ₘ y ::ₘ 0, z ::ₘ b ::ₘ m₄, hxy, ?_⟩
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    exact heavier he hu huv hv (by linarith) (by linarith)

end HighCorner
end

section
namespace HighRatio

open Polynomial Finset
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

noncomputable def residues (M : F[X]) : Finset F[X] :=
  (univ : Finset (OddTwin.V F M.natDegree)).image Subtype.val

private theorem mem_residues {M r : F[X]} (h : M ≠ 0) :
    r ∈ residues M ↔ r.degree < M.degree := by
  rw [degree_eq_natDegree h, residues]
  constructor
  · intro hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact mem_degreeLT.mp x.property
  · intro hr
    exact mem_image.mpr ⟨⟨r, mem_degreeLT.mpr hr⟩, mem_univ _, rfl⟩

theorem residue_mem {M : F[X]} (h : M ≠ 0) (r : F[X]) :
    r % M ∈ residues M := (mem_residues h).mpr (degree_mod_lt r h)

omit [Fintype F] in
theorem residue_dvd (M r : F[X]) : M ∣ r - r % M := by
  have h : M * (r / M) + r % M = r := EuclideanDomain.div_add_mod r M
  exact ⟨r / M, by linear_combination -h⟩

theorem residue_ext {M f g : F[X]} (hm : M ≠ 0)
    (hf : f ∈ residues M) (hg : g ∈ residues M) (hd : M ∣ f - g) : f = g := by
  by_contra hne
  have hlt := max_lt ((mem_residues hm).mp hf) ((mem_residues hm).mp hg)
  exact (not_lt.mpr (degree_le_of_dvd hd (sub_ne_zero.mpr hne)))
    ((degree_sub_le _ _).trans_lt hlt)

private theorem residue_eq {M f g : F[X]} (hm : M ≠ 0)
    (hg : g ∈ residues M) (hd : M ∣ f - g) : f % M = g := by
  refine residue_ext hm (residue_mem hm f) hg ?_
  simpa using dvd_sub hd (residue_dvd M f)

omit [Fintype F] in
private theorem congr_of_eq {M f g : F[X]} (he : f % M = g % M) : M ∣ f - g := by
  have hf := residue_dvd M f
  rw [he] at hf
  simpa using dvd_sub hf (residue_dvd M g)

noncomputable def inversePairs (A B L s : F[X]) : Finset (F[X] × F[X]) :=
  ((residues (L*A)) ×ˢ (residues (L*B))).filter fun u => Shift A B L s u.1 u.2

noncomputable def ratioPairs (A B L s : F[X]) : Finset (F[X] × F[X]) :=
  ((residues (s*L)) ×ˢ (residues (s*L))).filter fun x => Ratio A B L s x.1 x.2

set_option maxHeartbeats 1000000 in
theorem sum_inverse_eq_sum_ratio {A B L s : F[X]}
    (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hab : IsCoprime A B)
    {E : Type*} [AddCommMonoid E] (φ ψ : F[X] → F[X] → E)
    (hφ : ∀ u v x y : F[X], Pair A B L s u v x y → IsCoprime u L →
      φ u v = ψ (x % (s*L)) (y % (s*L))) :
    (∑ p ∈ inversePairs A B L s, φ p.1 p.2) = ∑ q ∈ ratioPairs A B L s, ψ q.1 q.2 := by
  have hxs := mul_ne_zero hs hL
  have hua := mul_ne_zero hL hA
  have hvb := mul_ne_zero hL hB
  have hw (p : F[X] × F[X]) (hp : p ∈ inversePairs A B L s) :
      ∃ x y, Pair A B L s p.1 p.2 x y ∧ IsCoprime p.1 L :=
    (shift_iff hs hA hB hab).mp (mem_filter.mp hp).2
  choose x y hxy using hw
  refine sum_bij (fun p hp => (x p hp % (s*L), y p hp % (s*L))) ?_ ?_ ?_ ?_
  · intro p hp
    have hrat : Ratio A B L s (x p hp) (y p hp) :=
      ratio_iff.mpr ⟨p.1, p.2, hxy p hp⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨residue_mem hxs _, residue_mem hxs _⟩,
      hrat.move (residue_dvd _ _) (residue_dvd _ _)⟩
  · intro p hp q hq he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have h := (same_pair hs hA hB (hxy p hp).1 (hxy q hq).1).mp
      ⟨congr_of_eq he₁, congr_of_eq he₂⟩
    have h₁ := mem_product.mp (mem_filter.mp hp).1
    have h₂ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (residue_ext hua h₁.1 h₂.1 h.1) (residue_ext hvb h₁.2 h₂.2 h.2)
  · intro q hq
    have hmem := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨u, v, hp, hu⟩ := ratio_iff.mp (mem_filter.mp hq).2
    have hh : Shift A B L s u v := (shift_iff hs hA hB hab).mpr ⟨_, _, hp, hu⟩
    let p := (u % (L*A), v % (L*B))
    have hdiv₁ : L*A ∣ u-p.1 := residue_dvd _ _
    have hdiv₂ : L*B ∣ v-p.2 := residue_dvd _ _
    have hmem' : p ∈ inversePairs A B L s :=
      mem_filter.mpr ⟨mem_product.mpr ⟨residue_mem hua _, residue_mem hvb _⟩,
        hh.move hdiv₁ hdiv₂⟩
    have h := (same_pair hs hA hB hp (hxy p hmem').1).mpr ⟨hdiv₁, hdiv₂⟩
    exact ⟨p, hmem', Prod.ext (residue_eq hxs hmem.1 (dvd_sub_comm.mp h.1))
      (residue_eq hxs hmem.2 (dvd_sub_comm.mp h.2))⟩
  · intro p hp
    exact hφ p.1 p.2 _ _ (hxy p hp).1 (hxy p hp).2

end HighRatio
end

section
namespace HighCorner

open Finset

theorem fourth_weighted {ι : Type*} (I : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ I, f i * g i‖ ^ 4 ≤ (I.card : ℝ) ^ 3 * ∑ i ∈ I, ‖g i‖ ^ 4 := by
  have hsum : ‖∑ i ∈ I, f i * g i‖ ≤ ∑ i ∈ I, ‖g i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i hi)
  have hcs (b : ι → ℝ) : (∑ i ∈ I, b i) ^ 2 ≤ I.card * ∑ i ∈ I, b i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) b
  have h₂ : ‖∑ i ∈ I, f i * g i‖ ^ 2 ≤ I.card * ∑ i ∈ I, ‖g i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (hcs fun i => ‖g i‖)
  have h₄ := hcs fun i => ‖g i‖ ^ 2
  simp only [← pow_mul] at h₄
  calc
    _ = (‖∑ i ∈ I, f i * g i‖ ^ 2) ^ 2 := by ring
    _ ≤ (I.card * ∑ i ∈ I, ‖g i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
    _ = (I.card : ℝ) ^ 2 * (∑ i ∈ I, ‖g i‖ ^ 2) ^ 2 := by rw [mul_pow]
    _ ≤ (I.card : ℝ) ^ 2 * (I.card * ∑ i ∈ I, ‖g i‖ ^ 4) :=
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
    _ = _ := by ring

theorem fourth_sample {ι α : Type*} [Zero α] (I : Finset ι)
    (V M : Finset α) (U : α → Finset α) (row : α → α → α → ℂ)
    (c w : ι → α) (hV : 0 ∈ V)
    (hc : ∀ i ∈ I, c i ∈ M) (hw : ∀ i ∈ I, w i ∈ U (c i))
    (hi : ∀ i ∈ I, ∀ j ∈ I, c i = c j → w i = w j → i = j) :
    (∑ i ∈ I, ‖row 0 (c i) (w i)‖ ^ 4) ≤
      ∑ t ∈ V, ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4 := by
  classical
  let p : ι → Σ _ : α, α := fun i => ⟨c i, w i⟩
  have hp : Set.InjOn p I := by
    intro i h₁ j h₂ h
    exact hi i h₁ j h₂ (congrArg Sigma.fst h) (congrArg (fun a : Σ _ : α, α => a.2) h)
  have hsub : I.image p ⊆ M.sigma U := by
    intro a ha
    obtain ⟨i, h, rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨hc i h, hw i h⟩
  calc
    _ = ∑ a ∈ I.image p, ‖row 0 a.1 a.2‖ ^ 4 := (sum_image hp).symm
    _ ≤ ∑ a ∈ M.sigma U, ‖row 0 a.1 a.2‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ M, ∑ z ∈ U m, ‖row 0 m z‖ ^ 4 := by rw [sum_sigma]
    _ ≤ _ := single_le_sum (f := fun t => ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4)
      (fun _ _ => by positivity) hV

theorem weight_mul (a H r n : ℝ) (hn : 0 ≤ n) :
    weight (a*n) (H*n) (r*n) = n * weight a H r := by
  unfold weight
  rw [mul_min_of_nonneg _ _ hn, mul_min_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn]
  ring_nf

set_option maxHeartbeats 800000 in
theorem normalized_fourth {ι α : Type*} [Zero α] (I : Finset ι)
    (V M : Finset α) (U : α → Finset α) (row : α → α → α → ℂ)
    (c w : ι → α) (hV : 0 ∈ V)
    (hc : ∀ i ∈ I, c i ∈ M) (hw : ∀ i ∈ I, w i ∈ U (c i))
    (hi : ∀ i ∈ I, ∀ j ∈ I, c i = c j → w i = w j → i = j)
    (f : ι → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1)
    {q u v s l a e ε : ℝ} {n A H r : ℕ} (hq : 1 ≤ q)
    (ha : (A : ℝ) = a*n) (hH : (H : ℝ) = (1-u-v+s+l)*n)
    (hr : (r : ℝ) = (1-u+l)*n)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (huse : usable u v a e)
    (hsize : (I.card : ℝ) ≤ q ^ (((1-u)+(1-v)-a)*n))
    (hmom : (∑ t ∈ V, ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4) /
      q ^ (4*(A+H)+r+0) ≤ q ^ (ε*n-weight A H r)) :
    (‖∑ i ∈ I, f i * row 0 (c i) (w i)‖ / q^(n+H)) ^ 4 ≤ q ^ ((ε-e)*n) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hrow := (fourth_sample I V M U row c w hV hc hw hi).trans
    ((div_le_iff₀ (by positivity)).mp hmom)
  have hnorm := (fourth_weighted I f (fun i => row 0 (c i) (w i)) hf).trans
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3) hrow
      (by positivity) (by positivity))
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right hnorm (by positivity))
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast q (4*(A+H)+r+0),
    ← Real.rpow_natCast q (n+H), ← Real.rpow_mul_natCast hq0.le,
    ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_sub hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  rw [ha, hH, hr, weight_mul _ _ _ _ (Nat.cast_nonneg _)]
  have hg := mul_le_mul_of_nonneg_left (huse.2.2.2.2 s l hs hl) (Nat.cast_nonneg n)
  unfold gap at hg
  linarith only [hg]

end HighCorner
end

section
namespace HighRatio

open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {A B L s u v x y : F[X]}

private theorem phase_mod (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (p r : F[X]) (hp : Pair A B L s u v x y) :
    e ψ (s*L) (-(p*(x % (s*L)) + r*(y % (s*L)))) =
      e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)) := by
  have hred : e ψ (s*L) (-(p*(x % (s*L)) + r*(y % (s*L)))) =
      e ψ (s*L) (-(p*x+r*y)) := by
    apply e_congr ψ (mul_ne_zero hs hL)
    refine ⟨p*(x/(s*L))+r*(y/(s*L)), ?_⟩
    linear_combination -p * EuclideanDomain.div_add_mod x (s*L) -
      r * EuclideanDomain.div_add_mod y (s*L)
  rw [hred, ← e_scale ψ (mul_ne_zero hs hL) (mul_ne_zero hA hB), ← e_scale ψ (mul_ne_zero hL hA) (mul_ne_zero hs hB),
    ← e_scale ψ (mul_ne_zero hL hB) (mul_ne_zero hs hA),
    show s*L*(A*B) = s*L*A*B by ring, show L*A*(s*B) = s*L*A*B by ring,
    show L*B*(s*A) = s*L*A*B by ring, ← e_add, ← e_add]
  congr 1
  linear_combination -p*B * hp.1 - r*A * hp.2.1

theorem shift_poly :
    Shift A B L s u v ↔ IsCoprime u (L*A) ∧ IsCoprime v (L*B) ∧
      L*A*B ∣ s - B*polyModInv (L*A) u + A*polyModInv (L*B) v := by
  constructor
  · rintro ⟨i,j,hi,hj,ht⟩
    have hu : IsCoprime u (L*A) := by
      obtain ⟨b,hb⟩ := hi
      exact ⟨i,-b,by linear_combination hb⟩
    have hv : IsCoprime v (L*B) := by
      obtain ⟨c,hc⟩ := hj
      exact ⟨j,-c,by linear_combination hc⟩
    obtain ⟨b,hb⟩ := dvd_sub_polyModInv_of_mul_sub_one hu (mul_comm i u ▸ hi : L*A ∣ u*i-1)
    obtain ⟨c,hc⟩ := dvd_sub_polyModInv_of_mul_sub_one hv (mul_comm j v ▸ hj : L*B ∣ v*j-1)
    obtain ⟨t,ht⟩ := ht
    exact ⟨hu,hv,b-c-t,by linear_combination B * hb - A * hc - ht⟩
  · rintro ⟨hu,hv,t,ht⟩
    exact ⟨polyModInv (L*A) u, polyModInv (L*B) v,
      by rw [mul_comm (polyModInv _ _) u]; exact dvd_mul_polyModInv_sub_one hu,
      by rw [mul_comm (polyModInv _ _) v]; exact dvd_mul_polyModInv_sub_one hv,
      -t, by linear_combination -ht⟩

variable [Fintype F]

noncomputable def unitReps (M : F[X]) : Finset F[X] :=
  (residues M).filter fun x => IsCoprime x M

private theorem inverse_pairs_as_filter (A B L s : F[X]) :
    inversePairs A B L s = (unitReps (L*A) ×ˢ unitReps (L*B)).filter
      fun z => L*A*B ∣ s - B*polyModInv (L*A) z.1 + A*polyModInv (L*B) z.2 := by
  ext z
  simp only [inversePairs, unitReps, mem_filter, mem_product, shift_poly]
  tauto

theorem kl_sum (ψ : AddChar F ℂ) {M : F[X]} (hm : M ≠ 0) (p b : F[X]) :
    kl ψ M p b = ∑ u ∈ unitReps M,
      e ψ M (p*u+b*polyModInv M u) := by
  rw [kl, polyKloostermanSum, unitReps, residues, natDegree_normalize, sum_filter, sum_filter]
  rw [sum_image (show Set.InjOn (fun u : OddTwin.V F M.natDegree => u.val)
    (univ : Finset (OddTwin.V F M.natDegree)) from fun _ _ _ _ h => Subtype.ext h)]
  refine sum_congr rfl fun u _ => ?_
  simp only [coprime_norm hm]
  split
  · rename_i hu
    rw [mul_assoc (leadUnit M) p, mul_assoc (leadUnit M) b, ← mul_add]
    apply e_congr ψ hm
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right (modInv_norm hm hu) b
  · rfl

omit [Fintype F] in
private theorem factor_row (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0)
    (p r b : F[X]) :
    e ψ (L*A*B) (b*(s-B*polyModInv (L*A) u+A*polyModInv (L*B) v)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)) =
    e ψ (L*A*B) (b*s) *
      (e ψ (L*A) (p*u + -b*polyModInv (L*A) u) *
        e ψ (L*B) (-r*v + b*polyModInv (L*B) v)) := by
  rw [← e_scale ψ (mul_ne_zero hL hA) hB, ← e_scale ψ (mul_ne_zero hL hB) hA,
    ← e_scale ψ (mul_ne_zero hL hA) hB (p*u + -b*polyModInv (L*A) u),
    ← e_scale ψ (mul_ne_zero hL hB) hA (-r*v + b*polyModInv (L*B) v),
    show L*B*A = L*A*B by ring]
  simp only [← e_add]
  congr 1
  ring

set_option maxHeartbeats 1200000 in
theorem inverse_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (p r s : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ z ∈ inversePairs A B L s,
        e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2)) =
      ∑ b : V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) p (-b.val) * kl ψ (L*B) (-r) b.val) := by
  have hm := mul_ne_zero (mul_ne_zero hL hA) hB
  rw [inverse_pairs_as_filter, sum_filter, mul_sum]
  conv_rhs =>
    arg 2
    ext b
    rw [kl_sum ψ (mul_ne_zero hL hA), kl_sum ψ (mul_ne_zero hL hB), sum_mul_sum]
    simp only [mul_sum]
    rw [← sum_product']
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  simp only [← factor_row ψ hA hB hL, ← sum_mul, e_orthogonal ψ hψ hm]
  split <;> simp

theorem ratio_identity (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2))) =
    e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      ∑ z ∈ inversePairs A B L s, e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2) := by
  rw [mul_sum]
  symm
  exact sum_inverse_eq_sum_ratio hs hA hB hL hab
    (fun u v => e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)))
    (fun x y => e ψ (s*L) (-(p*x+r*y)))
    (fun _ _ _ _ h _ => (phase_mod ψ hA hB hL hs p r h).symm)

theorem inverse_identity (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (∑ z ∈ inversePairs A B L s, e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2)) =
    e ψ (s*L*A*B) (p*B^2+r*A^2) *
      ∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2)) := by
  rw [ratio_identity ψ hA hB hL hs hab, ← mul_assoc, ← e_add, add_neg_cancel]
  simp [e, OddTwin.Char3ReflectionEngine.residueChar_zero]

set_option maxHeartbeats 1200000 in
theorem ratio_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2))) =
    e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      ∑ b : V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) p (-b.val) * kl ψ (L*B) (-r) b.val) := by
  rw [ratio_identity ψ hA hB hL hs hab, mul_left_comm, inverse_fourier ψ hψ hA hB hL]

end HighRatio
end

section
namespace HighRatio

open Polynomial Finset OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {A B L s h M x y : F[X]}

noncomputable def dual (h M x : F[X]) := polyModInv M (h*x) % M

theorem dual_dvd (hh : IsCoprime h M) (hx : IsCoprime x M) :
    M ∣ h*x*dual h M x - 1 := by
  have hsub := dvd_mul_of_dvd_right (residue_dvd M (polyModInv M (h*x))) (h*x)
  rw [dual]
  convert dvd_sub (dvd_mul_polyModInv_sub_one (hh.mul_left hx)) hsub using 1
  ring

private theorem dual_coprime (hh : IsCoprime h M) (hx : IsCoprime x M) :
    IsCoprime (dual h M x) M := by
  obtain ⟨t,ht⟩ := dual_dvd hh hx
  exact ⟨h*x, -t, by linear_combination ht⟩

theorem dual_inv (hh : IsCoprime h M) (hx : IsCoprime x M) :
    M ∣ h * dual h M x - polyModInv M x := by
  apply dvd_sub_polyModInv_of_mul_sub_one hx
  rw [← mul_assoc, mul_comm x h]
  exact dual_dvd hh hx

variable [Fintype F]

private theorem dual_mem (hm : M ≠ 0) (hh : IsCoprime h M) (hx : x ∈ unitReps M) :
    dual h M x ∈ unitReps M :=
  mem_filter.mpr ⟨residue_mem hm _, dual_coprime hh (mem_filter.mp hx).2⟩

private theorem dual_twice (hm : M ≠ 0) (hh : IsCoprime h M) (hx : x ∈ unitReps M) :
    dual h M (dual h M x) = x := by
  have hd := dual_mem hm hh hx
  have hu := hh.mul_left (mem_filter.mp hd).2
  apply residue_ext hm (mem_filter.mp (dual_mem hm hh hd)).1 (mem_filter.mp hx).1
  apply hu.symm.dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := dual_dvd hh (mem_filter.mp hd).2
  obtain ⟨u,hu'⟩ := dual_dvd hh (mem_filter.mp hx).2
  exact ⟨t-u, by linear_combination ht - hu'⟩

noncomputable def originalPairs (A B L s h : F[X]) : Finset (F[X] × F[X]) :=
  ((unitReps (L*A)) ×ˢ (unitReps (L*B))).filter
    fun z => L*A*B ∣ h*(B*z.1-A*z.2)-s

private theorem dual_shift (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B))
    (hx : x ∈ unitReps (L*A)) (hy : y ∈ unitReps (L*B)) :
    Shift A B L s (dual h (L*A) x) (dual h (L*B) y) ↔ L*A*B ∣ h*(B*x-A*y)-s := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hx'' := dual_coprime hhA hx'
  have hy'' := dual_coprime hhB hy'
  constructor
  · intro ht
    have he₁ := dvd_sub_polyModInv_of_mul_sub_one hx''
      (show L*A ∣ dual h (L*A) x * (h*x) - 1 by
        rw [mul_comm (dual _ _ _)]; exact dual_dvd hhA hx')
    have he₂ := dvd_sub_polyModInv_of_mul_sub_one hy''
      (show L*B ∣ dual h (L*B) y * (h*y) - 1 by
        rw [mul_comm (dual _ _ _)]; exact dual_dvd hhB hy')
    obtain ⟨u,hu⟩ := he₁
    obtain ⟨v,hv⟩ := he₂
    obtain ⟨t,ht⟩ := (shift_poly.mp ht).2.2
    exact ⟨u-v-t, by linear_combination B * hu - A * hv - ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨h*x, h*y, dual_dvd hhA hx', dual_dvd hhB hy', t, by linear_combination ht⟩

set_option maxHeartbeats 1200000 in
theorem original_inverse (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0)
    (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B)) (s : F[X]) :
    (∑ z ∈ originalPairs A B L s h,
      e ψ (L*A) (polyModInv (L*A) z.1) * e ψ (L*B) (-polyModInv (L*B) z.2)) =
    ∑ z ∈ inversePairs A B L s, e ψ (L*A) (h*z.1) * e ψ (L*B) (-h*z.2) := by
  have hma := mul_ne_zero hL hA
  have hmb := mul_ne_zero hL hB
  let f := fun z : F[X] × F[X] => (dual h (L*A) z.1, dual h (L*B) z.2)
  have flip (z : F[X] × F[X]) (hx : z.1 ∈ unitReps (L*A)) (hy : z.2 ∈ unitReps (L*B)) :
      f (f z) = z := Prod.ext (dual_twice hma hhA hx) (dual_twice hmb hhB hy)
  refine sum_bij (fun z _ => f z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hxy,ht⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (dual_mem hma hhA hx)).1,
      (mem_filter.mp (dual_mem hmb hhB hy)).1⟩, (dual_shift hhA hhB hx hy).mpr ht⟩
  · intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp hb).1
    exact (flip a h₁ h₂).symm.trans ((congrArg f he).trans (flip b h₃ h₄))
  · intro z hz
    obtain ⟨hxy,ht⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hu,hv,_⟩ := shift_poly.mp ht
    have hx' : z.1 ∈ unitReps (L*A) := mem_filter.mpr ⟨hx,hu⟩
    have hy' : z.2 ∈ unitReps (L*B) := mem_filter.mpr ⟨hy,hv⟩
    have h₁ := dual_mem hma hhA hx'
    have h₂ := dual_mem hmb hhB hy'
    refine ⟨f z, mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, ?_⟩, flip z hx' hy'⟩
    apply (dual_shift hhA hhB h₁ h₂).mp
    rwa [dual_twice hma hhA hx', dual_twice hmb hhB hy']
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    symm
    refine congrArg₂ (· * ·) (e_congr ψ hma (dual_inv hhA (mem_filter.mp hx).2)) ?_
    apply e_congr ψ hmb
    obtain ⟨t,ht⟩ := dual_inv hhB (mem_filter.mp hy).2
    exact ⟨-t, by dsimp only [f]; linear_combination -ht⟩

noncomputable def ratioSet (A B L s : F[X]) : Finset F[X] :=
  (unitReps (s*L)).filter fun x => s ∣ B-A*x ∧ IsCoprime ((B-A*x)/s) L

private theorem ratio_mem (hs : s ≠ 0) (hp : (x,y) ∈ ratioPairs A B L s) :
    x ∈ ratioSet A B L s := by
  obtain ⟨hxy,⟨t,ht⟩,u,hu,hcop⟩ := mem_filter.mp hp
  have hx : IsCoprime x (s*L) := ⟨y,-t,by dsimp at ht; linear_combination ht⟩
  have he : B-A*x = s*u := by dsimp at hu; linear_combination -hu
  have hdiv : (B-A*x)/s = u := by
    apply mul_left_cancel₀ hs
    rw [EuclideanDomain.mul_div_cancel' hs (show s ∣ B-A*x from ⟨u, he⟩), he]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hxy).1,hx⟩, ⟨u, he⟩,
    by rw [hdiv]; exact hcop⟩

theorem ratio_single (ψ : AddChar F ℂ) (hs : s ≠ 0) (hL : L ≠ 0) (A B h : F[X]) :
    (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(h*z.1+h*z.2))) =
      ∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x)) := by
  have hm := mul_ne_zero hs hL
  have hinv (x y : F[X]) (hp : (x,y) ∈ ratioPairs A B L s) :
      s*L ∣ y - polyModInv (s*L) x :=
    dvd_sub_polyModInv_of_mul_sub_one (mem_filter.mp (mem_filter.mp (ratio_mem hs hp)).1).2
      (mem_filter.mp hp).2.1
  refine sum_bij (fun z _ => z.1) (fun z hz => ratio_mem hs hz) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hz ⟨w,v⟩ hw he
    change x = w at he
    subst w
    refine Prod.ext rfl (residue_ext hm (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hw).1).2 ?_)
    simpa using dvd_sub (hinv x y hz) (hinv x v hw)
  · intro x hx
    obtain ⟨hu,hd,hc⟩ := mem_filter.mp hx
    obtain ⟨hmx,hcop⟩ := mem_filter.mp hu
    have hrat : Ratio A B L s x (polyModInv (s*L) x) := by
      refine ⟨dvd_mul_polyModInv_sub_one hcop, (B-A*x)/s, ?_, hc⟩
      rw [EuclideanDomain.mul_div_cancel' hs hd]
      ring
    exact ⟨(x, polyModInv (s*L) x % (s*L)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hmx,residue_mem hm _⟩,
        hrat.move (by simp) (residue_dvd _ _)⟩, rfl⟩
  · rintro ⟨x,y⟩ hz
    apply e_congr ψ hm
    obtain ⟨t,ht⟩ := hinv x y hz
    exact ⟨-h*t, by dsimp only; linear_combination -h * ht⟩

theorem first_completion (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hL : L ≠ 0) (hs : s ≠ 0) (hab : IsCoprime A B)
    (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B)) :
    (∑ z ∈ originalPairs A B L s h,
      e ψ (L*A) (polyModInv (L*A) z.1) * e ψ (L*B) (-polyModInv (L*B) z.2)) =
    e ψ (s*L*A*B) (h*B^2+h*A^2) *
      ∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x)) := by
  rw [original_inverse ψ hA hB hL hhA hhB, inverse_identity ψ hA hB hL hs hab, ratio_single ψ hs hL]

theorem second_completion (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (h : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x))) =
    e ψ (s*L*A*B) (-(h*B^2+h*A^2)) *
      ∑ b : OddTwin.V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) h (-b.val) * kl ψ (L*B) (-h) b.val) := by
  rw [← ratio_single ψ hs hL, ratio_fourier ψ hψ hA hB hL hs hab]

end HighRatio
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Gram
namespace BreachPort
section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure
open FruitG1.Selberg

noncomputable section
namespace FruitG1.Gram

variable {F : Type} [Field F]

theorem lcm_dvd {L A B y : F[X]} (hl : L ≠ 0) (hab : IsCoprime A B) :
    L*A*B ∣ y ↔ L*A ∣ y ∧ L*B ∣ y := by
  constructor
  · intro h
    exact ⟨(dvd_mul_right (L*A) B).trans h,by
      rw [mul_right_comm] at h
      exact (dvd_mul_right (L*B) A).trans h⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨t,ht⟩ := (dvd_mul_right L A).trans ha
    rw [ht,mul_dvd_mul_iff_left hl] at ha hb
    rw [ht,mul_assoc,mul_dvd_mul_iff_left hl]
    exact hab.mul_dvd ha hb

theorem crt {L A B x y : F[X]} (hab : IsCoprime A B) (hxy : L ∣ x-y) :
    ∃ b : F[X], L*A ∣ b-x ∧ L*B ∣ b-y := by
  obtain ⟨u,v,h⟩ := hab
  obtain ⟨t,ht⟩ := hxy
  refine ⟨v*B*x+u*A*y,⟨-u*t,?_⟩,⟨v*t,?_⟩⟩
  · linear_combination x*h - u*A*ht
  · linear_combination y*h + v*B*ht

theorem lift_congr {D M x y f : F[X]} (he : M ∣ x-y) :
    D*M ∣ D^2*x-f ↔ D*M ∣ D^2*y-f := by
  have h : D*M ∣ D^2*x-f-(D^2*y-f) := by
    rw [show D^2*x-f-(D^2*y-f) = D*(D*(x-y)) by ring]
    exact mul_dvd_mul_left D (dvd_mul_of_dvd_right he D)
  exact ⟨fun ha => (dvd_sub_right ha).mp h, fun hb => (dvd_sub_left hb).mp h⟩

variable [Fintype F]

def fiber (D f M : F[X]) : Finset (V F M.natDegree) :=
  univ.filter fun x => D*M ∣ D^2*x.val-f

lemma compatible_fibers {D L A B f b : F[X]} (hd : D ≠ 0) (hl : L ≠ 0)
    (hab : IsCoprime A B)
    {x y : F[X]} (hx : L*A ∣ b-x) (hy : L*B ∣ b-y) :
    D*(L*A*B) ∣ D^2*b-f ↔ D*(L*A) ∣ D^2*x-f ∧ D*(L*B) ∣ D^2*y-f := by
  rw [← mul_assoc D,← mul_assoc D, lcm_dvd (mul_ne_zero hd hl) hab,
    mul_assoc D,mul_assoc D L B,lift_congr hx,lift_congr hy]

theorem sum_glue {D L A B : F[X]} (hd : D.Monic) (hl : L.Monic)
    (ha : A.Monic) (hb : B.Monic) (hab : IsCoprime A B) (f : F[X])
    (g : F[X] → F[X] → ℂ)
    (hg : ∀ x u v : F[X], L*A ∣ x-u → L*B ∣ x-v → g u v = g x x) :
    (∑ u ∈ fiber D f (L*A), ∑ v ∈ fiber D f (L*B),
      if L ∣ u.val-v.val then g u.val v.val else 0) =
    ∑ b ∈ fiber D f (L*A*B), g b.val b.val := by
  have hm := hl.mul ha
  have hn := hl.mul hb
  have hq := hm.mul hb
  rw [← sum_product',← sum_filter]
  symm
  let pair := fun b : V F (L*A*B).natDegree => (rep hm b.val,rep hn b.val)
  have hu (b : V F (L*A*B).natDegree) : L*A ∣ b.val-(pair b).1.val :=
    dvd_sub_comm.mp (rep_mod hm _)
  have hv (b : V F (L*A*B).natDegree) : L*B ∣ b.val-(pair b).2.val :=
    dvd_sub_comm.mp (rep_mod hn _)
  refine sum_bij (fun b _ => pair b) ?_ ?_ ?_ ?_
  · intro b h
    obtain ⟨h₁,h₂⟩ := (compatible_fibers hd.ne_zero hl.ne_zero hab
      (hu b) (hv b)).mp (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,
      mem_filter.mpr ⟨mem_univ _,h₂⟩⟩,?_⟩
    have hg₁ := (dvd_mul_right L A).trans (hu b)
    have hg₂ := (dvd_mul_right L B).trans (hv b)
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hg₂ hg₁
  · intro b _ c _ he
    apply eq_of_mod hq
    rw [lcm_dvd hl.ne_zero hab]
    have h₁ := hu b
    have h₂ := hv b
    rw [he] at h₁ h₂
    exact ⟨by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ (hu c),
      by simpa only [sub_sub_sub_cancel_right] using dvd_sub h₂ (hv c)⟩
  · rintro ⟨u,v⟩ hp
    obtain ⟨hmem,hxy⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hmem
    obtain ⟨x,hx,hy⟩ := crt hab hxy
    let b := rep hq x
    have hrep : L*A*B ∣ b.val-x := rep_mod _ _
    obtain ⟨hu',hv'⟩ := (lcm_dvd hl.ne_zero hab).mp hrep
    have hx' : L*A ∣ b.val-u.val := by
      simpa only [sub_add_sub_cancel] using dvd_add hu' hx
    have hy' : L*B ∣ b.val-v.val := by
      simpa only [sub_add_sub_cancel] using dvd_add hv' hy
    refine ⟨b,mem_filter.mpr ⟨mem_univ _,(compatible_fibers hd.ne_zero hl.ne_zero hab
      hx' hy').mpr ⟨(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩⟩,?_⟩
    exact Prod.ext (eq_of_mod hm (by
      simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hm b.val) hx'))
      (eq_of_mod hn (by simpa only [sub_add_sub_cancel] using dvd_add (rep_mod hn b.val) hy'))
  · intro b _
    exact (hg b.val _ _ (hu b) (hv b)).symm

theorem kl_congr {M : F[X]} (hm : M.Monic) (ψ : AddChar F ℂ) (h : F[X])
    {x y : F[X]} (he : M ∣ x-y) :
    polyKloostermanSum ψ M h (-x) = polyKloostermanSum ψ M h (-y) := by
  unfold polyKloostermanSum
  refine sum_congr rfl fun u _ => residueChar_eq_of_dvd_sub ψ hm ?_
  rw [add_sub_add_left_eq_sub,← sub_mul,neg_sub_neg]
  exact dvd_mul_of_dvd_left (dvd_sub_comm.mp he) _

end FruitG1.Gram
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin

namespace FruitG1.Gram

variable {F : Type} [Field F]

lemma divide_box {K x : F[X]} (hK : K ≠ 0) {k l : ℕ} (hx : x ∈ V F k)
    (hd : K ∣ x) (hk : k ≤ K.natDegree + l) :
    ∃ a : V F l, x = K*a.val := by
  obtain ⟨a,rfl⟩ := hd
  have ha : a ∈ V F l := by
    by_cases hh : a = 0
    · simp [hh]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hK hh),
      natDegree_mul hK hh] at hx
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hh]
    omega
  exact ⟨⟨a,ha⟩,rfl⟩

variable [Fintype F]

lemma first_coordinate {D N : F[X]} (hd : D.Monic) {m : ℕ} (f : V F m)
    (b : V F N.natDegree) (hb : b ∈ fiber D f.val N) :
    ∃ a : V F (m-D.natDegree), f.val = D*a.val := by
  have h : D ∣ D^2*b.val-f.val := (dvd_mul_right D N).trans (mem_filter.mp hb).2
  have hd' : D ∣ D^2*b.val := by rw [sq,mul_assoc]; exact dvd_mul_right _ _
  exact divide_box hd.ne_zero f.property ((dvd_sub_right hd').mp h) (by omega)

lemma second_coordinate {D N : F[X]} (hd : D.Monic) (hn : N.Monic)
    {m : ℕ} (hm : m ≤ (D*N).natDegree) (f : V F m) (b : V F N.natDegree)
    (hb : b ∈ fiber D f.val N) :
    ∃ x : V F D.natDegree, D^2*b.val-f.val = D*N*x.val := by
  let k := (D*N).natDegree + D.natDegree
  have hf : f.val ∈ V F k := by
    exact mem_degreeLT.mpr ((mem_degreeLT.mp f.property).trans_le (by
      exact_mod_cast hm.trans (Nat.le_add_right _ _)))
  have hb' : D^2*b.val ∈ V F k := by
    have h := Selberg.mul_mem (hd.pow 2) hn b
    have hk : (D^2*N).natDegree = k := by
      rw [(hd.pow 2).natDegree_mul hn,natDegree_pow]
      unfold k
      rw [hd.natDegree_mul hn]
      omega
    rwa [hk] at h
  exact divide_box (hd.mul hn).ne_zero ((V F k).sub_mem hb' hf) (mem_filter.mp hb).2 le_rfl

theorem fiber_card {D N : F[X]} (hd : D.Monic) (hn : N.Monic) {m : ℕ}
    (hm : m ≤ (D*N).natDegree) :
    (∑ f : V F m, (fiber D f.val N).card) ≤
      Fintype.card F ^ (max m ((D*N).natDegree / 2)) := by
  let S := (univ : Finset (V F m)).sigma fun f => fiber D f.val N
  have hmem (a : ↥S) : a.val.2 ∈ fiber D a.val.1.val N := (mem_sigma.mp a.property).2
  choose F₁ h₁ using fun a : ↥S => first_coordinate hd a.val.1 a.val.2 (hmem a)
  choose F₂ h₂ using fun a : ↥S => second_coordinate hd hn hm a.val.1 a.val.2 (hmem a)
  have hF (a b : ↥S) (he : F₁ a = F₁ b) : a.val.1 = b.val.1 := by
    apply Subtype.ext
    rw [h₁ a,h₁ b,he]
  have hS : S.card = ∑ f : V F m, (fiber D f.val N).card := by
    unfold S
    rw [card_sigma]
  rw [← hS,← Fintype.card_coe,hd.natDegree_mul hn]
  by_cases h : N.natDegree ≤ D.natDegree
  · have hi : Function.Injective (fun a : ↥S => (F₁ a,a.val.2)) := by
      rintro ⟨⟨f,x⟩,hf⟩ ⟨⟨g,y⟩,hg⟩ he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have hfg : f = g := hF _ _ he₁
      change x = y at he₂
      subst g y
      rfl
    apply (Fintype.card_le_of_injective _ hi).trans
    rw [Fintype.card_prod,card_V,card_V,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · have hi : Function.Injective (fun a : ↥S => (F₁ a,F₂ a)) := by
      intro a b he
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      have hfg := hF a b he₁
      have eq := h₂ a
      rw [he₂,hfg,← h₂ b,sub_left_inj] at eq
      have hxy : a.val.2 = b.val.2 :=
        Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hd.ne_zero) eq)
      apply Subtype.ext
      exact Sigma.ext hfg (heq_of_eq hxy)
    apply (Fintype.card_le_of_injective _ hi).trans
    rw [Fintype.card_prod,card_V,card_V,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end FruitG1.Gram
end

section
open scoped Classical Polynomial ComplexConjugate
open Finset Polynomial OddTwin OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open FruitG1.Selberg HighRatio

noncomputable section
namespace FruitG1.Gram

variable {F : Type} [Field F]

lemma shift_unit {L A B z x y : F[X]} (ha : A ≠ 0) (hb : B ≠ 0)
    (hab : IsCoprime A B) (h : Shift A B L z x y) : IsCoprime z (A*B) := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  obtain ⟨p,q,hp,hq,_⟩ := HighRatio.forward ha hb hi hj he
  obtain ⟨u,v,huv⟩ := hab
  refine IsCoprime.mul_right ⟨v*x,u+v*p,?_⟩ ⟨-u*y,v+u*q,?_⟩
  · linear_combination huv + v*hp
  · linear_combination huv + u*hq

variable [Fintype F]

lemma sum_small_box {M : F[X]} (hm : M.Monic) {m : ℕ} (h : m ≤ M.natDegree) (z : F[X]) :
    (∑ f : V F m, if M ∣ z-f.val then (1:ℂ) else 0) =
      if (Polynomial.modByMonic z M) ∈ V F m then (1:ℂ) else 0 := by
  have eq (f : V F m) : M ∣ z-f.val ↔ (Polynomial.modByMonic z M) = f.val := by
    have hf : f.val.degree < M.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      exact (mem_degreeLT.mp f.property).trans_le (by exact_mod_cast h)
    constructor
    · intro hd
      rw [modByMonic_eq_of_dvd_sub hm hd,(modByMonic_eq_self_iff hm).mpr hf]
    · intro he
      rw [← he]
      exact dvd_sub_comm.mp (dvd_modByMonic_sub _ _)
  simp_rw [eq]
  by_cases hx : (Polynomial.modByMonic z M) ∈ V F m
  · let f : V F m := ⟨_,hx⟩
    rw [ite_eq_left hx,sum_eq_single_of_mem f (mem_univ _),ite_eq_left (show (Polynomial.modByMonic z M) = f.val from rfl)]
    exact fun g _ hne => ite_eq_right fun he => hne (Subtype.ext he.symm)
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun f _ => ite_eq_right ?_
    intro he
    apply hx
    rw [he]
    exact f.property

theorem short_orthogonal {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {D N : F[X]} (hd : D.Monic) (hn : N.Monic) {k m : ℕ}
    (hk : (D*N).natDegree = k+m) (g : F[X] → ℂ) :
    (∑ s : V F k, ∑ b : V F N.natDegree, e ψ N (b.val*(s.val*D)) * g b.val) =
      (Fintype.card F:ℂ)^k * ∑ f : V F m, ∑ b ∈ fiber D f.val N, g b.val := by
  simp only [fiber,sum_filter]
  rw [sum_comm,sum_comm (s := (univ : Finset (V F m))),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he (s : V F k) : e ψ N (b.val*(s.val*D)) =
      residueChar F ψ (D*N) ((D^2*b.val)*s.val) := by
    rw [e_monic ψ hn,show D^2*b.val*s.val = D*(b.val*(s.val*D)) by ring,char_scale ψ hd hn]
  simp_rw [he]
  rw [← sum_mul,sum_V_residueChar_mul_eq_ite (show k ≤ k+m by omega) hψ (hd.mul hn) hk,
    Nat.add_sub_cancel_left]
  have hu := sum_small_box (hd.mul hn) (show m ≤ (D*N).natDegree by omega) (D^2*b.val)
  have hw := congrArg (fun u : ℂ => u*g b.val) hu
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at hw
  rw [hw]
  split <;> simp

lemma conjugate_kl (ψ : AddChar F ℂ) {Q : F[X]} (hq : Q.Monic) (h b : F[X]) :
    kl ψ Q (-h) b = conj (polyKloostermanSum ψ Q h (-b)) := by
  rw [kl_monic ψ hq]
  unfold polyKloostermanSum
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [OddTwin.Char3ReflectionEngine.conj_residueChar]
  congr 1
  ring

def shifted (ψ : AddChar F ℂ) (h L A B s : F[X]) : ℂ :=
  ∑ z ∈ inversePairs A B L s, e ψ (L*A) (h*z.1) * e ψ (L*B) (-h*z.2)

theorem shifted_empty {A B : F[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hab : IsCoprime A B)
    {z : F[X]} (hc : ¬ IsCoprime z (A*B)) (ψ : AddChar F ℂ) (h L : F[X]) :
    shifted ψ h L A B z = 0 := by
  unfold shifted
  exact sum_eq_zero fun _ ht => False.elim (hc (shift_unit ha hb hab (mem_filter.mp ht).2))

theorem shift_sum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {D L A B : F[X]} (hd : D.Monic) (hl : L.Monic) (ha : A.Monic) (hb : B.Monic)
    {k m : ℕ} (hk : (D*(L*A*B)).natDegree = k+m) (h : F[X]) :
    (Fintype.card F:ℂ)^(L*A*B).natDegree *
      (∑ s : V F k, shifted ψ h L A B (s.val*D)) =
    (Fintype.card F:ℂ)^k * ∑ f : V F m,
      ∑ b ∈ fiber D f.val (L*A*B), polyKloostermanSum ψ (L*A) h (-b.val) *
        conj (polyKloostermanSum ψ (L*B) h (-b.val)) := by
  rw [mul_sum,← short_orthogonal hψ hd ((hl.mul ha).mul hb) hk (fun b =>
    polyKloostermanSum ψ (L*A) h (-b) * conj (polyKloostermanSum ψ (L*B) h (-b)))]
  refine sum_congr rfl fun s _ => ?_
  rw [shifted,inverse_fourier ψ hψ ha.ne_zero hb.ne_zero hl.ne_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [kl_monic ψ (hl.mul ha),conjugate_kl ψ (hl.mul hb)]

end FruitG1.Gram
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3Prop26Closure
open FruitG1.Selberg HighRatio OddTwin.Char3ReflectionEngine

noncomputable section
namespace FruitG1.Gram

variable {F : Type} [Field F]

lemma cancel_mul (z : F[X]) {u : F[X]} (hu : u ≠ 0) : u*z/u = z := by
  apply mul_left_cancel₀ hu
  exact EuclideanDomain.mul_div_cancel' hu (dvd_mul_right u z)

lemma reduce_divisor {D R s t : F[X]} (hd : D.Monic) (hr : R.Monic) (hs : s ≠ 0) :
    (s*D ∣ t ∧ IsCoprime (t/(s*D)) R) ↔ s ∣ t ∧ content (D*R) (t/s) = D := by
  constructor
  · rintro ⟨⟨w,rfl⟩,hc⟩
    rw [cancel_mul _ (mul_ne_zero hs hd.ne_zero)] at hc
    rw [mul_assoc,cancel_mul _ hs]
    exact ⟨dvd_mul_right _ _,content_eq hd hr hc⟩
  · rintro ⟨⟨z,rfl⟩,he⟩
    rw [cancel_mul _ hs] at he
    obtain ⟨_,hz,u,v,h⟩ := content_spec (hd.mul hr) z
    rw [he] at hz h
    obtain ⟨w,rfl⟩ := hz
    rw [← mul_assoc,cancel_mul _ (mul_ne_zero hs hd.ne_zero)]
    refine ⟨dvd_mul_right _ _,u,v,?_⟩
    apply mul_left_cancel₀ hd.ne_zero
    linear_combination -h

lemma divisor_iff {L s D t : F[X]} (hl : L.Monic) (hs : s ≠ 0)
    (hD : D ∈ monicDivisors L) :
    (s*D ∣ t ∧ IsCoprime (t/(s*D)) (L/D)) ↔ s ∣ t ∧ content L (t/s) = D := by
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
  have hd := ((mem_monicDivisors_iff hl.ne_zero).mp hD).1
  rw [reduce_divisor hd hr hs, he]

variable [Fintype F]

def fullSet (A B L s : F[X]) : Finset F[X] :=
  (unitReps (s*L)).filter fun x => s ∣ B-A*x

theorem ratio_partition {L s : F[X]} (hl : L.Monic) (hs : s ≠ 0)
    (A B : F[X]) (g : F[X] → ℂ) :
    (∑ D ∈ monicDivisors L, ∑ x ∈ ratioSet A B (L/D) (s*D), g x) =
      ∑ x ∈ fullSet A B L s, g x := by
  have eq (D : F[X]) (hD : D ∈ monicDivisors L) :
      ratioSet A B (L/D) (s*D) =
        (fullSet A B L s).filter (fun x => content L ((B-A*x)/s) = D) := by
    obtain ⟨_,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
    ext x
    simp only [ratioSet,fullSet,mem_filter,divisor_iff hl hs hD,
      mul_assoc s D (L/D),he,and_assoc]
  refine (sum_congr rfl (fun D hD =>
    congrArg (fun T => ∑ x ∈ T, g x) (eq D hD))).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem _ (content_spec hl ((B-A*x)/s)).1,ite_eq_left rfl]
  exact fun D _ hD => ite_eq_right (Ne.symm hD)

def phaseSum (ψ : AddChar F ℂ) (h L A B s : F[X]) : ℂ :=
  e ψ (s*L*A*B) (h*B^2+h*A^2) *
    ∑ x ∈ fullSet A B L s, e ψ (s*L) (-h*(x+polyModInv (s*L) x))

theorem sum_all_divisors {L A B s : F[X]} (hl : L.Monic) (ha : A ≠ 0)
    (hb : B ≠ 0) (hab : IsCoprime A B) (hs : s ≠ 0) (ψ : AddChar F ℂ) (h : F[X]) :
    (∑ D ∈ monicDivisors L, ∑ z ∈ inversePairs A B (L/D) (s*D),
      e ψ (L/D*A) (h*z.1) * e ψ (L/D*B) (-h*z.2)) =
      phaseSum ψ h L A B s := by
  rw [phaseSum,← ratio_partition hl hs, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have hd := ((mem_monicDivisors_iff hl.ne_zero).mp hD).1
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hl hD
  have hs' := mul_ne_zero hs hd.ne_zero
  rw [inverse_identity ψ ha hb hr.ne_zero hs' hab,ratio_single ψ hs' hr.ne_zero,
    mul_assoc s D (L/D),he]

end FruitG1.Gram
end
end
end BreachPort

-- Adapted from Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Collapse
namespace BreachPort
section
section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine
open FruitG1.Dispersion

noncomputable section
namespace FruitG1.Collapse

variable {F : Type} [Field F] {H j z r : ℕ}

abbrev Sample (F : Type) [Field F] (H j : ℕ) :=
  (V F H × V F H) × (V F j × F[X])

def det (P R : F[X]) (x : V F H × V F H) : F[X] :=
  delta P R x.1.val x.2.val

def factor (x : Sample F H j) : F[X] := x.2.1.val / x.2.2

def value (P R : F[X]) (x : Sample F H j) : F[X] :=
  (det P R x.1 / x.2.2) * factor x

structure Valid (P R : F[X]) (r : ℕ) (x : Sample F H j) : Prop where
  dn : det P R x.1 ≠ 0
  bn : x.2.1.val ≠ 0
  monic : x.2.2.Monic
  deg : x.2.2.natDegree = r
  first : x.2.2 ∣ det P R x.1
  second : x.2.2 ∣ x.2.1.val

lemma det_injective {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z) :
    Function.Injective (det (H := H) P.val R.val) := by
  intro x y he
  unfold det delta at he
  have h : (x.1.val-y.1.val)*R.val = (x.2.val-y.2.val)*P.val := by
    linear_combination he
  have hd : P.val ∣ x.1.val-y.1.val := hc.dvd_of_dvd_mul_right
    (by rw [h];exact dvd_mul_left _ _)
  have hx : x.1.val-y.1.val = 0 := by
    by_contra hn
    have ht := mem_degreeLT.mp ((V F H).sub_mem x.1.property y.1.property)
    rw [← natDegree_lt_iff_degree_lt hn] at ht
    have hl := natDegree_le_of_dvd hd hn
    rw [P.property.2] at hl
    exact ht.not_ge (hz.trans hl)
  have hy : x.2.val-y.2.val = 0 := by
    rw [hx,zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right P.property.1.ne_zero
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hx)) (Subtype.ext (sub_eq_zero.mp hy))

lemma det_degree {P R : M F z} (x : V F H × V F H) (hx : det P.val R.val x ≠ 0) :
    (det P.val R.val x).natDegree < H+z := by
  have muldeg (A : M F z) (t : V F H) : (t.val*A.val).degree < ((H+z:ℕ):WithBot ℕ) := by
    rw [degree_mul,degree_eq_natDegree A.property.1.ne_zero,A.property.2,Nat.cast_add]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot (mem_degreeLT.mp t.property)
  rw [natDegree_lt_iff_degree_lt hx]
  exact (degree_sub_le _ _).trans_lt (max_lt (muldeg R x.1) (muldeg P x.2))

lemma div_ne {u D : F[X]} (hu : u ≠ 0) (hd : D ∣ u) (hD : D.Monic) : u / D ≠ 0 := by
  intro he
  have h := EuclideanDomain.mul_div_cancel' hD.ne_zero hd
  rw [he,mul_zero] at h
  exact hu h.symm

lemma div_lt {u D : F[X]} {m : ℕ} (hu : u ≠ 0) (hd : D ∣ u)
    (hD : D.Monic) (hl : u.natDegree < m) : (u/D).natDegree + D.natDegree < m := by
  rw [add_comm,← natDegree_mul hD.ne_zero (div_ne hu hd hD),
    EuclideanDomain.mul_div_cancel' hD.ne_zero hd]
  exact hl

namespace Valid

variable {P R : F[X]} {x : Sample F H j}

lemma value_ne (hx : Valid P R r x) : value P R x ≠ 0 :=
  mul_ne_zero (div_ne hx.dn hx.first hx.monic) (div_ne hx.bn hx.second hx.monic)

lemma factor_spec (hx : Valid P R r x) :
    x.2.2*factor x = x.2.1.val :=
  EuclideanDomain.mul_div_cancel' hx.monic.ne_zero hx.second

lemma factor_lt (hx : Valid P R r x) : (factor x).natDegree + r < j := by
  have hl := mem_degreeLT.mp x.2.1.property
  rw [← natDegree_lt_iff_degree_lt hx.bn] at hl
  rw [← hx.deg]
  exact div_lt hx.bn hx.second hx.monic hl

lemma value_lt {P R : M F z} (hx : Valid P.val R.val r x) :
    (value P.val R.val x).natDegree < H+z+j-2*r := by
  have hl := div_lt hx.dn hx.first hx.monic (det_degree x.1 hx.dn)
  rw [hx.deg] at hl
  have hb := hx.factor_lt
  rw [value,natDegree_mul (div_ne hx.dn hx.first hx.monic)
    (show factor x ≠ 0 from div_ne hx.bn hx.second hx.monic)]
  omega

lemma divisor (hx : Valid P R r x) :
    normalize (factor x) ∈ monicDivisors (value P R x) := by
  apply (mem_monicDivisors_iff hx.value_ne).mpr
  exact ⟨monic_normalize (div_ne hx.bn hx.second hx.monic),
    (normalize_associated _).dvd.trans (dvd_mul_left _ _)⟩

lemma ext {y : Sample F H j} (hx : Valid P R r x) (hy : Valid P R r y)
    (hi : Function.Injective (det (H := H) P R)) (hd : x.2.2 = y.2.2)
    (hf : factor x = factor y) (he : value P R x = value P R y) : x = y := by
  have hb : x.2.1 = y.2.1 := by
    apply Subtype.ext
    rw [← hx.factor_spec,← hy.factor_spec,hd,hf]
  rw [value,value,hd,hf] at he
  have ht := mul_right_cancel₀ (show factor y ≠ 0 from div_ne hy.bn hy.second hy.monic) he
  have hx' := EuclideanDomain.mul_div_cancel' hx.monic.ne_zero hx.first
  rw [hd,ht,EuclideanDomain.mul_div_cancel' hy.monic.ne_zero hy.first] at hx'
  exact Prod.ext (hi hx'.symm) (Prod.ext hb hd)

end Valid

variable [Fintype F]

def box (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset F[X] :=
  (univ : Finset (V F m)).image Subtype.val

lemma mem_box {f : F[X]} {m : ℕ} : f ∈ box F m ↔ f ∈ V F m := by
  simp [box]

lemma card_box (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (box F m).card = Fintype.card F^m := by
  rw [box,card_image_of_injective _ Subtype.val_injective,card_univ,card_V]

lemma count_fixed {P R : F[X]} (S : Finset (Sample F H j))
    (hs : ∀ x ∈ S, Valid P R r x) (x : Sample F H j) :
    (S.filter (fun y => y.1 = x.1)).card ≤
      (monicDivisors (det P R x.1)).card * Fintype.card F^(j-r) := by
  rw [← card_box F (j-r),← card_product]
  refine card_le_card_of_injOn (fun y => (y.2.2, factor y)) ?_ ?_
  · intro y hy
    obtain ⟨h₁,he⟩ := mem_filter.mp hy
    have h := hs y h₁
    rw [← he]
    refine mem_product.mpr ⟨(mem_monicDivisors_iff h.dn).mpr ⟨h.monic,h.first⟩,
      mem_box.mpr ?_⟩
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt
      (show factor y ≠ 0 from div_ne h.bn h.second h.monic)]
    have := h.factor_lt
    omega
  · intro u hu v hv he
    obtain ⟨hu',eu⟩ := mem_filter.mp hu
    obtain ⟨hv',ev⟩ := mem_filter.mp hv
    obtain ⟨hd,hf⟩ := Prod.mk.inj he
    refine Prod.ext (eu.trans ev.symm) (Prod.ext (Subtype.ext ?_) hd)
    rw [← (hs u hu').factor_spec,← (hs v hv').factor_spec,hd,hf]

theorem count_samples {P R : M F z} (S : Finset (Sample F H j))
    (hs : ∀ x ∈ S, Valid P.val R.val r x) {B : ℕ}
    (hb : ∀ f : F[X], f ≠ 0 → f.natDegree ≤ H+z → (monicDivisors f).card ≤ B) :
    S.card ≤ B * Fintype.card F^(2*H+(j-r)) := by
  have hm : ∀ x ∈ S, Prod.fst x ∈ S.image Prod.fst :=
    fun _ hx => mem_image_of_mem Prod.fst hx
  have hw := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hw
  rw [← hw]
  have ht (p : V F H × V F H) (hp : p ∈ S.image Prod.fst) :
      (S.filter (fun y => y.1 = p)).card ≤ B * Fintype.card F^(j-r) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (count_fixed S hs x).trans
      (Nat.mul_le_mul_right _ (hb _ (hs x hx).dn (det_degree x.1 (hs x hx).dn).le))
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,two_mul,pow_add,pow_add]
  have hc := card_le_univ (S.image Prod.fst)
  rw [Fintype.card_prod,card_V] at hc
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

theorem fixed_value {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z)
    (hc : IsCoprime P.val R.val) (f : F[X]) :
    (S.filter fun x => value P.val R.val x = f).card ≤
      Fintype.card F^r * ((monicDivisors f).card * Fintype.card F) := by
  rw [← card_M F r,← card_univ,← card_univ,← card_product,← card_product]
  let D := fun x : ↥(S.filter fun x => value P.val R.val x = f) =>
    (⟨x.val.2.2,(hs x.val (mem_filter.mp x.property).1).monic,
      (hs x.val (mem_filter.mp x.property).1).deg⟩ : M F r)
  rw [← Fintype.card_coe]
  let map := fun x : ↥(S.filter fun x => value P.val R.val x = f) =>
    (D x, normalize (factor x.val), (factor x.val).leadingCoeff)
  have hi : Function.Injective map := by
    intro x y he
    obtain ⟨hd,he'⟩ := Prod.mk.inj he
    obtain ⟨hn,hl⟩ := Prod.mk.inj he'
    refine Subtype.ext (Valid.ext (hs x.val (mem_filter.mp x.property).1)
      (hs y.val (mem_filter.mp y.property).1) (det_injective hc hz)
      (congrArg Subtype.val hd) ?_
      ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm))
    calc
      _ = C (factor x.val).leadingCoeff * normalize (factor x.val) :=
        (leadingCoeff_mul_normalize _).symm
      _ = _ := by rw [hn,hl,leadingCoeff_mul_normalize]
  rw [← card_univ]
  refine card_le_card_of_injOn map ?_ hi.injOn
  intro x _
  have h := (hs x.val (mem_filter.mp x.property).1).divisor
  rw [(mem_filter.mp x.property).2] at h
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨h,mem_univ _⟩⟩

end FruitG1.Collapse
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine
open FruitG1.Dispersion

noncomputable section
namespace FruitG1.Collapse

variable {F : Type} [Field F] [Fintype F] {H j z r : ℕ}

def lossAt (F : Type) [Field F] [Fintype F] (d B : ℕ) : Prop :=
  ∀ f : F[X], f ≠ 0 → f.natDegree ≤ d → (monicDivisors f).card ≤ B

theorem sum_values {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z)
    (hc : IsCoprime P.val R.val) {B : ℕ} (hb : lossAt F (H+z+j) B) (g : F[X] → ℂ) :
    (∑ x ∈ S, ‖g (value P.val R.val x)‖^2) ≤
      (Fintype.card F:ℝ)^r * ((B:ℝ)*Fintype.card F) *
        ∑ f : V F (H+z+j-2*r), ‖g f.val‖^2 := by
  let L := H+z+j-2*r
  have hmap : ∀ x ∈ S, value P.val R.val x ∈ box F L := by
    intro x hx
    rw [mem_box,mem_degreeLT,← natDegree_lt_iff_degree_lt (hs x hx).value_ne]
    exact (hs x hx).value_lt
  have hc' (f : F[X]) : ((S.filter (fun x => value P.val R.val x = f)).card:ℝ) ≤
      (Fintype.card F:ℝ)^r * ((B:ℝ)*Fintype.card F) := by
    rcases (S.filter (fun x => value P.val R.val x = f)).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    have hxv := hs x hx'
    have hbd := hb _ hxv.value_ne (hxv.value_lt.le.trans (Nat.sub_le _ _))
    have h := (fixed_value hs hz hc (value P.val R.val x)).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (Fintype.card F) hbd))
    exact_mod_cast h
  have hbox : (∑ f : V F L, ‖g f.val‖^2) = ∑ f ∈ box F L, ‖g f‖^2 := by
    rw [box,sum_image Subtype.val_injective.injOn]
  rw [← sum_fiberwise_of_maps_to hmap,hbox,mul_sum]
  refine sum_le_sum fun f _ => ?_
  have he : (∑ x ∈ S.filter (fun x => value P.val R.val x = f), ‖g (value P.val R.val x)‖^2) =
      ∑ _x ∈ S.filter (fun x => value P.val R.val x = f), ‖g f‖^2 :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc' f) (sq_nonneg _)

theorem sample_sum {P R : M F z} {S : Finset (Sample F H j)}
    (hs : ∀ x ∈ S, Valid P.val R.val r x) (hz : H ≤ z) (hr : r ≤ j)
    (hc : IsCoprime P.val R.val) {B : ℕ} (hb : lossAt F (H+z+j) B)
    (a : Sample F H j → ℂ) (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (g : F[X] → ℂ) :
    ‖∑ x ∈ S, a x * g (value P.val R.val x)‖^2 ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(2*H+j+1) *
        ∑ f : V F (H+z+j-2*r), ‖g f.val‖^2 := by
  have hcard : (S.card:ℝ) ≤ B * (Fintype.card F:ℝ)^(2*H+(j-r)) := by
    exact_mod_cast count_samples S hs (B := B) (fun f hn hl => hb f hn (by omega))
  apply (weighted_cauchy S a (fun x => g (value P.val R.val x)) ha).trans
  refine (mul_le_mul hcard (sum_values hs hz hc hb g) (by positivity) (by positivity)).trans_eq ?_
  rw [show 2*H+j+1 = (2*H+(j-r))+r+1 by omega,
    pow_succ (Fintype.card F:ℝ) (2*H+(j-r)+r), pow_add _ _ r]
  ring

def modPairs (z : ℕ) (h : F[X]) : Finset (M F z × M F z) :=
  ((primes z h) ×ˢ (primes z h)).filter fun p => p.1 ≠ p.2

lemma modPairs_card (z : ℕ) (h : F[X]) : ((modPairs z h).card:ℝ) ≤ (Fintype.card F:ℝ)^(2*z) := by
  have hc := card_le_univ (modPairs z h)
  rw [Fintype.card_prod,card_M,← pow_add,← two_mul] at hc
  exact_mod_cast hc

lemma coprime_modPairs {h : F[X]} {p : M F z × M F z} (hp : p ∈ modPairs z h) :
    IsCoprime p.1.val p.2.val := by
  obtain ⟨hp',hn⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp'
  have h₁ := (mem_filter.mp ha).2.1
  have h₂ := (mem_filter.mp hb).2.1
  exact h₁.coprime_iff_not_dvd.mpr fun hd =>
    hn (Subtype.ext (eq_of_monic_of_associated p.1.property.1 p.2.property.1
      (h₁.associated_of_dvd h₂ hd)))

theorem level_sum (h : F[X]) (S : M F z × M F z → Finset (Sample F H j))
    (hs : ∀ p ∈ modPairs z h, ∀ x ∈ S p, Valid p.1.val p.2.val r x)
    (hz : H ≤ z) (hr : r ≤ j) {B : ℕ} (hb : lossAt F (H+z+j) B)
    (a : Sample F H j → ℂ) (ha : ∀ p ∈ modPairs z h, ∀ x ∈ S p, ‖a x‖ ≤ 1)
    (g : F[X] → F[X] → ℂ) :
    ‖∑ p ∈ modPairs z h, ∑ x ∈ S p, a x * g (p.1.val*p.2.val) (value p.1.val p.2.val x)‖^2 ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(2*z+2*H+j+1) *
        ∑ p ∈ modPairs z h, ∑ f : V F (H+z+j-2*r), ‖g (p.1.val*p.2.val) f.val‖^2 := by
  let row := fun p : M F z × M F z =>
    ∑ x ∈ S p, a x * g (p.1.val*p.2.val) (value p.1.val p.2.val x)
  have hw := weighted_cauchy (modPairs z h) (fun _ => 1) row (fun _ _ => (norm_one : ‖(1:ℂ)‖ = 1).le)
  simp only [one_mul] at hw
  apply hw.trans
  have hp (p : M F z × M F z) (hP : p ∈ modPairs z h) :=
    sample_sum (hs p hP) hz hr (coprime_modPairs hP) hb a (ha p hP) (g (p.1.val*p.2.val))
  refine (mul_le_mul (modPairs_card z h) (sum_le_sum hp) (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_sum,show 2*z+2*H+j+1 = 2*z+(2*H+j+1) by omega, pow_add _ (2*z)]
  ring

end FruitG1.Collapse
end
end

section
open scoped Classical Polynomial
open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1.Dispersion FruitG1.Selberg

noncomputable section
namespace FruitG1.Collapse

variable {F : Type} [Field F] [Fintype F] {H j z r Y : ℕ}

def links (F : Type) [Field F] [Fintype F] (j : ℕ) : Finset (V F j × F[X]) :=
  (frequencies F j ×ˢ ((frequencies F j).biUnion fun b => monicDivisors b.val)).filter
    fun p => p.2 ∈ monicDivisors p.1.val

lemma mem_links {p : V F j × F[X]} :
    p ∈ links F j ↔ p.1 ∈ frequencies F j ∧ p.2 ∈ monicDivisors p.1.val := by
  rw [links,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_biUnion.mpr ⟨p.1,h.1,h.2⟩⟩,h.2⟩⟩

lemma sum_links (j : ℕ) (f : V F j × F[X] → ℂ) :
    (∑ p ∈ links F j, f p) = ∑ b ∈ frequencies F j, ∑ D ∈ monicDivisors b.val, f (b,D) := by
  rw [links,sum_filter,sum_product]
  refine sum_congr rfl fun b hb => ?_
  rw [← sum_filter]
  congr 1
  ext D
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨b,hb,h⟩,h⟩⟩

def events (P R : F[X]) (H j : ℕ) : Finset (Sample F H j) :=
  ((frequencies F H ×ˢ frequencies F H) ×ˢ links F j).filter
    fun x => x.2.2 ∣ det P R x.1

theorem sum_events (P R : F[X]) (H j : ℕ) (f : Sample F H j → ℂ) :
    (∑ x ∈ events P R H j, f x) =
    ∑ b ∈ frequencies F j, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
      ∑ D ∈ (monicDivisors b.val).filter (fun D => D ∣ delta P R t.val t'.val),
        f ((t,t'),b,D) := by
  rw [events,sum_filter,sum_product]
  simp_rw [sum_links]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  simp only [sum_filter,det]
  congr!

lemma event_valid {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {x : Sample F H j} (hx : x ∈ events P.val R.val H j) :
    Valid P.val R.val x.2.2.natDegree x := by
  obtain ⟨hp,hD⟩ := mem_filter.mp hx
  obtain ⟨ht,hs⟩ := mem_product.mp hp
  obtain ⟨hb,hd⟩ := mem_links.mp hs
  have hbn := (mem_filter.mp hb).2
  obtain ⟨hdm,hdv⟩ := (mem_monicDivisors_iff hbn).mp hd
  refine ⟨?_,hbn,hdm,rfl,hD,hdv⟩
  intro he
  have he' : det P.val R.val x.1 = det P.val R.val ((0,0) : V F H × V F H) := by
    rw [he]
    simp [det,delta]
  have hx' := det_injective hc hz he'
  exact (mem_filter.mp (mem_product.mp ht).1).2 (by rw [hx']; rfl)

def key (W : F[X]) (x : Sample F H j) : ℕ × F[X] :=
  (x.2.2.natDegree,content W x.2.2)

def labels (W : F[X]) (j : ℕ) : Finset (ℕ × F[X]) :=
  (range j ×ˢ monicDivisors W).filter fun t => t.2.natDegree ≤ t.1

def active (P R h W : F[X]) (H j Y : ℕ) : Finset (Sample F H j) :=
  (events P R H j).filter fun x =>
    IsCoprime (x.2.2 / content W x.2.2) (h*W) ∧
      (x.2.2 / content W x.2.2).natDegree ≤ Y

def packet (P R h W : F[X]) (H j Y : ℕ) (l : ℕ × F[X]) :=
  (active P R h W H j Y).filter fun x => key W x = l

lemma packet_valid {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} {l : ℕ × F[X]} (x : Sample F H j)
    (hx : x ∈ packet P.val R.val h W H j Y l) : Valid P.val R.val l.1 x := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact event_valid hc hz (mem_filter.mp hx).1

lemma active_key {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} (hw : W.Monic) (x : Sample F H j)
    (hx : x ∈ active P.val R.val h W H j Y) : key W x ∈ labels W j := by
  have hv := event_valid hc hz (mem_filter.mp hx).1
  have hlt := hv.factor_lt
  have hs := content_spec hw x.2.2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp [key];omega),hs.1⟩,
    natDegree_le_of_dvd hs.2.1 hv.monic.ne_zero⟩

def phase (ψ : AddChar F ℂ) (x : Sample F H j) : ℂ :=
  ψ (-(x.2.1.val.coeff (j-1))) * signs ψ x.1.1 x.1.2

lemma phase_norm (ψ : AddChar F ℂ) (x : Sample F H j) : ‖phase ψ x‖ = 1 := by
  rw [phase,norm_mul,norm_signs,norm_addChar_eq_one,one_mul]

theorem sum_active {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {h W : F[X]} (hw : W.Monic) (j Y : ℕ) (ψ : AddChar F ℂ)
    (g : F[X] → ℕ → F[X] → ℂ) :
    (∑ x ∈ active P.val R.val h W H j Y, phase ψ x * ((Fintype.card F:ℂ)^x.2.2.natDegree *
      g (W / content W x.2.2) (Y-(x.2.2 / content W x.2.2).natDegree) (value P.val R.val x))) =
    ∑ l ∈ labels W j, (Fintype.card F:ℂ)^l.1 *
      ∑ x ∈ packet P.val R.val h W H j Y l, phase ψ x *
        g (W/l.2) (Y-(l.1-l.2.natDegree)) (value P.val R.val x) := by
  rw [← sum_fiberwise_of_maps_to (active_key hc hz hw (h := h) (j := j) (Y := Y))]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp hx
  have hv := event_valid hc hz (mem_filter.mp ha).1
  have hd := content_spec hw x.2.2
  have hm := ((mem_monicDivisors_iff hw.ne_zero).mp hd.1).1
  obtain ⟨hr,he',_⟩ := div_monic_of_mem_monicDivisors hv.monic
    ((mem_monicDivisors_iff hv.monic.ne_zero).mpr ⟨hm,hd.2.1⟩)
  have hdeg : (x.2.2 / content W x.2.2).natDegree =
      x.2.2.natDegree - (content W x.2.2).natDegree := by
    have h' := (hm.natDegree_mul hr).symm.trans (congrArg natDegree he')
    omega
  rw [← he,hdeg,mul_left_comm]
  rfl

theorem modPairs_sum (z : ℕ) (h : F[X]) (f : M F z → M F z → ℂ) :
    (∑ P ∈ primes z h, ∑ R ∈ (primes z h).erase P, f P R) =
      ∑ p ∈ modPairs z h, f p.1 p.2 := by
  rw [modPairs,sum_filter,sum_product]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_filter]
  congr 1
  ext R
  simp [ne_comm,and_comm]

end FruitG1.Collapse
end
end
end

section
open scoped Polynomial
open Polynomial
open FruitG1.Dispersion

noncomputable section
namespace FruitG1.Collapse

/-- All degrees and all error widths in this section are in coefficient units. -/
def cap (n z y : ℝ) : ℝ :=
  let K := n-2*z
  let C := 3*K/2+y
  max (2*z+2*y) (max (3*y) (max (2*y+K-z) (max (C-z/2)
    (max (2*y+n/2) (max (C-(K-2*z)/2) (max (C-y/2)
      (max ((n+4*K+y)/3) (n-z+y/2))))))))

structure Range (n z y : ℝ) : Prop where
  small : 4*z < n
  short : 2*y < n
  high : n < 2*(2*z+y)
  low : 2*z+y < n
  overlap : 2*y < n-z
  pos : 0 < z
  mass : 0 < y

structure Window (n z Y H V w j d u v : ℝ) : Prop where
  margin : 0 < d
  positive : 0 < n
  floor : 3*n/7 ≤ u
  gap : u+100*d ≤ v
  top : v ≤ 19*n/40
  level : z+Y = n-v
  column : V = n-u
  frequency : H = n-u-v+w
  dual : j+V = 2*z+Y+w
  low : n-2*u-d ≤ z
  high : z ≤ 3*n/2-u-2*v+d
  cost : 0 ≤ w
  width : w ≤ d

namespace Window

variable {n z Y H V w j d u v : ℝ}

lemma length (h : Window n z Y H V w j d u v) : z+Y+w ≤ V ∧
    0 < j ∧ j ≤ z ∧ H+96*d ≤ z ∧ 0 < H ∧ Y+2*H+w+40*d ≤ 2*(z+Y) := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma geometry (h : Window n z Y H V w j d u v) {r : ℝ} (h₀ : 0 ≤ r) (hr : r ≤ j) :
    Range n z (Y+w-r) := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  constructor <;> linarith

lemma bound (h : Window n z Y H V w j d u v) {r : ℝ} (h₀ : 0 ≤ r) :
    cap n z (Y+w-r) ≤ n+u+v-3*z-80*d := by
  obtain ⟨hd,hn,hu,hv,ht,hy,hc,hf,hj,hl,hh,hw,he⟩ := h
  unfold cap
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma skew (h : Window n z Y H V w j d u v) {r : ℝ} :
    2*r+2*z+2*H+j+2*z+(H+z+j-2*r)+(n+u+v-3*z) =
      2*(2*z+2*(z+Y))+5*w := by
  linarith only [h.level,h.column,h.frequency,h.dual]

lemma length_eq (h : Window n z Y H V w j d u v) (r : ℝ) :
    H+z+j-2*r = 2*(2*z+(Y+w-r))-n := by
  linarith only [h.level,h.column,h.frequency,h.dual]

end Window

variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

theorem of_cell (s : Cell n z Y H c W T h u v η r) (he : 0 < η)
    (hu : 3/7 ≤ u) (hv : u+100*η ≤ v) (ht : v ≤ 19/40)
    (hl : 1-2*u-η ≤ r) (hh : (z:ℝ) ≤ (3/2-u-2*v+η)*n) :
    Window n z Y H (T.natDegree+c : ℕ) W.natDegree
      (z+Y+W.natDegree+z-(T.natDegree+c) : ℕ) (η*n) (u*n) (v*n) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have hc := s.one
  have hs := s.two
  have hhigh : (T.natDegree+c:ℝ) ≤ z+Y+W.natDegree+z := by
    have hz := s.low
    push_cast at hc hs
    linarith only [hc,hs,hz,mul_le_mul_of_nonneg_right hl hpos.le,
      mul_le_mul_of_nonneg_right ht hpos.le,mul_le_mul_of_nonneg_right hv hpos.le,
      mul_le_mul_of_nonneg_right hu hpos.le,hpos, mul_pos he hpos,
      Nat.cast_nonneg W.natDegree (α := ℝ)]
  have hj : T.natDegree+c ≤ z+Y+W.natDegree+z := by exact_mod_cast hhigh
  refine ⟨mul_pos he hpos,hpos,?_,?_,?_,?_,?_,?_,?_,?_,?_,Nat.cast_nonneg _,s.width⟩
  · linarith only [mul_le_mul_of_nonneg_right hu hpos.le]
  · linarith only [mul_le_mul_of_nonneg_right hv hpos.le]
  · linarith only [mul_le_mul_of_nonneg_right ht hpos.le]
  · push_cast at hs
    linarith only [hs]
  · linarith only [hc]
  · linarith only [s.frequency]
  · rw [Nat.cast_sub hj]
    push_cast
    ring
  · linarith only [s.low,mul_le_mul_of_nonneg_right hl hpos.le]
  · linarith only [hh]

lemma balanced_window (s : Cell n z Y H c W T h u v η r) (he : 0 < η)
    (hu : 3/7 ≤ u) (hv : u+100*η ≤ v) (ht : 2*u+9*v ≤ 5+η)
    (hl : 1-2*u-η ≤ r) (hh : (3/2-u-2*v+η)*n < (z:ℝ)) :
    Y < 3*z ∧ (1-u-v+η)*n ≤ (z:ℝ) ∧ (2-3*u-v+η)*n ≤ (Y:ℝ) ∧
      2*(Y:ℝ)+η*n ≤ 2*(u+v-1/2)*n := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have hs := s.two
  push_cast at hs
  have hm := mul_le_mul_of_nonneg_right hu hpos.le
  have hgap := mul_le_mul_of_nonneg_right hv hpos.le
  have htop := mul_le_mul_of_nonneg_right ht hpos.le
  have he' := mul_pos he hpos
  have hz : (z:ℝ) ≤ Y := by exact_mod_cast s.order
  have h₁ : (Y:ℝ) < 3*z := by linarith only [hs,hgap,htop,hh,he']
  refine ⟨by exact_mod_cast h₁,?_,?_,?_⟩
  · linarith only [s.low,mul_le_mul_of_nonneg_right hl hpos.le,hgap,he']
  · linarith only [hs,hz,hm,hgap,he']
  · linarith only [hs,hh,he']

end FruitG1.Collapse
end
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin OddTwin.Char3Prop26Closure
open FruitG1.Dispersion

noncomputable section
namespace FruitG1.Collapse

section Size

variable {n z Y H V w j d u v r B A q : ℝ}

lemma scale_cluster (hw : Window n z Y H V w j d u v)
    (hr : 0 ≤ r) (hq : 1 < q) (hd : 1 ≤ d)
    (hb : 0 ≤ B) (hb' : B ≤ q^d)
    (ha : A^2 ≤ B^2 * q^(2*r+2*z+2*H+j+1) *
      q^(2*z+(H+z+j-2*r)+cap n z (Y+w-r)+10*d)) :
    A ≤ q^(2*z+2*(z+Y)-20*d) := by
  have hp := zero_lt_one.trans hq
  apply le_of_sq_le_sq _ (by positivity)
  apply ha.trans
  have hB := pow_le_pow_left₀ hb hb' 2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity))
    (by positivity)).trans
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  linarith only [hw.bound hr,hw.skew (r := r),hw.width,hd]

lemma scale_sum (hw : Window n z Y H V w j d u v)
    (hq : 1 < q) (hl : 3 ≤ q^d) (hn : n ≤ q^d) (hb : B ≤ q^d) :
    B * q^(2*z+Y+2*H+w) + j*B * q^(2*z+2*(z+Y)-20*d) ≤
      q^(2*z+2*(z+Y)-10*d) := by
  have hp := zero_lt_one.trans hq
  have hj : j ≤ q^d := by
    apply le_trans _ hn
    have hs := hw.length
    linarith only [hs.2.2.1, (hw.geometry le_rfl hs.2.1.le).small, hw.positive]
  let t := 2*z+2*(z+Y)-18*d
  have h₁ : B * q^(2*z+Y+2*H+w) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.length.2.2.2.2.2,hw.margin]
  have h₂ : j*B * q^(2*z+2*(z+Y)-20*d) ≤ q^t := by
    have hb' : j*B ≤ q^d*q^d := by
      exact (mul_le_mul_of_nonneg_left hb hw.length.2.1.le).trans
        (mul_le_mul_of_nonneg_right hj (by positivity))
    apply (mul_le_mul_of_nonneg_right hb' (by positivity)).trans
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:ℝ) ≤ 3) hl)
    (by positivity)).trans
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  unfold t
  linarith only [hw.margin]

end Size

structure Budget (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) (B : ℕ) : Prop where
  unit : 1 ≤ d
  constant : 3 ≤ (Fintype.card F:ℝ)^d
  count : (n:ℝ) ≤ (Fintype.card F:ℝ)^d
  bound : (B:ℝ) ≤ (Fintype.card F:ℝ)^d
  loss : lossAt F (20*n) B

theorem eventually_budget (F : Type) [Field F] [Fintype F] {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ B, Budget F n (η*n) B := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  obtain ⟨C,hC,hc⟩ := card_monicDivisors_le_rpow (F := F) (show 0 < η/40 by positivity)
  filter_upwards [FruitG1.Reduction.eventually_linear hq (half_pos he) C,
    FruitG1.Reduction.eventually_linear hq he 3, eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/η))]
      with n hn hl h1 hd
  have h1' : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hd' : 1 ≤ η*(n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp hd
  refine ⟨⌊q^(η*(n:ℝ))⌋₊,hd',show 3 ≤ q^(η*(n:ℝ)) by linarith,
    show (n:ℝ) ≤ q^(η*(n:ℝ)) by linarith,
    Nat.floor_le (by positivity),?_⟩
  intro f hf hf'
  apply Nat.le_floor
  have hC' : C ≤ q^(η/2*(n:ℝ)) := (le_mul_of_one_le_right hC.le h1').trans hn.le
  have hn' : (f.natDegree:ℝ) ≤ 20*n := by exact_mod_cast hf'
  have hb : q^(η/40*(f.natDegree:ℝ)) ≤ q^(η/2*(n:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith only [mul_le_mul_of_nonneg_left hn' he.le]
  apply (hc f hf).trans
  apply (mul_le_mul hC' hb (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add hp]
  congr 1
  ring

end FruitG1.Collapse
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open FruitG1.Dispersion

noncomputable section
namespace FruitG1.Collapse

theorem absorb_energy {q δ : ℝ} {z Y H c j v : ℕ}
    (hq : 1 < q) (hδ : 0 < δ) (hlarge : 3 ≤ q^δ)
    (hgap : (H:ℝ)+10*δ ≤ z) (hcost : (v:ℝ) ≤ c+δ)
    (hdual : (z:ℝ)+Y+z ≤ j+(v:ℝ)) :
    q^(Y+c) * (2*q^(z+Y+v+H) +
      (q^j)⁻¹ * q^(2*(z:ℝ)+2*(z+Y)-10*δ)) ≤ (q^(-δ)*q^(z+Y+c))^2 := by
  have hp : 0 < q := zero_lt_one.trans hq
  let L := 2*((z:ℝ)+Y+c)-9*δ
  have ha : q^(Y+c)*q^(z+Y+v+H) ≤ q^L := by
    rw [← pow_add,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    unfold L
    linarith
  have hb : q^(Y+c)*((q^j)⁻¹*q^(2*(z:ℝ)+2*(z+Y)-10*δ)) ≤ q^L := by
    rw [← Real.rpow_natCast q j,← Real.rpow_neg hp.le,
      ← Real.rpow_natCast q (Y+c),← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    push_cast
    unfold L
    linarith
  rw [mul_add,mul_left_comm _ (2:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) hb).trans ?_
  rw [show 2*q^L+q^L = 3*q^L by ring]
  apply (mul_le_mul_of_nonneg_right hlarge (Real.rpow_pos_of_pos hp L).le).trans
  rw [← Real.rpow_add hp,← Real.rpow_natCast q (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  push_cast
  unfold L
  linarith

variable {F : Type} [Field F] [Fintype F] {n z Y H c j : ℕ} {u v η r : ℝ}
  {W T h : F[X]} {ψ : AddChar F ℂ}

lemma coprime_tails (s : Cell n z Y H c W T h u v η r) (hw : W.natDegree < z) :
    ∀ U ∈ tails z Y h, IsCoprime U.val W := by
  intro U hU
  have hs := (mem_filter.mp hU).2
  refine isCoprime_of_irreducible_dvd (fun hh => s.left.ne_zero hh.2) ?_
  intro P hp hpu hpw
  have hdeg : P.natDegree < z := (natDegree_le_of_dvd hpw s.left.ne_zero).trans_lt hw
  have hm := (Polynomial.mem_normalizedFactors_iff U.property.1.ne_zero).mpr
    ⟨(normalize_associated P).irreducible_iff.mpr hp,monic_normalize hp.ne_zero,
      (normalize_associated P).dvd.trans hpu⟩
  exact hdeg.not_ge ((hs.2.2.2 _ hm).trans_eq Polynomial.natDegree_normalize)

theorem amplitude_of_off (s : Cell n z Y H c W T h u v η r)
    (hψ : ψ ≠ 1) (he : 0 < η) (hgap : (H:ℝ)+10*(η*n) ≤ z)
    (hv : z+Y+W.natDegree ≤ T.natDegree+c)
    (hj : j+(T.natDegree+c) = z+Y+W.natDegree+z) (hj0 : 0 < j)
    (hlarge : 3 ≤ (Fintype.card F:ℝ)^(η*n))
    (hoff : ‖off ψ z Y H j W h‖ ≤
      (Fintype.card F:ℝ)^(2*(z:ℝ)+2*(z+Y)-10*(η*n))) :
    ‖amplitude ψ z Y H c W T h‖ ≤
      (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hn := s.pos
  have hpn : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : W.natDegree < z := by
    have hx : (W.natDegree:ℝ) < z := by
      linarith [s.width, mul_pos he hpn,Nat.cast_nonneg H (α := ℝ)]
    exact_mod_cast hx
  have hle : H ≤ z := by
    have hx : (H:ℝ) ≤ z := by linarith [mul_pos he hpn]
    exact_mod_cast hx
  have ht : (T.natDegree:ℝ)+(c:ℝ) ≤ c+η*n := by linarith [s.height]
  have hc : (z:ℝ)+Y+z ≤ j+((T.natDegree+c:ℕ):ℝ) := by
    exact_mod_cast (show z+Y+z ≤ j+(T.natDegree+c) by omega)
  have ha := energy_bound s.left s.unit hψ
    (d := z+Y+W.natDegree-H) (z := z) (Y := Y) (j := j) (by omega) s.freq
    (v := T.natDegree+c) (by omega) (by omega) (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  apply (square_bound ψ z Y H c s.right (coprime_tails s hw)).trans
  rw [neg_mul]
  refine le_trans ?_ (absorb_energy hq (mul_pos he hpn) hlarge hgap (by
    rw [Nat.cast_add]; exact ht) hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hoff (by positivity)))

end FruitG1.Collapse
end
end
end BreachPort
