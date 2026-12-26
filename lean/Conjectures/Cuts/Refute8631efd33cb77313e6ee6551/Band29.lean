import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band29A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section MinorEnvironment. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorEnvironment

open FiveCycle.BandFamily FiveCycle.MinorArray FiveCycle.MinorPlace FiveCycle.MinorProjective
open FiveCycle.MinorFrame FiveCycle.MinorRoot
variable {J b m : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
def pool (I : Finset ℕ) (P : ℕ → Finset ℕ) := I.biUnion P
set_option maxHeartbeats 850000 in
abbrev Env (I : Finset ℕ) (P : ℕ → Finset ℕ) := (p : ↥(pool I P)) → Fin (p.val+1)

set_option maxHeartbeats 850000 in
def index (X : Arr I P m) (i : ↥I) (j : Fin m) : ↥(pool I P) :=
  ⟨(X j i).val,Finset.mem_biUnion.mpr ⟨i.val,i.property,(X j i).property⟩⟩

set_option maxHeartbeats 850000 in
def observed (a : Place I P m) (w : Env I P) :=
  ∀ (i : ↥I) (j : Fin m), w (index a.1 i j) = code (a.1 j i).val a.2

set_option maxHeartbeats 850000 in
noncomputable def actual (I : Finset ℕ) (P : ℕ → Finset ℕ) (u c : ℤ) : Env I P :=
  fun p => code p.val (-c,u)

set_option maxHeartbeats 850000 in
theorem prime (hf : Family J b I P) (p : ↥(pool I P)) : p.val.Prime := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp p.property
  exact (Finset.mem_filter.mp (hf.band i hi hp)).2

set_option maxHeartbeats 850000 in
theorem observed_iff (hf : Family J b I P) (hg : 1 ≤ BandGrid.g J b)
    {a : Place I P m} (hx : MinorArray.Unique a.1) (hz : primitive a.2)
    {u c : ℤ} (hc : primitive (u,c)) :
    observed a (actual I P u c) ↔ (total a.1:ℤ) ∣ MinorLine.dot u c a.2 := by
  rw [Int.natCast_dvd,MinorSlotDvd.dvd_iff hf hg _ hx]
  unfold observed
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Int.natCast_dvd,MinorProjective.line (MinorTag.is_prime hf (a.1 j) i) hz hc]
  exact eq_comm

set_option maxHeartbeats 850000 in
theorem row_primitive {U V : ℕ} {g : Root} (hU : 0 < U) (hV : 0 < V)
    (hg : g ∈ roots U V) : primitive (g.1,c g) := by
  have h := MinorRoot.det hU hV hg
  have hd : (↑(g.1.gcd (c g).natAbs):ℤ) ∣ 1 := by
    rw [← h]
    apply dvd_sub
    · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
  simpa only [primitive,Int.natAbs_natCast,Nat.Coprime] using
    Nat.dvd_one.mp (by simpa only [Int.natCast_dvd,Int.natAbs_one] using hd :
      g.1.gcd (c g).natAbs ∣ 1)

end FiveCycle.MinorEnvironment
end

/- Upstream section MinorMidpoint. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMidpoint

open FiveCycle.MinorCase FiveCycle.MinorTarget FiveCycle.MinorPlace FiveCycle.MinorEnvironment
open FiveCycle.MinorTemplate FiveCycle.MinorArray FiveCycle.MinorPower

set_option maxHeartbeats 850000 in
abbrev Point := ℕ × ℕ × ℕ
set_option maxHeartbeats 850000 in
def grid (R : ℕ) : Finset Point :=
  Finset.Ico R (16*R) ×ˢ (Finset.Ico R (2*R) ×ˢ Finset.range R)

set_option maxHeartbeats 850000 in
def res (d : Data) : ℕ := 2^(80*(n d.b)^2)
set_option maxHeartbeats 850000 in
def H (d : Data) : ℕ := 2^d.i*2^d.y
set_option maxHeartbeats 850000 in
abbrev Site (d : Data) := Place d.I d.P (width d.b+1)
set_option maxHeartbeats 850000 in
abbrev Choice (d : Data) := Env d.I d.P

set_option maxHeartbeats 850000 in
noncomputable def center (R a : ℕ) : ℝ := ((2*a+1:ℕ):ℝ) / (2*R:ℕ)
set_option maxHeartbeats 850000 in
noncomputable def tau (z : MinorLine.Vec) (r : ℝ) := (z.1:ℝ)+r*z.2

set_option maxHeartbeats 850000 in
def spatial (h f : ℕ) (z : MinorLine.Vec) (x y r : ℝ) :=
  let u := x*tau z r
  let v := y*tau z r
  1 ≤ u ∧ u ≤ 16 ∧ 1 < v ∧ v ≤ 2 ∧ (f:ℝ) < h*u ∧ h*u ≤ 2*f

set_option maxHeartbeats 850000 in
def pass (d : Data) (t : Point) (a : Site d) :=
  spatial (H d) (total a.1) a.2 (center (res d) t.1)
    (center (res d) t.2.1) (center (res d) t.2.2) ∧
  MinorAngular.check 8000 d.b d.y ↑(2*res d:ℕ) ↑(2*t.2.2+1:ℕ) a.1 a.2

set_option maxHeartbeats 850000 in
noncomputable def space (d : Data) (t : Point) : Finset (Site d) :=
  (base d.I d.P (width d.b+1) (Z d)).filter (pass d t)

set_option maxHeartbeats 850000 in
noncomputable def active (d : Data) (g : Point × Choice d) : Finset (Site d) :=
  (space d g.1).filter fun a => observed a g.2

set_option maxHeartbeats 850000 in
theorem card (R : ℕ) : ((grid R).card:ℝ) = 15*(R:ℝ)^3 := by
  simp only [grid,Finset.card_product,Nat.card_Ico,Finset.card_range,
    show 16*R-R = 15*R by omega, show 2*R-R = R by omega]
  push_cast
  ring

set_option maxHeartbeats 850000 in
theorem inside {R a j : ℕ} (ha : a ∈ Finset.Ico (j*R) ((j+1)*R)) :
    (j:ℝ) < center R a ∧ center R a < j+1 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ha
  rw [Nat.succ_mul] at hu
  have hr : 0 < R := by omega
  have hp : (0:ℝ) < ↑(2*R:ℕ) := by positivity
  rw [center,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact_mod_cast (show j*(2*R) < 2*a+1 by rw [mul_left_comm]; omega)
  · exact_mod_cast (show 2*a+1 < (j+1)*(2*R) by rw [mul_left_comm (j+1) 2 R,Nat.succ_mul j R]; omega)

set_option maxHeartbeats 850000 in
theorem sub (d : Data) (g : Point × Choice d) :
    active d g ⊆ base d.I d.P (width d.b+1) (Z d) :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

end FiveCycle.MinorMidpoint
end

/- Upstream section MinorMesh. -/
section
open scoped Classical

namespace FiveCycle.MinorMesh

theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y) :
    |((S.filter fun i : ℕ => F (((i:ℝ)+y)/x)).card:ℝ) - x*max (b-a) 0| ≤ 2 := by
  let U := S.filter fun i : ℕ => F (((i:ℝ)+y)/x)
  change |(U.card:ℝ) - x*max (b-a) 0| ≤ 2
  by_cases hab : a ≤ b
  · let A := x*a-y
    let B := x*b-y
    have hAB : A ≤ B := by
      dsimp only [A, B]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hab hx.le) y
    have hfloor : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_mono hAB
    have hfloorA : (-1:ℤ) ≤ ⌊A⌋ := Int.le_floor.mpr (by exact_mod_cast hleft)
    have hUpper : U.card ≤ (Finset.Icc ⌊A⌋ ⌊B⌋).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
      · intro i hi
        have hz := hF _ (Finset.mem_filter.mp hi).2
        have ha := (le_div_iff₀ hx).mp hz.1
        have hb := (div_le_iff₀ hx).mp hz.2
        have hAi : A ≤ (i:ℝ) := by dsimp only [A]; linarith only [ha]
        have hiB : (i:ℝ) ≤ B := by dsimp only [B]; linarith only [hb]
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast (Int.floor_le A).trans hAi
        · exact Int.le_floor.mpr (by simpa only [Int.cast_natCast] using hiB)
      · intro i _ j _ hij
        change (i:ℤ) = (j:ℤ) at hij
        exact_mod_cast hij
    have hLower : (Finset.Ico (⌊A⌋+1) ⌊B⌋).card ≤ U.card := by
      have hnonneg (i : ℤ) (hi : i ∈ Finset.Ico (⌊A⌋+1) ⌊B⌋) : 0 ≤ i := by
        have hlo := (Finset.mem_Ico.mp hi).1
        omega
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro i hi
        have hvals : (i.toNat:ℤ) = i := Int.toNat_of_nonneg (hnonneg i hi)
        have hre : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast hvals
        obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
        have hlr : (⌊A⌋:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast hli
        have hrr : (i:ℝ) < (⌊B⌋:ℝ) := by exact_mod_cast hir
        have hAi : A < (i.toNat:ℝ) := by rw [hre]; exact (Int.lt_floor_add_one A).trans_le hlr
        have hiB : (i.toNat:ℝ) < B := by rw [hre]; exact hrr.trans_le (Int.floor_le B)
        have hmem : F (((i.toNat:ℝ)+y)/x) := by
          apply h
          · apply (lt_div_iff₀ hx).mpr
            dsimp only [A] at hAi
            linarith only [hAi]
          · apply (div_lt_iff₀ hx).mpr
            dsimp only [B] at hiB
            linarith only [hiB]
        exact Finset.mem_filter.mpr ⟨hS _ hmem, hmem⟩
      · intro i hi j hj hij
        have he := congrArg (fun k : ℕ => (k:ℤ)) hij
        change (i.toNat:ℤ) = (j.toNat:ℤ) at he
        simpa only [Int.toNat_of_nonneg (hnonneg i hi), Int.toNat_of_nonneg (hnonneg j hj)] using he
    rw [Int.card_Icc] at hUpper
    rw [Int.card_Ico] at hLower
    have hu : (U.card:ℤ) ≤ ⌊B⌋+1-⌊A⌋ := by omega
    have hl : ⌊B⌋-(⌊A⌋+1) ≤ (U.card:ℤ) := by omega
    have hur : (U.card:ℝ) ≤ (⌊B⌋:ℝ)+1-(⌊A⌋:ℝ) := by exact_mod_cast hu
    have hlr : (⌊B⌋:ℝ)-((⌊A⌋:ℝ)+1) ≤ (U.card:ℝ) := by exact_mod_cast hl
    have hdist : x*(b-a) = B-A := by
      dsimp only [A, B]
      rw [mul_sub]
      linarith
    rw [max_eq_left (sub_nonneg.mpr hab), hdist]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hlr, Int.floor_le A, Int.lt_floor_add_one B]
    · linarith only [hur, Int.floor_le B, Int.lt_floor_add_one A]
  · have hU : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ha, hb⟩ := hF _ (Finset.mem_filter.mp hi).2
      exact hab (ha.trans hb)
    simp [hU, max_eq_right (sub_nonpos.mpr (le_of_not_ge hab))]

end FiveCycle.MinorMesh
end

/- Upstream section MinorPeriodic. -/
section
open scoped BigOperators

namespace FiveCycle.MinorPeriodic

private theorem remainder (g : ℕ → ℝ) (m : ℕ) (hp : Function.Periodic g m)
    (hzero : ∑ i ∈ Finset.range m, g i = 0) (N : ℕ) :
    (∑ i ∈ Finset.range N, g i) = ∑ i ∈ Finset.range (N % m), g i := by
  have shift (k i : ℕ) : g (m*k+i) = g i := by
    rw [Nat.add_comm, Nat.mul_comm m k]
    exact hp.nat_mul k i
  have whole (k : ℕ) : (∑ i ∈ Finset.range (m*k), g i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      exact (Finset.sum_congr rfl (fun i _ => shift k i)).trans hzero
  calc
    (∑ i ∈ Finset.range N, g i) =
        ∑ i ∈ Finset.range (m*(N/m)+N % m), g i := by
      rw [Nat.add_comm, Nat.mod_add_div]
    _ = ∑ i ∈ Finset.range (N % m), g (m*(N/m)+i) := by
      rw [Finset.sum_range_add, whole, zero_add]
    _ = _ := Finset.sum_congr rfl (fun i _ => shift (N/m) i)

theorem bound (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i)
    (a b : ℕ) (hab : a ≤ b) :
    |(∑ i ∈ Finset.Ico a b, f i) -
      ((b:ℝ)-a)*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range]
  let c := (∑ i ∈ Finset.range m, f i)/(m:ℝ)
  let g (i : ℕ) := f i - c
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc₀ : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le
  have hc₁ : c ≤ 1/(m:ℝ) := by
    apply (div_le_iff₀ hm').2
    calc
      _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => (hf i).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsmall (i : ℕ) : |g i| ≤ 1/(m:ℝ) := by
    change |f i - c| ≤ _
    exact abs_le.mpr ⟨by linarith only [hc₁, (hf i).1],
      by linarith only [hc₀, (hf i).2]⟩
  have hzero : ∑ i ∈ Finset.range m, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, c,
      mul_div_cancel₀ _ hm'.ne', sub_self]
  have hg : Function.Periodic g m := fun i => by simp only [g, hp i]
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range N, g i| ≤ 1 := by
    rw [remainder g m hg hzero N]
    calc
      _ ≤ ∑ i ∈ Finset.range (N % m), |g i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (N % m), (1:ℝ)/(m:ℝ) :=
        Finset.sum_le_sum (fun i _ => hsmall i)
      _ ≤ 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
        apply (div_le_iff₀ hm').2
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N hm).le
  have he : (∑ i ∈ Finset.Ico a b, g i) =
      (∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c := by
    change (∑ i ∈ Finset.Ico a b, (f i-c)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]
  change |(∑ i ∈ Finset.Ico a b, f i)-((b:ℝ)-a)*c| ≤ 2
  rw [← he, Finset.sum_Ico_eq_sub g hab]
  calc
    _ ≤ |∑ i ∈ Finset.range b, g i| + |∑ i ∈ Finset.range a, g i| := abs_sub _ _
    _ ≤ 2 := by linarith only [hprefix a, hprefix b]

end FiveCycle.MinorPeriodic
end

/- Upstream section MinorMeshWeight. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMeshWeight

theorem average_bounds (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) :
    0 ≤ (∑ i : Fin m, f i.val)/(m:ℝ) ∧
      (∑ i : Fin m, f i.val)/(m:ℝ) ≤ 1/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Fin.sum_univ_eq_sum_range]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hf i).1)) hm'.le, ?_⟩
  apply (div_le_iff₀ hm').2
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ)/(m:ℝ) :=
      Finset.sum_le_sum (fun i _ => (hf i).2)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem bound (a b x y : ℝ) (hx : 0 < x) (F : ℝ → Prop)
    (hF : ∀ z, F z → a ≤ z ∧ z ≤ b)
    (h : ∀ z, a < z → z < b → F z)
    (hinterval : ∀ u v w, u ≤ v → v ≤ w → F u → F w → F v)
    (S : Finset ℕ) (hS : ∀ i : ℕ, F (((i:ℝ)+y)/x) → i ∈ S)
    (hleft : -1 ≤ x*a-y)
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ S.filter (fun i : ℕ => F (((i:ℝ)+y)/x)), f i) -
      x*max (b-a) 0*((∑ i : Fin m, f i.val)/(m:ℝ))| ≤ 4 := by
  let z (i : ℕ) := ((i:ℝ)+y)/x
  let U := S.filter (fun i => F (z i))
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  have hmono : Monotone z := by
    intro i j hij
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (add_le_add_left hij' y) hx.le
  have hperiod : |(∑ i ∈ U, f i) - (U.card:ℝ)*avg| ≤ 2 := by
    by_cases hU : U.Nonempty
    · let l := U.min' hU
      let r := U.max' hU
      have hl : l ∈ U := Finset.min'_mem U hU
      have hr : r ∈ U := Finset.max'_mem U hU
      have hlr : l ≤ r+1 := (Finset.min'_le U r hr).trans (Nat.le_succ r)
      have hEq : U = Finset.Ico l (r+1) := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_Ico.mpr ⟨Finset.min'_le U i hi,
            Nat.lt_succ_of_le (Finset.le_max' U i hi)⟩
        · intro hi
          obtain ⟨hli, hir⟩ := Finset.mem_Ico.mp hi
          have hh : F (z i) :=
            hinterval _ _ _ (hmono hli) (hmono (Nat.le_of_lt_succ hir))
              (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨hS i hh, hh⟩
      rw [hEq, Nat.card_Ico, Nat.cast_sub hlr]
      exact MinorPeriodic.bound f m hm hf hp l (r+1) hlr
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU]
  have hmesh : |(U.card:ℝ) - x*max (b-a) 0| ≤ 2 :=
    MinorMesh.bound a b x y hx F hF h S hS hleft
  have havg := average_bounds f m hm hf
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg' : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm'] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm'))
  have hscaled : |(U.card:ℝ)*avg - x*max (b-a) 0*avg| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg havg.1]
    exact (mul_le_mul_of_nonneg_right hmesh havg.1).trans (by linarith only [havg'])
  change |(∑ i ∈ U, f i) - x*max (b-a) 0*avg| ≤ 4
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hperiod
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hscaled
  exact abs_le.mpr ⟨by linarith only [hp₁, hs₁], by linarith only [hp₂, hs₂]⟩

end FiveCycle.MinorMeshWeight
end

/- Upstream section MinorMeshCompare. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorMeshCompare

theorem bound (U V : Finset ℕ) (x y r t : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hmesh : ∃ a b : ℝ, -1 ≤ x*a-y ∧ -1 ≤ r*a-t ∧
      (∀ i : ℕ, i ∈ U ↔ a ≤ ((i:ℝ)+y)/x ∧ ((i:ℝ)+y)/x ≤ b) ∧
      (∀ j : ℕ, j ∈ V ↔ a ≤ ((j:ℝ)+t)/r ∧ ((j:ℝ)+t)/r ≤ b))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  obtain ⟨a, b, hleftU, hleftV, hU, hV⟩ := hmesh
  let P (z : ℝ) := a ≤ z ∧ z ≤ b
  have hinside (z : ℝ) (ha : a < z) (hb : z < b) : P z := ⟨ha.le, hb.le⟩
  have hinterval (z₁ z₂ z₃ : ℝ) (h₁ : z₁ ≤ z₂) (h₂ : z₂ ≤ z₃)
      (hP₁ : P z₁) (hP₃ : P z₃) : P z₂ :=
    ⟨hP₁.1.trans h₁, h₂.trans hP₃.2⟩
  have hfilterU {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+y)/x))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+y)/x)) dec U = U := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hU i).mp hi)
  have hfilterV {dec : DecidablePred (fun i : ℕ => P (((i:ℝ)+t)/r))} :
      @Finset.filter ℕ (fun i : ℕ => P (((i:ℝ)+t)/r)) dec V = V := by
    letI := dec
    exact Finset.filter_eq_self.mpr (fun i hi => (hV i).mp hi)
  let avg := (∑ i : Fin m, f i.val)/(m:ℝ)
  let d := max (b-a) 0
  have hweight : |(∑ i ∈ U, f i) - x*d*avg| ≤ 4 := by
    have hh := MinorMeshWeight.bound a b x y hx P (fun _ hP => hP) hinside
      hinterval U (fun i hi => (hU i).mpr hi) hleftU f m hm hf hp
    rwa [hfilterU] at hh
  have hcount : |(V.card:ℝ)-r*d| ≤ 2 := by
    have hh := MinorMesh.bound a b r t hr P (fun _ hP => hP) hinside
      V (fun i hi => (hV i).mpr hi) hleftV
    rwa [hfilterV] at hh
  have havg := MinorMeshWeight.average_bounds f m hm hf
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have havg₁ : avg ≤ 1 := havg.2.trans
    ((div_le_iff₀ (by linarith only [hm₁] : 0 < (m:ℝ))).mpr (by simpa only [one_mul] using hm₁))
  have hratio : 0 ≤ x/r := div_nonneg hx.le hr.le
  have hprod : x/r*avg*(r*d) = x*d*avg := by
    calc
      _ = (x/r*r)*d*avg := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hr.ne']
  have hdiff : |x*d*avg - x/r*avg*(V.card:ℝ)| ≤ 2*(x/r) := by
    rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hratio havg.1), abs_sub_comm]
    calc
      _ ≤ x/r*avg*2 := mul_le_mul_of_nonneg_left hcount (mul_nonneg hratio havg.1)
      _ ≤ x/r*1*2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left havg₁ hratio) (by norm_num)
      _ = _ := by ring
  change |(∑ i ∈ U, f i) - x/r*avg*(V.card:ℝ)| ≤ 4+2*(x/r)
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hweight
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hdiff
  exact abs_le.mpr ⟨by linarith only [hw₁, hd₁], by linarith only [hw₂, hd₂]⟩

end FiveCycle.MinorMeshCompare
end

/- Upstream section MinorHull. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorHull

set_option maxHeartbeats 850000 in
def interval (P : ℝ → Prop) :=
  ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

set_option maxHeartbeats 850000 in
noncomputable def node (x y : ℝ) (i : ℕ) : ℝ := ((i:ℝ)+y)/x

set_option maxHeartbeats 850000 in
theorem bound {P : ℝ → Prop} (hi : interval P) {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, P a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      4+2*(x/r) := by
  let S := U.image (node x y) ∪ V.image (node r t)
  have hu' {i} (h : i ∈ U) : node x y i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hv' {j} (h : j ∈ V) : node r t j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have hP {a} (h : a ∈ S) : P a := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
      exact (hu i).mp hi₀
    obtain ⟨i,hi₀,rfl⟩ := Finset.mem_image.mp h
    exact (hv i).mp hi₀
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let b := S.max' hs
    have ha : P a := hP (S.min'_mem hs)
    have hb : P b := hP (S.max'_mem hs)
    refine MinorMeshCompare.bound U V x y r t hx hr
      ⟨a,b,(hl _ ha).1,(hl _ ha).2,?_,?_⟩ f m hm hf hp
    · exact fun i => ⟨fun h => ⟨S.min'_le _ (hu' h),S.le_max' _ (hu' h)⟩,
        fun h => (hu i).mpr (hi a _ b h.1 h.2 ha hb)⟩
    · exact fun j => ⟨fun h => ⟨S.min'_le _ (hv' h),S.le_max' _ (hv' h)⟩,
        fun h => (hv j).mpr (hi a _ b h.1 h.2 ha hb)⟩
  have eu : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hu' h⟩
  have ev : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hs ⟨_,hv' h⟩
  rw [eu,ev,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

end FiveCycle.MinorHull
end

/- Upstream section MinorScoreMesh. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorScoreMesh

open FiveCycle.MinorHull FiveCycle.MinorScore

set_option maxHeartbeats 850000 in
theorem bound {P D : ℝ → Prop} {K : ℕ} (hP : Cuts P K) (hi : interval D)
    {x y r t : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hl : ∀ a, D a → -1 ≤ x*a-y ∧ -1 ≤ r*a-t)
    (U V : Finset ℕ)
    (hu : ∀ i, i ∈ U ↔ D (node x y i) ∧ P (node x y i))
    (hv : ∀ j, j ∈ V ↔ D (node r t j) ∧ P (node r t j))
    (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(∑ i ∈ U, f i) - x/r*((∑ i : Fin m, f i.val)/(m:ℝ))*(V.card:ℝ)| ≤
      ((K:ℝ)+1)*(4+2*(x/r)) := by
  obtain ⟨g,hg,hk,he⟩ := hP
  let A (i : ℕ) := g (node x y i)
  let B (i : ℕ) := g (node r t i)
  have ha : ∀ i ∈ U, A i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hb : ∀ i ∈ V, B i ∈ Finset.range (K+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk _))
  have hv' : V.card = ∑ k ∈ Finset.range (K+1), (V.filter fun j => B j = k).card := by
    simpa using (Finset.sum_fiberwise_of_maps_to hb (fun _ => (1:ℕ))).symm
  rw [← Finset.sum_fiberwise_of_maps_to ha f,hv',Nat.cast_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ((K:ℝ)+1)*(4+2*(x/r)) = ∑ _ ∈ Finset.range (K+1), (4+2*(x/r)) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
  rw [hsum]
  refine Finset.sum_le_sum fun k _ => ?_
  let Q := fun a => (D a ∧ P a) ∧ g a = k
  have hq : interval Q := by
    rintro a b c hab hbc ⟨⟨hda,hpa⟩,hea⟩ ⟨⟨hdc,_⟩,hec⟩
    have hgb := le_antisymm ((hg hbc).trans hec.le) (hea.ge.trans (hg hab))
    exact ⟨⟨hi _ _ _ hab hbc hda hdc,(he a b (hea.trans hgb.symm)).mp hpa⟩,hgb⟩
  exact MinorHull.bound hq hx hr (fun a h => hl a h.1.1) _ _
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,hv]) f m hm hf hp

end FiveCycle.MinorScoreMesh
end

/- Upstream section MinorSieveError. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSieveError

set_option maxHeartbeats 850000 in
def val (S : Finset ℕ) := ∏ p ∈ S, p
set_option maxHeartbeats 850000 in
noncomputable def weight (i : ℕ) : ℝ := 1/(i:ℝ)^2
variable {S : Finset ℕ} {R : ℕ}

set_option maxHeartbeats 850000 in
theorem inject (hs : ∀ p ∈ S, p.Prime) : Set.InjOn val ↑S.powerset := by
  have e (T) (ht : T ∈ S.powerset) : (val T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => hs p (Finset.mem_powerset.mp ht hp)
  intro T ht U hu he
  exact (e _ ht).symm.trans ((congrArg Nat.primeFactors he).trans (e _ hu))

set_option maxHeartbeats 850000 in
theorem total (hs : ∀ p ∈ S, p.Prime) :
    (∑ T ∈ S.powerset, weight (val T)) ≤ 2 := by
  rw [← Finset.sum_image (f:=weight) (inject hs)]
  refine MinorSquareTail.total _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.prod_pos fun p hp => (hs p (Finset.mem_powerset.mp ht hp)).pos

set_option maxHeartbeats 850000 in
theorem tail (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R) :
    (∑ T ∈ S.powerset.filter (fun T => R < val T), weight (val T)) ≤ 1/(R:ℝ) := by
  have hi := (inject hs).mono (Finset.coe_subset.mpr
    (Finset.filter_subset (fun T => R < val T) S.powerset))
  rw [← Finset.sum_image (f:=weight) hi]
  refine MinorSquareTail.tail hr _ ?_
  intro i hi
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp ht).2

set_option maxHeartbeats 850000 in
theorem bound (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : Finset ℕ → ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f T| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f T| ≤ weight (val T)*B) :
    |∑ T ∈ S.powerset, f T| ≤ 2*E + 1/(R:ℝ)*B := by
  calc
    _ ≤ ∑ T ∈ S.powerset, |f T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ S.powerset, (weight (val T)*E +
        if R < val T then weight (val T)*B else 0) := by
      refine Finset.sum_le_sum fun T ht => ?_
      split
      · rename_i h
        exact (h2 T ht h).trans (le_add_of_nonneg_left
          (mul_nonneg (by unfold weight; positivity) he))
      · rename_i h
        rw [add_zero]
        exact h1 T ht (le_of_not_gt h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul,← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (total hs) he)
        (mul_le_mul_of_nonneg_right (tail hs hr) hb)

end FiveCycle.MinorSieveError
end

/- Upstream section MinorSieveSum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSieveSum

open FiveCycle.MinorSieveError
variable {S : Finset ℕ} {R : ℕ}

set_option maxHeartbeats 850000 in
def clear (S : Finset ℕ) (n : ℕ) := ∀ p ∈ S, ¬p ∣ n

set_option maxHeartbeats 850000 in
private theorem divides (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    val S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · exact fun h p hp => (Finset.dvd_prod_of_mem (fun x => x) hp).trans h
  intro h
  apply Finset.prod_dvd_of_isRelPrime _ h
  intro p hp q hq hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)

set_option maxHeartbeats 850000 in
theorem avoid (hs : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (if clear S n then (1:ℝ) else 0) =
    ∑ T ∈ S.powerset, if val T ∣ n then (-1:ℝ)^T.card else 0 := by
  let g (p : ℕ) : ℝ := if p ∣ n then -1 else 0
  have h (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (if val T ∣ n then (-1:ℝ)^T.card else 0) = ∏ p ∈ T, g p := by
    simp only [divides (fun p hp => hs p (Finset.mem_powerset.mp hT hp))]
    split
    · rename_i ht
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => (if_pos (ht p hp)).symm
    · rename_i ht
      push Not at ht
      obtain ⟨p,hp,hn⟩ := ht
      exact (Finset.prod_eq_zero hp (show g p = 0 from if_neg hn)).symm
  rw [Finset.sum_congr rfl h,← Finset.prod_one_add]
  split
  · rename_i hc
    exact (Finset.prod_eq_one fun p hp => by simp [g,hc p hp]).symm
  · rename_i hc
    unfold clear at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    exact (Finset.prod_eq_zero hp (show 1+g p = 0 by simp [g,hn])).symm

set_option maxHeartbeats 850000 in
theorem euler (S : Finset ℕ) :
    (∏ p ∈ S, (1-1/(p:ℝ)^2)) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * weight (val T) := by
  simp only [sub_eq_add_neg,Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Finset.prod_neg,weight,val,Nat.cast_prod,one_div,Finset.prod_inv_distrib,
    Finset.prod_pow]

set_option maxHeartbeats 850000 in
theorem split {α : Type} (hs : ∀ p ∈ S, p.Prime)
    (A : Finset α) (N : α → ℕ) (f : α → ℝ) :
    (∑ a ∈ A, if clear S (N a) then f a else 0) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card *
      (∑ a ∈ A, if val T ∣ N a then f a else 0) := by
  have h (a : α) : (if clear S (N a) then f a else 0) =
      (if clear S (N a) then (1:ℝ) else 0) * f a := by split <;> simp
  simp_rw [h,avoid hs,Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem estimate (hs : ∀ p ∈ S, p.Prime) (hr : 0 < R)
    (f : ℕ → ℝ) (a : ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h1 : ∀ T ∈ S.powerset, val T ≤ R → |f (val T) - weight (val T)*a| ≤ weight (val T)*E)
    (h2 : ∀ T ∈ S.powerset, R < val T → |f (val T) - weight (val T)*a| ≤ weight (val T)*B) :
    |(∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T)) -
      (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*B := by
  rw [euler,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  apply MinorSieveError.bound hs hr _ he hb
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h1
  · simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h2

end FiveCycle.MinorSieveSum
end

/- Upstream section MinorScaledRows. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorScaledRows

open FiveCycle.MinorSieveError

set_option maxHeartbeats 850000 in
def denoms (V e : ℕ) := Finset.Ioc (V/e) (2*V/e)
set_option maxHeartbeats 850000 in
def rows (V e : ℕ) :=
  (denoms V e ×ˢ Finset.Icc 1 (2*V/e)).filter fun x => x.2 < x.1

variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem mem (he : 0 < e) (x : ℕ × ℕ) :
    x ∈ rows V e ↔ V < e*x.1 ∧ e*x.1 ≤ 2*V ∧ 0 < x.2 ∧ x.2 < x.1 := by
  simp only [rows,denoms,Finset.mem_filter,Finset.mem_product,Finset.mem_Ioc,Finset.mem_Icc]
  rw [Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,mul_comm x.1 e]
  have hh : x.2 ≤ 2*V/e ↔ x.2*e ≤ 2*V := Nat.le_div_iff_mul_le he
  rw [hh]
  rw [mul_comm e x.1]
  constructor
  · omega
  · rintro ⟨hl,hu,hp,hx⟩
    exact ⟨⟨⟨hl,hu⟩,hp,(Nat.mul_le_mul_right e hx.le).trans hu⟩,hx⟩

set_option maxHeartbeats 850000 in
theorem rows_sum (V e : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ rows V e, f x =
      ∑ s ∈ denoms V e, ∑ d ∈ Finset.Ico 1 s, f (s,d) := by
  rw [rows,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hh := (Finset.mem_Ioc.mp hs).2
  have h : (Finset.Icc 1 (2*V/e)).filter (fun d => d < s) = Finset.Ico 1 s := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [← h,Finset.sum_filter]

set_option maxHeartbeats 850000 in
noncomputable def term (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) : ℝ :=
  ((e:ℝ)/V)*(1/(x.1:ℝ))*B x.1 x.2*F (((e:ℝ)*x.1)/V) ((x.2:ℝ)/x.1)

set_option maxHeartbeats 850000 in
noncomputable def mass (V e : ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∑ x ∈ rows V e, term V e B F x

set_option maxHeartbeats 850000 in
def scale (e : ℕ) (x : ℕ × ℕ) := (e*x.1,e*x.2)

set_option maxHeartbeats 850000 in
theorem rescale (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) (x : ℕ × ℕ) :
    term V 1 B F (scale e x) = weight e * term V e B F x := by
  have hn : (e:ℝ) ≠ 0 := by positivity
  simp only [term,scale,weight,hs,Nat.cast_one,one_mul,Nat.cast_mul,mul_div_mul_left _ _ hn]
  field_simp

set_option maxHeartbeats 850000 in
theorem multiple (he : 0 < e) (hs : ∀ s d, B (e*s) (e*d) = B s d)
    (V : ℕ) (F : ℝ → ℝ → ℝ) :
    (∑ x ∈ rows V 1, if e ∣ x.1.gcd x.2 then term V 1 B F x else 0) =
      weight e * mass V e B F := by
  have h : (rows V 1).filter (fun x => e ∣ x.1.gcd x.2) = (rows V e).image (scale e) := by
    ext x
    simp only [Finset.mem_filter,mem (by decide : 0 < 1),one_mul,Nat.dvd_gcd_iff,
      Finset.mem_image,mem he]
    constructor
    · rintro ⟨⟨hl,hu,hp,hx⟩,⟨s,hs⟩,⟨d,hd⟩⟩
      simp only [hs,hd] at hl hu hp hx
      have hdpos : 0 < d := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hp
      exact ⟨(s,d),⟨hl,hu,hdpos,Nat.lt_of_mul_lt_mul_left hx⟩,
        Prod.ext hs.symm hd.symm⟩
    · rintro ⟨y,⟨hl,hu,hp,hx⟩,rfl⟩
      exact ⟨⟨hl,hu,Nat.mul_pos he hp,Nat.mul_lt_mul_of_pos_left hx he⟩,
        dvd_mul_right _ _,dvd_mul_right _ _⟩
  have hi : Function.Injective (scale e) := by
    intro x y hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.fst hxy))
      (Nat.eq_of_mul_eq_mul_left he (congrArg Prod.snd hxy))
  rw [← Finset.sum_filter,h,Finset.sum_image hi.injOn,mass,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => rescale he hs V F x

end FiveCycle.MinorScaledRows
end

/- Upstream section MinorAxis. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAxis

open FiveCycle.MinorHull FiveCycle.MinorScore FiveCycle.MinorScaledRows

set_option maxHeartbeats 850000 in
noncomputable def mean (m : ℕ) (f : ℕ → ℝ) := (∑ i : Fin m, f i.val) / m
set_option maxHeartbeats 850000 in
noncomputable def mid (R i : ℕ) := node R (1/2) i
set_option maxHeartbeats 850000 in
noncomputable def bit (P : Prop) : ℝ := if P then 1 else 0

variable {P : ℝ → Prop} {R s e V K m : ℕ} {f : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem half (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.range R ↔ 0 < mid R i ∧ mid R i < 1 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_range,mid,node,div_lt_iff₀ h,one_mul]
  refine ⟨fun hi => ⟨by positivity,?_⟩,fun hi => ?_⟩
  · linarith only [show (i:ℝ)+1 ≤ R by exact_mod_cast hi]
  · exact_mod_cast (show (i:ℝ) < R by linarith only [hi.2])

set_option maxHeartbeats 850000 in
private theorem normalize {x r c u v k : ℝ} (hx : 0 < x)
    (h : |u-x/r*c*v| ≤ k*(4+2*(x/r))) :
    |1/x*u-c*(1/r*v)| ≤ k*(4/x+2/r) := by
  have hn : x ≠ 0 := hx.ne'
  rw [show 1/x*u-c*(1/r*v) = (u-x/r*c*v)/x by field_simp,
    abs_div,abs_of_pos hx]
  refine (div_le_div_of_nonneg_right h hx.le).trans_eq ?_
  field_simp

set_option maxHeartbeats 850000 in
private theorem as_sum (S : Finset ℕ) (A : ℕ → Prop) :
    ((S.filter A).card:ℝ) = ∑ i ∈ S, bit (A i) := by
  simp only [bit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 850000 in
theorem angle (hs : 0 < s) (hr : 0 < R) (hc : Cuts P K) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, f i * bit (P ((i:ℝ)/s))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.range R, bit (P (mid R j)))| ≤
    ((K:ℝ)+1)*(4/(s:ℝ)+2/(R:ℝ)) := by
  let D := fun a : ℝ => 0 < a ∧ a < 1
  have hD : interval D := fun _ _ _ hab hbc ha hc => ⟨ha.1.trans_le hab,hbc.trans_lt hc.2⟩
  have hu (i : ℕ) : i ∈ Finset.Ico 1 s ↔ D (node s 0 i) := by
    have hs0 : 0 < (s:ℝ) := by positivity
    simp only [D,node,add_zero,Finset.mem_Ico,lt_div_iff₀ hs0,zero_mul,div_lt_iff₀ hs0,
      one_mul,Nat.cast_lt,Nat.cast_pos]
    omega
  have hl (a : ℝ) (ha : D a) : -1 ≤ (s:ℝ)*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have := ha.1
    constructor <;> linarith only [show 0 ≤ (s:ℝ)*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorScoreMesh.bound hc hD (by positivity) (by positivity) hl
    ((Finset.Ico 1 s).filter (fun i => P (node s 0 i)))
    ((Finset.range R).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,half hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (by positivity) h
  simpa only [mean,mid,node,add_zero,bit,mul_ite,mul_one,mul_zero] using hh

set_option maxHeartbeats 850000 in
theorem edge (hr : 0 < R) (i : ℕ) :
    i ∈ Finset.Ico R (2*R) ↔ 1 < mid R i ∧ mid R i ≤ 2 := by
  have h : 0 < (R:ℝ) := by positivity
  rw [Finset.mem_Ico,mid,node,lt_div_iff₀ h,one_mul,div_le_iff₀ h]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · linarith only [show (R:ℝ) ≤ i by exact_mod_cast hl]
    · linarith only [show (i:ℝ)+1 ≤ 2*R by exact_mod_cast hu]
  rintro ⟨hl,hu⟩
  have h1 : R < i+1 := by exact_mod_cast (show (R:ℝ) < i+1 by linarith only [hl])
  exact ⟨by omega,by exact_mod_cast (show (i:ℝ) < 2*R by linarith only [hu])⟩

set_option maxHeartbeats 850000 in
theorem short (hv : 0 < V) (he : 0 < e) (hr : 0 < R) (hi : interval P) (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/(m:ℝ)) (hp : ∀ i, f (i+m) = f i) :
    |(e:ℝ)/V*(∑ i ∈ denoms V e, f i * bit (P ((e:ℝ)*i/V))) -
      mean m f * (1/(R:ℝ)*∑ j ∈ Finset.Ico R (2*R), bit (P (mid R j)))| ≤
      4/((V:ℝ)/e)+2/(R:ℝ) := by
  let x := (V:ℝ)/e
  have hx : 0 < x := by unfold x; positivity
  let Q := fun a : ℝ => (1 < a ∧ a ≤ 2) ∧ P a
  have hQ : interval Q := fun a b c hab hbc ha hc =>
    ⟨⟨ha.1.1.trans_le hab,hbc.trans hc.1.2⟩,hi a b c hab hbc ha.2 hc.2⟩
  have hn (i : ℕ) : node x 0 i = (e:ℝ)*i/V := by
    rw [node,add_zero,show x = (V:ℝ)/e from rfl,div_div_eq_mul_div,mul_comm]
  have hu (i : ℕ) : i ∈ denoms V e ↔ 1 < node x 0 i ∧ node x 0 i ≤ 2 := by
    have hv' : 0 < (V:ℝ) := by positivity
    rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
      mul_comm i e,hn,lt_div_iff₀ hv',one_mul,div_le_iff₀ hv']
    norm_cast
  have hl (a : ℝ) (ha : Q a) : -1 ≤ x*a-0 ∧ -1 ≤ (R:ℝ)*a-1/2 := by
    have ha' := zero_lt_one.trans ha.1.1
    constructor <;> linarith only [show 0 ≤ x*a by positivity,show 0 ≤ (R:ℝ)*a by positivity]
  have h := MinorHull.bound hQ hx (by positivity) hl
    ((denoms V e).filter (fun i => P (node x 0 i)))
    ((Finset.Ico R (2*R)).filter (fun j => P (mid R j)))
    (fun i => by rw [Finset.mem_filter,hu])
    (fun j => by rw [Finset.mem_filter,edge hr]; rfl) f m hm hf hp
  rw [as_sum,Finset.sum_filter] at h
  have hh := normalize (k:=1) hx (h.trans_eq (one_mul _).symm)
  simpa only [hn,mean,bit,mul_ite,mul_one,mul_zero,one_mul,show 1/x=(e:ℝ)/V by
    rw [one_div,inv_div]] using hh

end FiveCycle.MinorAxis
end

/- Upstream section MinorAxes. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAxes

open FiveCycle.MinorAxis FiveCycle.MinorHull FiveCycle.MinorScore FiveCycle.MinorScaledRows

variable {R V e m K : ℕ} {B : ℕ → ℕ → ℝ} {P : ℝ → ℝ → Prop}
set_option maxHeartbeats 850000 in
noncomputable def vol (R : ℕ) (P : ℝ → ℝ → Prop) :=
  1/(R:ℝ)*∑ j ∈ Finset.range R, 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))

set_option maxHeartbeats 850000 in
theorem length (he : 0 < e) (hV : 0 < V) :
    (e:ℝ)/V*(denoms V e).card ≤ 2 := by
  have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (V:ℝ)),mul_comm (e:ℝ)]
  exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn

set_option maxHeartbeats 850000 in
private theorem denoms_mem (he : 0 < e) {s} (hs : s ∈ denoms V e) :
    V < e*s ∧ e*s ≤ 2*V := by
  rw [denoms,Finset.mem_Ioc,Nat.div_lt_iff_lt_mul he,Nat.le_div_iff_mul_le he,
    mul_comm s e] at hs
  exact hs

set_option maxHeartbeats 850000 in
theorem bound (hr : 0 < R) (hv : 0 < V) (he : 0 < e) (hre : R*e ≤ V)
    (hm : 0 < m) (hb : ∀ s i, 0 ≤ B s i ∧ B s i ≤ 1/(m:ℝ))
    (hp : ∀ s i, B s (i+m) = B s i) (hq : ∀ s i, B (s+m) i = B s i)
    (ha : ∀ u, 1 < u → u ≤ 2 → Cuts (P u) K)
    (hi : ∀ r, 0 < r → r < 1 → interval (fun u => P u r)) :
    |mass V e B (fun u r => bit (P u r)) -
      mean m (fun s => mean m (B s)) * vol R P| ≤ 18*((K:ℝ)+1)/R := by
  let A (s : ℕ) := mean m (B s)
  let u (s : ℕ) := (e:ℝ)*s/V
  let b (s j : ℕ) := bit (P (u s) (mid R j))
  let c (j : ℕ) := 1/(R:ℝ)*∑ q ∈ Finset.Ico R (2*R), bit (P (mid R q) (mid R j))
  let v : ℝ := (e:ℝ)/V
  let X : ℝ := v*∑ s ∈ denoms V e, A s * (1/(R:ℝ)*∑ j ∈ Finset.range R, b s j)
  have vr : 0 < (R:ℝ) := by positivity
  have vv : 0 < (V:ℝ) := by positivity
  have vp : 0 < v := by unfold v; positivity
  have hr' : (R:ℝ) ≤ (V:ℝ)/e := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hre)
  have error (s) (hs : s ∈ denoms V e) :
      |(∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) -
        v*(A s*(1/(R:ℝ)*∑ j ∈ Finset.range R, b s j))| ≤
        v*(((K:ℝ)+1)*(6/R)) := by
    obtain ⟨hl,hu⟩ := denoms_mem he hs
    have hs' : R ≤ s := le_of_lt (Nat.lt_of_mul_lt_mul_left (by
      rw [mul_comm e R]; exact hre.trans_lt hl : e*R < e*s))
    have hu' : 1 < u s ∧ u s ≤ 2 := by
      unfold u
      rw [lt_div_iff₀ vv,one_mul,div_le_iff₀ vv]
      exact_mod_cast And.intro hl hu
    have h := angle (hr.trans_le hs') hr (ha _ hu'.1 hu'.2) hm (hb s) (hp s)
    have hh : 4/(s:ℝ)+2/R ≤ 6/(R:ℝ) := calc
      _ ≤ 4/(R:ℝ)+2/R := add_le_add (div_le_div_of_nonneg_left (by norm_num) vr (by exact_mod_cast hs')) le_rfl
      _ = _ := by ring
    have heq : (∑ i ∈ Finset.Ico 1 s, term V e B (fun a r => bit (P a r)) (s,i)) =
        v*(1/(s:ℝ)*(∑ i ∈ Finset.Ico 1 s, B s i * bit (P (u s) ((i:ℝ)/s)))) := by
      simp only [Finset.mul_sum,term,v,u,mul_assoc]
    rw [heq,← mul_sub,abs_mul,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hh (by positivity))) vp.le
  have hX : |mass V e B (fun a r => bit (P a r)) - X| ≤ 2*(((K:ℝ)+1)*(6/R)) := by
    unfold mass X
    rw [rows_sum,Finset.mul_sum _ _ v,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum error).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ v]
    exact mul_le_mul_of_nonneg_right (length he hv) (by positivity)
  have hav (s) : 0 ≤ A s ∧ A s ≤ 1/(m:ℝ) := MinorMeshWeight.average_bounds _ m hm (hb s)
  have hper (s) : A (s+m) = A s := by simp only [A,mean,hq]
  have he' (j) (hj : j ∈ Finset.range R) :
      |v*(∑ s ∈ denoms V e, A s * b s j) - mean m A * c j| ≤ 6/(R:ℝ) := by
    obtain ⟨hl,hu⟩ := (half hr j).mp hj
    refine (short hv he hr (hi _ hl hu) hm hav hper).trans ?_
    exact (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) vr hr')
      (le_refl (2/(R:ℝ)))).trans_eq (by ring)
  have eX : X = 1/(R:ℝ)*∑ j ∈ Finset.range R, v*∑ s ∈ denoms V e, A s * b s j := by
    simp only [X,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  have hY : |X - mean m A * vol R P| ≤ 6/(R:ℝ) := by
    rw [eX,show vol R P = 1/(R:ℝ)*∑ j ∈ Finset.range R, c j from rfl,
      mul_left_comm (mean m A),Finset.mul_sum _ _ (mean m A),← mul_sub,← Finset.sum_sub_distrib,
      abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/R)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum he')) (by positivity : (0:ℝ) ≤ 1/R)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  refine (abs_sub_le _ X _).trans ((add_le_add hX hY).trans ?_)
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) K]

end FiveCycle.MinorAxes
end

/- Upstream section MinorSpatialScore. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorSpatialScore

open FiveCycle.MinorScore FiveCycle.MinorLine FiveCycle.MinorMidpoint FiveCycle.MinorCase
open FiveCycle.MinorPower FiveCycle.MinorArray FiveCycle.MinorAngleTest FiveCycle.MinorHull

set_option maxHeartbeats 850000 in
private theorem lower (z : Vec) (x a : ℝ) : Cuts (fun r => a ≤ x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.le a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
private theorem upper (z : Vec) (x a : ℝ) : Cuts (fun r => x*tau z r ≤ a) 1 := by
  refine MinorScore.change (MinorProbeCuts.le (x*z.1) (x*z.2) a 0) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
private theorem strict (z : Vec) (x a : ℝ) : Cuts (fun r => a < x*tau z r) 1 := by
  refine MinorScore.change (MinorProbeCuts.lt a 0 (x*z.1) (x*z.2)) fun r => ?_
  rw [mul_zero,add_zero,tau,mul_add,mul_left_comm x r]

set_option maxHeartbeats 850000 in
theorem six (h f : ℕ) (z : Vec) (x y : ℝ) : Cuts (spatial h f z x y) 6 := by
  have hc := both (lower z x 1) (both (upper z x 16) (both (strict z y 1)
    (both (upper z y 2) (both (strict z (h*x) f) (upper z (h*x) (2*f))))))
  refine MinorScore.change hc fun r => ?_
  simp only [spatial,mul_assoc]

set_option maxHeartbeats 850000 in
def allTests (d : Data) (W : Finset (Site d)) (x y r : ℝ) :=
  ∀ a ∈ W, spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r

set_option maxHeartbeats 850000 in
theorem short (d : Data) (W : Finset (Site d)) (x r : ℝ) :
    interval (fun y => allTests d W x y r) := by
  intro a b c hab hbc ha hc p hp
  obtain ⟨⟨hl,hu,h1,h2,h3,h4⟩,ht⟩ := ha p hp
  obtain ⟨⟨_,_,h1',h2',_⟩,_⟩ := hc p hp
  refine ⟨⟨hl,hu,?_,?_,h3,h4⟩,ht⟩
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact h1.trans_le (mul_le_mul_of_nonneg_right hab h)
    · exact h1'.trans_le (mul_le_mul_of_nonpos_right hbc h)
  · rcases le_total 0 (tau p.2 r) with h|h
    · exact (mul_le_mul_of_nonneg_right hbc h).trans h2'
    · exact (mul_le_mul_of_nonpos_right hab h).trans h2

set_option maxHeartbeats 850000 in
def K (d : Data) := 2^(4*n d.b+5)

set_option maxHeartbeats 850000 in
theorem cuts (d : Data) (W : Finset (Site d)) (hw : W.card ≤ 2*n d.b) (x y : ℝ) :
    Cuts (allTests d W x y) (K d) := by
  have hh (a : Site d) (_ha : a ∈ W) :=
    both (six (H d) (total a.1) a.2 x y) (MinorAngleTest.cuts d a)
  refine MinorScore.weaken (MinorScore.all_on (S:=W)
    (A:=fun a r => spatial (H d) (total a.1) a.2 x y r ∧ testAt d a r)
    (k:=fun _ => 6+2^(3*n d.b+4)) hh) ?_
  rw [Finset.sum_const,smul_eq_mul]
  have ha : 2*n d.b ≤ 2^n d.b := by
    have hn := (MinorBudget.base d.hb).1
    have h := Nat.lt_two_pow_self (n:=n d.b - 1)
    have eq : 2^n d.b = 2 * 2^(n d.b-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n d.b)]
    rw [eq]
    omega
  have hb : 6 ≤ (2:ℕ)^(3*n d.b+4) :=
    le_trans (by decide : 6 ≤ 2^4) (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans (Nat.mul_le_mul (hw.trans ha) (Nat.add_le_add_right hb _)) ?_
  rw [← two_mul,← pow_succ',← pow_add,K]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end FiveCycle.MinorSpatialScore
end

/- Upstream section MinorRowsBound. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorRowsBound

open FiveCycle.MinorSieveSum FiveCycle.MinorSieveError FiveCycle.MinorScaledRows
variable {V e : ℕ} {B : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem mass_bound (hV : 0 < V) (he : 0 < e) (hb : ∀ s d, |B s d| ≤ 1)
    (hf : ∀ a r, |F a r| ≤ 15) : |mass V e B F| ≤ 30 := by
  have hv : 0 < (V:ℝ) := by positivity
  have hq : 0 < (e:ℝ) := by positivity
  have hden : ((denoms V e).card:ℝ)*e ≤ 2*V := by
    have hn : (denoms V e).card ≤ 2*V/e := by rw [denoms,Nat.card_Ioc]; exact Nat.sub_le _ _
    exact_mod_cast (Nat.le_div_iff_mul_le he).mp hn
  unfold mass
  rw [rows_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ denoms V e, (e:ℝ)/V*15 := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hs' : 0 < s := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hs).1
      have hs0 : 0 < (s:ℝ) := by positivity
      let t := (e:ℝ)/V*(1/(s:ℝ))
      have ht : 0 ≤ t := by unfold t; positivity
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ Finset.Ico 1 s, t * 1 * 15 := by
          refine Finset.sum_le_sum fun d _ => ?_
          unfold term
          change |t * B s d * _| ≤ _
          rw [abs_mul,abs_mul,abs_of_nonneg ht]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _ _) ht) (hf _ _)
            (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hh : ((Finset.Ico 1 s).card:ℝ) ≤ s := by
            exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico 1 s).card ≤ s)
          refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ t*1*15)).trans ?_
          unfold t
          field_simp
          exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp
      linarith only [hden]

set_option maxHeartbeats 850000 in
noncomputable def clean (V : ℕ) (S : Finset ℕ) (B : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ x ∈ rows V 1, if clear S (x.1.gcd x.2) then term V 1 B F x else 0

set_option maxHeartbeats 850000 in
theorem sieve {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hV : 0 < V) (hb : ∀ s d, |B s d| ≤ 1) (hf : ∀ a r, |F a r| ≤ 15)
    (hscale : ∀ T ∈ S.powerset, ∀ s d, B (val T*s) (val T*d) = B s d)
    {R : ℕ} (hR : 0 < R) {a E : ℝ} (ha : |a| ≤ 30) (he : 0 ≤ E)
    (h : ∀ e, 0 < e → e ≤ R → |mass V e B F-a| ≤ E) :
    |clean V S B F - (∏ p ∈ S, (1-1/(p:ℝ)^2))*a| ≤ 2*E + 1/(R:ℝ)*60 := by
  have hp (T) (ht : T ∈ S.powerset) : 0 < val T :=
    Finset.prod_pos fun p h => (hs p (Finset.mem_powerset.mp ht h)).pos
  let f (e : ℕ) := weight e * mass V e B F
  have eq : clean V S B F = ∑ T ∈ S.powerset, (-1:ℝ)^T.card * f (val T) := by
    rw [clean,MinorSieveSum.split hs]
    refine Finset.sum_congr rfl fun T ht => ?_
    exact congrArg ((-1:ℝ)^T.card * ·) (multiple (hp T ht) (hscale T ht) V F)
  rw [eq]
  apply MinorSieveSum.estimate hs hR f a he (by norm_num)
  · intro T ht hle
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (h _ (hp T ht) hle) hw
  · intro T ht _
    unfold f
    have hw : 0 ≤ weight (val T) := by unfold weight; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (mass_bound hV (hp T ht) hb hf) ha).trans (by norm_num))) hw

end FiveCycle.MinorRowsBound
end

/- Upstream section MinorVisitedPrimes. -/
section
open scoped BigOperators Classical
open FiveCycle.BandFamily FiveCycle.MinorArray FiveCycle.MinorPlace

namespace FiveCycle.MinorVisitedPrimes

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m J b n : ℕ}

set_option maxHeartbeats 850000 in
def support (W : Finset (Place I P m)) : Finset ℕ :=
  W.biUnion fun a => (Finset.univ : Finset (Fin m × ↥I)).image fun z => (a.1 z.1 z.2).val

set_option maxHeartbeats 850000 in
theorem mem_support {W : Finset (Place I P m)} {p : ℕ} :
    p ∈ support W ↔ ∃ a ∈ W, ∃ (i : ↥I) (j : Fin m), p = (a.1 j i).val := by
  constructor
  · intro hp
    obtain ⟨a, ha, hf⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨j,i⟩, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a, ha, i, j, rfl⟩
  · rintro ⟨a, ha, i, j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩⟩

set_option maxHeartbeats 850000 in
theorem prime (hf : Family J b I P) {W : Finset (Place I P m)} {p : ℕ} (hp : p ∈ support W) :
    p.Prime := by
  obtain ⟨a, _, i, j, rfl⟩ := mem_support.mp hp
  exact MinorTag.is_prime hf (a.1 j) i

set_option maxHeartbeats 850000 in
private theorem dvd_product (hf : Family J b I P) (W : Finset (Place I P m)) :
    (∏ p ∈ support W, p) ∣ ∏ a ∈ W, total a.1 := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime hf hp) (prime hf hq)).mpr hpq)
  · intro p hp
    obtain ⟨a, ha, i, j, rfl⟩ := mem_support.mp hp
    exact ((Finset.dvd_prod_of_mem (fun l : ↥I => (a.1 j l).val) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => TagChoice.product (a.1 k)) (Finset.mem_univ j))).trans
      (Finset.dvd_prod_of_mem (fun e => total e.1) ha)

set_option maxHeartbeats 850000 in
theorem bound (hf : Family J b I P) (W : Finset (Place I P m))
    (hR : 2*m*MinorBand.R J b I ≤ n) (hW : W.card ≤ 2*n) :
    (∏ p ∈ support W, p) ≤ 2^(n^2) := by
  let R := MinorBand.R J b I
  have hExp : W.card*(m*R) ≤ n^2 := calc
    _ ≤ (2*n)*(m*R) := Nat.mul_le_mul_right _ hW
    _ = n*(2*m*R) := by ring
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hR
  calc
    _ ≤ ∏ a ∈ W, total a.1 :=
      Nat.le_of_dvd (Finset.prod_pos fun a _ => (MinorPieces.size hf a.1).1) (dvd_product hf W)
    _ ≤ ∏ _a ∈ W, (2:ℕ)^(m*R) :=
      Finset.prod_le_prod' fun a _ => (MinorPieces.size hf a.1).2
    _ = 2^(W.card*(m*R)) := by rw [Finset.prod_const, ← pow_mul, mul_comm (m*R) W.card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hExp

set_option maxHeartbeats 850000 in
theorem visits_bound {β : Type} {ℓ : ℕ} (hf : Family J b I P)
    (hR : 2*m*MinorBand.R J b I ≤ n) (hℓ : 2*(ℓ+1) ≤ n)
    (s t : β → Place I P m) (z : MinorWord.Word β ℓ × MinorWord.Word β ℓ) :
    (∏ p ∈ support (MinorVisits.visits s t z), p) ≤ 2^(n^2) :=
  bound hf _ hR ((MinorVisits.count s t z).trans (by omega))

end FiveCycle.MinorVisitedPrimes
end

/- Upstream section MinorCylinder. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorCylinder

set_option maxHeartbeats 850000 in
theorem fraction (S T : Finset ℕ) (h : T ⊆ S) (ω₀ : (p : ↥S) → Fin (p.val+1)) :
    (((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)).card : ℝ) /
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).card : ℝ) =
        ∏ p ∈ T, 1/((p:ℝ)+1) := by
  let choices (p : ↥S) : Finset (Fin (p.val+1)) :=
    if p.val ∈ T then {ω₀ p} else Finset.univ
  have hfilter :
      ((Finset.univ : Finset ((p : ↥S) → Fin (p.val+1))).filter
        (fun ω => ∀ p : ↥S, p.val ∈ T → ω p = ω₀ p)) =
        Fintype.piFinset choices := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, choices]
    constructor
    · intro hall p
      by_cases hp : p.val ∈ T
      · simpa only [if_pos hp, Finset.mem_singleton] using hall p hp
      · simp only [if_neg hp, Finset.mem_univ]
    · intro hω p hp
      simpa only [if_pos hp, Finset.mem_singleton] using hω p
  have hratio (p : ↥S) :
      ((choices p).card : ℝ) / (Fintype.card (Fin (p.val+1)) : ℝ) =
        if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 := by
    by_cases hp : p.val ∈ T
    · simp only [choices, if_pos hp, Finset.card_singleton, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    · simp only [choices, if_neg hp, Finset.card_univ, Fintype.card_fin]
      exact div_self (by positivity)
  have hST : S.filter (fun p => p ∈ T) = T := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨h hp, hp⟩⟩
  rw [hfilter, Fintype.card_piFinset, Finset.card_univ, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  calc
    _ = ∏ p : ↥S, if p.val ∈ T then 1/((p.val:ℝ)+1) else 1 :=
      Finset.prod_congr rfl fun p _ => hratio p
    _ = ∏ p ∈ S, if p ∈ T then 1/((p:ℝ)+1) else 1 :=
      Finset.prod_coe_sort S (fun p => if p ∈ T then 1/((p:ℝ)+1) else 1)
    _ = _ := by rw [← Finset.prod_filter, hST]

end FiveCycle.MinorCylinder
end

/- Upstream section MinorAgreement. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MinorAgreement

open FiveCycle.MinorEnvironment FiveCycle.MinorPlace FiveCycle.MinorVisitedPrimes
variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}
variable {W : Finset (Place I P m)} {w v : Env I P}

set_option maxHeartbeats 850000 in
def agree (W : Finset (Place I P m)) (w : Env I P) := ∀ a ∈ W, observed a w

set_option maxHeartbeats 850000 in
theorem sub (W : Finset (Place I P m)) : support W ⊆ pool I P := by
  intro p hp
  obtain ⟨a,_,i,j,rfl⟩ := mem_support.mp hp
  exact (index a.1 i j).property

set_option maxHeartbeats 850000 in
theorem agree_iff (hw : agree W w) :
    agree W v ↔ ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p := by
  constructor
  · intro hv p hp
    obtain ⟨a,ha,i,j,he⟩ := mem_support.mp hp
    have hh : p = index a.1 i j := Subtype.ext he
    rw [hh]
    exact (hv a ha i j).trans (hw a ha i j).symm
  intro h a ha i j
  exact (h (index a.1 i j) (mem_support.mpr ⟨a,ha,i,j,rfl⟩)).trans (hw a ha i j)

set_option maxHeartbeats 850000 in
noncomputable def density (W : Finset (Place I P m)) : ℝ :=
  ∏ p ∈ support W, 1/((p:ℝ)+1)

set_option maxHeartbeats 850000 in
theorem fraction (hw : agree W w) :
    (((Finset.univ : Finset (Env I P)).filter (agree W)).card:ℝ) /
      (Finset.univ : Finset (Env I P)).card = density W := by
  have e : (Finset.univ : Finset (Env I P)).filter (agree W) =
      (Finset.univ : Finset (Env I P)).filter
        (fun v => ∀ p : ↥(pool I P), p.val ∈ support W → v p = w p) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, agree_iff hw]
  rw [e]
  exact MinorCylinder.fraction (pool I P) (support W) (sub W) w

end FiveCycle.MinorAgreement
end
