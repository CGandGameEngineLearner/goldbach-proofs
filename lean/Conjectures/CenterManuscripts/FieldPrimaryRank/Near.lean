import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary
import Conjectures.CenterManuscripts.FieldPrimaryRank.Gates

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo

open Adic NumberField Filter
variable {H : Type} [Field H] [NumberField H] {r : ℕ}
def Near (r : ℕ) (A B : Rows H) := ∀ i j, Close (modulus r:H) (A i j) (B i j)

lemma diff_int {x y : H} (h : Close (modulus r:H) x y) : IsIntegral ℤ (x-y) := by
  have hn : (modulus r:H) ≠ 0 := by exact_mod_cast (mod_pos r).ne'
  simpa only [div_mul_cancel₀ _ hn] using IsIntegral.mul h (isIntegral_natCast (modulus r))

lemma close_probe {P : Poly} {x y : Addr → H} (hc : ∀ i, Close (modulus r:H) (x i) (y i))
    (hy : exactP P y) : probe r P x := by
  intro d _ hx
  refine test_of_exact P d r x y hx (fun i => ?_) hc hy
  rw [show (d:H)*y i = (d:H)*x i - d*(x i-y i) by ring]
  exact (hx i).sub ((isIntegral_natCast _).mul (diff_int (hc i)))

variable {W : Projective H} {A B C D : Rows H} {w : Vec H}
lemma close_frame (ha : Near r A B) (h : Frame exactP W B) : Frame (probe r) W A := by
  constructor
  · apply close_probe _ h.1
    rintro (i|⟨k,i⟩)
    · exact Close.fixed _ _
    fin_cases k
    · exact ha i i
    · exact Close.fixed _ _
    · exact Close.fixed _ _
  intro i
  apply close_probe _ (h.2 i)
  rintro (a|⟨k,j⟩)
  · exact Close.fixed _ _
  fin_cases k
  · exact ha i j
  · exact Close.fixed _ _
  · exact Close.fixed _ _

lemma close_bridge (ha : Near r A B) (hc : Near r C D) (h : Bridge exactP W B w D) :
    Bridge (probe r) W A w C := by
  intro i j k l
  apply close_probe _ (h i j k l)
  rintro (a|⟨u,b⟩)
  · exact Close.fixed _ _
  fin_cases u
  · exact ha i b
  · exact Close.fixed _ _
  · exact hc j b

def move {F F' : Type} (σ : F → F') (U : Rows F) : Rows F' := fun i j => σ (U i j)

lemma Near.map (h : Near r A B) (σ : H →+* H) : Near r (move σ A) (move σ B) := by
  intro i j
  have h' := IsIntegral.map_of_comp_eq (RingHom.id ℤ) σ (by ext;simp) (h i j)
  simpa only [Close,move,map_div₀,map_sub,map_natCast] using h'

variable {p : ℕ} [Fact p.Prime] {V : Type} [Field V] [CharZero V]
variable {ι : H →+* V} {j : ℚ_[p] →+* V}

lemma clear_lim {f : ℕ → H} {x : V} (h : Lim ι j f x) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ n, IsIntegral ℤ ((d:H)*f n) := by
  induction h with
  | term z _ b =>
    have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    obtain ⟨d,hd,hi⟩ := ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) b).restrictScalars ℤ).exists_integral_multiple
    rw [zsmul_eq_mul] at hi
    refine ⟨d.natAbs,Int.natAbs_ne_zero.mpr hd,fun n => ?_⟩
    have hb : IsIntegral ℤ ((d.natAbs:H)*b) := by
      rcases le_total 0 d with h|h
      · rw [← Int.cast_natCast,Int.natAbs_of_nonneg h];exact hi
      · rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos h,Int.cast_neg,neg_mul];exact hi.neg
    rw [mul_left_comm];exact (isIntegral_intCast _).mul hb
  | plus _ _ hf hg =>
    obtain ⟨a,ha,fa⟩ := hf
    obtain ⟨b,hb,gb⟩ := hg
    refine ⟨a*b,mul_ne_zero ha hb,fun n => ?_⟩
    rw [Nat.cast_mul,mul_add,mul_assoc,mul_left_comm,mul_assoc]
    exact ((isIntegral_natCast _).mul (fa n)).add ((isIntegral_natCast _).mul (gb n))

lemma pass {x : ℕ → Addr → H} {y : Addr → V} {P : Poly}
    (hl : ∀ a, Lim ι j (fun r => x r a) (y a)) (ht : ∀ᶠ n in u, probe n P (x n)) :
    exactP P y := by
  choose d hd hi using fun a => clear_lim (hl a)
  let D := ∏ a, d a
  have hn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hd a
  apply exact_of_test P hn hl
  filter_upwards [ht,(show ∀ᶠ n in u, D ≤ n from
    (eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _))] with n h h'
  apply h D h'
  intro a
  obtain ⟨z,hz⟩ := (show d a ∣ D from Finset.dvd_prod_of_mem d (Finset.mem_univ a))
  rw [hz,Nat.cast_mul,mul_comm _ (z:H),mul_assoc]
  exact (isIntegral_natCast _).mul (hi a n)

def Tracks (ι : H →+* V) (j : ℚ_[p] →+* V) (U : ℕ → Rows H) (A : Rows V) :=
    ∀ a b, Lim ι j (fun n => U n a b) (A a b)

variable {U Z : ℕ → Rows H} {Y X : Rows V}

lemma pass_frame (h : Tracks ι j U Y) (ht : ∀ᶠ n in u, Frame (probe n) W (U n)) :
    Frame exactP (W.map ι) Y := by
  have co (i) : Lim ι j (fun _ => coeff W i) (coeff (W.map ι) i) := by
    fin_cases i <;> exact Lim.constant _
  constructor
  · refine pass (ι:=ι) (j:=j) (x:=fun n => bundle W (fun a => U n a a) 0 0) ?_ (ht.mono fun _ hn => hn.1)
    rintro (i|⟨k,i⟩)
    · exact co i
    fin_cases k
    · exact h i i
    · exact Lim.zero
    · exact Lim.zero
  intro i
  refine pass (ι:=ι) (j:=j) (x:=fun n => bundle W (U n i) 0 0) ?_ (ht.mono fun _ hn => hn.2 i)
  rintro (a|⟨k,b⟩)
  · exact co a
  fin_cases k
  · exact h i b
  · exact Lim.zero
  · exact Lim.zero

lemma pass_bridge (h : Tracks ι j U Y) (g : Tracks ι j Z X)
    (ht : ∀ᶠ n in u, Bridge (probe n) W (U n) w (Z n)) :
    Bridge exactP (W.map ι) Y (ι ∘ w) X := by
  intro a b k l
  refine pass (ι:=ι) (j:=j) (x:=fun n => bundle W (U n a) w (Z n b)) ?_ (ht.mono fun _ hn => hn a b k l)
  rintro (i|⟨s,i⟩)
  · fin_cases i <;> exact Lim.constant _
  fin_cases s
  · exact h a i
  · exact Lim.constant _
  · exact g b i
end Geo

end
end PRank
