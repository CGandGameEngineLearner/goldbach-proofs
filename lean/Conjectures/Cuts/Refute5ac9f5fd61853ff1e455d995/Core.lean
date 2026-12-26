import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.EtaRH

noncomputable section
open scoped Classical
open Finset Filter MeasureTheory
namespace BH01

abbrev θ : ℝ := 1/100
abbrev β : ℝ := 1/50
abbrev lam : ℝ := 49/50
abbrev gam : ℝ := 49/5000

def q (n : ℕ) : ℝ := (n:ℝ) ^ (-lam)
def interval (y : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Ico (y j) (y (j+1))).filter Nat.Prime

structure Blocks where
  y : ℕ → ℕ
  mono : StrictMono y
  low : ∀ j, 2 ≤ y j
  big : ∀ j, (y j : ℝ) ^ (-(θ/2)) ≤ 1/2
  ratio : ∀ j, (y (j+1):ℝ) ≤ 2 * y j
  mass_lo : ∀ j, 1 ≤ ∑ p ∈ interval y j, q p
  mass_hi : ∀ j, (∑ p ∈ interval y j, q p) ≤ 1 + q (y j)

def cell (B : Blocks) (j : ℕ) : Finset ℕ := interval B.y j
def S (B : Blocks) (j : ℕ) : ℝ := ∑ p ∈ cell B j, q p
def prob (B : Blocks) (j p : ℕ) : ℝ := q p / S B j
def Valid (B : Blocks) (z : ℕ → ℕ) : Prop := ∀ j, z j ∈ cell B j

def count (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card

def total (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (count P n : ℝ)

def integrand (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  ((total P x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)

def spectrum (P : ℕ → Bool) (s : ℂ) : ℂ :=
  s + s * (s-1) * (∫ x in Set.Ici (1:ℝ), integrand P s x)

def zeta (s : ℂ) : ℂ := if s = 1 then 1 else (s-1)*riemannZeta s

def Regular (P : ℕ → Bool) (C : ℝ) : Prop :=
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |total P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (integrand P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (spectrum P) s ∧ AnalyticAt ℂ zeta s

def Same (P : ℕ → Bool) (s : ℂ) : Prop :=
  analyticOrderAt (spectrum P) s = analyticOrderAt zeta s

def deletion (z : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (n.Prime ∧ ∀ i, n ≠ z i)
def edited (z : ℕ → ℕ) (K : Set ℕ) (n : ℕ) : Bool :=
  decide ((n.Prime ∧ ∀ i, n ≠ z i) ∨ n ∈ K)
def dens (z : ℕ → ℕ) : ℝ := ∏' j, (1 - 1 / (z j:ℝ))

def baseSlope : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * (n:ℝ)^(-(1+lam))
def mother (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) * q n * (⌊x/n⌋₊:ℝ)) -
    baseSlope * x
def MotherBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |mother x| ≤ C * x^gam

def cover (B : Blocks) (j n : ℕ) : ℝ :=
  ∑ p ∈ cell B j, if p ∣ n then prob B j p else 0
def cmean (B : Blocks) (I : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ range (n+1) \ I, (1 - cover B j n)
def bias (B : Blocks) (j : ℕ) : ℝ :=
  ∑ p ∈ cell B j, prob B j p / p
def slope (B : Blocks) (I : Finset ℕ) : ℝ :=
  ∏' j : ℕ, if j ∈ I then (1:ℝ) else 1 - bias B j
def E (B : Blocks) (I : Finset ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B I n) - slope B I * x

def corr (B : Blocks) (n : ℕ) : ℝ :=
  q n * ∏ j ∈ range (n+1),
    (1 - (((cell B j).filter (fun p => p ∣ n)).card : ℝ) / S B j)

def Decay (B : Blocks) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |E B ∅ x| ≤ C * x^θ / Real.sqrt (Real.log (2+x))

def Kernel (B : Blocks) : Prop :=
  ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
    (∀ I : Finset ℕ, ∀ x : ℝ, 1 ≤ x →
      |E B I x| ≤ C^(I.card+1) * x^θ / Real.sqrt (Real.log (2+x))) ∧
    ∀ I : Finset ℕ, ∀ h x x' : ℝ, 0 < h → h ≤ 1/2 → h^(-(1/1600 : ℝ)) ≤ x →
      x ≤ x' → x' ≤ (1+h)*x → |E B I x' - E B I x| ≤ C^(I.card+1) * x^θ * h^δ

end BH01

end

noncomputable section
open scoped Classical
open Finset Filter
namespace BH01

def condE (B : Blocks) (s : Finset ℕ) (z : ℕ → ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, cmean B s n * ∏ i ∈ s, if z i ∣ n then (0:ℝ) else 1) -
    slope B s * (∏ i ∈ s, (1 - 1/(z i:ℝ))) * x

def FiniteChoice (B : Blocks) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset ℕ), ∃ z, Valid B z ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 2^N → |condE B s z n| ≤ C * (n:ℝ)^θ

def choiceProd (z z' : ℕ → ℕ) (I J : Finset ℕ) : ℕ :=
  ∏ i ∈ I, if i ∈ J then z i else z' i

def atom (B : Blocks) (z z' : ℕ → ℕ) (I : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ J ∈ I.powerset, (-1:ℝ)^J.card * E B I (x / (choiceProd z z' I J :ℝ))

def dy (k : ℕ) : ℝ := 2^(k+1)
def group (B : Blocks) (s : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun I =>
    (∀ i ∈ I, (B.y i:ℝ) < 2*dy k) ∧ ∃ i ∈ I, dy k ≤ (B.y i:ℝ)

def gridPt (L j i : ℕ) : ℝ := (2:ℝ)^L * (1 + (i:ℝ)/2^j)

def V (B : Blocks) (s : Finset ℕ) (p k : ℕ) (z z' : ℕ → ℕ) (x x' : ℝ) : ℝ :=
  ∑ I ∈ group B s k, (2*(p:ℝ))^I.card *
    ((atom B z z' I x' - atom B z z' I x) / x'^θ)^2

def GridBudget (B : Blocks) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Finset ℕ) (k : ℕ) (z z' : ℕ → ℕ), Valid B z → Valid B z' →
    (∀ L : ℕ, V B s p k z z' 0 (2^L) ≤ C * (dy k)^(-δ)) ∧
    (∀ L j i : ℕ, j < L → i < 2^j →
      V B s p k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)) ≤
      C * (dy k)^(-δ) * (dy j)^(-δ)) ∧
    (∀ N : ℕ, (∑ L ∈ range N, (V B s p k z z' 0 (2^L))^2) ≤ C * dy k) ∧
    (∀ N j i : ℕ, i < 2^j →
      (∑ L ∈ Icc (j+1) N, (V B s p k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))^2)
        ≤ C * dy k)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def wt (B : Blocks) (I : Finset ℕ) : ℝ :=
  ∏ i ∈ I, (B.y i : ℝ)^(-β)

lemma bh_y_pos (B : Blocks) (i : ℕ) : 0 < (B.y i:ℝ) := by
  have := B.low i
  exact_mod_cast (show 0 < B.y i by omega)

lemma wt_pos (B : Blocks) (I : Finset ℕ) : 0 < wt B I :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (bh_y_pos B i) _

lemma bh_z_le {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) (i : ℕ) :
    B.y i ≤ z i ∧ z i < B.y (i+1) :=
  mem_Ico.mp (mem_filter.mp (hz i)).1

lemma bh_z_pos {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) (i : ℕ) : 0 < z i :=
  lt_of_lt_of_le (by decide : 0 < 2) ((B.low i).trans (bh_z_le hz i).1)

lemma choice_pos {B : Blocks} {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    (I J : Finset ℕ) : 0 < choiceProd z z' I J := by
  refine prod_pos fun i _ => ?_
  split_ifs
  · exact bh_z_pos hz _
  · exact bh_z_pos hz' _

lemma choice_wt {B : Blocks} {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    (I J : Finset ℕ) : (choiceProd z z' I J :ℝ)^(-β) ≤ wt B I := by
  induction I using Finset.induction_on with
  | empty => simp [choiceProd, wt]
  | @insert i I hi ih =>
    let e := if i ∈ J then z i else z' i
    have hy : B.y i ≤ e := by
      unfold e
      split_ifs
      · exact (bh_z_le hz i).1
      · exact (bh_z_le hz' i).1
    have he : (B.y i:ℝ) ≤ (e:ℝ) := by exact_mod_cast hy
    have hp : choiceProd z z' (insert i I) J = e * choiceProd z z' I J :=
      prod_insert hi
    have hw : wt B (insert i I) = (B.y i:ℝ)^(-β) * wt B I := prod_insert hi
    rw [hp, hw, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (bh_y_pos B i) he (by norm_num [β]))
      ih (by positivity) (by positivity)

lemma E_zero (B : Blocks) (I : Finset ℕ) : E B I 0 = 0 := by simp [E]

lemma atom_zero (B : Blocks) (z z' : ℕ → ℕ) (I : Finset ℕ) : atom B z z' I 0 = 0 := by
  simp [atom, E_zero]

lemma dy_two (n : ℕ) : 2 ≤ dy n :=
  le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)

lemma dy_positive (n : ℕ) : 0 < dy n := lt_of_lt_of_le (by norm_num) (dy_two n)

def jumpList (h : ℝ) : Finset ℕ := Icc 1 ⌊2 * h^(-(1/1600:ℝ))⌋₊

def jumpMass (h t : ℝ) : ℝ :=
  ∑ n ∈ jumpList h, if t ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*t then (1:ℝ) else 0

lemma jumpMass_nonneg (h t : ℝ) : 0 ≤ jumpMass h t :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma jump_card {h : ℝ} (hh : 0 < h) :
    ((jumpList h).card : ℝ) ≤ 2 * h^(-(1/1600:ℝ)) := by
  simpa [jumpList, Nat.card_Icc] using (Nat.floor_le
    (show 0 ≤ 2 * h^(-(1/1600:ℝ)) by positivity))

lemma jump_event {h t t' : ℝ} (ht : 0 < t) (ht' : t ≤ t') (hu : h ≤ 1/2)
    (hx : t' ≤ (1+h)*t) (hs : t < h^(-(1/1600:ℝ))) (hj : ⌊t⌋₊ ≠ ⌊t'⌋₊) :
    1 ≤ jumpMass h t ∧ (1/2:ℝ) ≤ t := by
  let m := ⌊t'⌋₊
  have hlt : ⌊t⌋₊ < m := lt_of_le_of_ne (Nat.floor_mono ht') hj
  have hml : t < (m:ℝ) := (Nat.floor_lt ht.le).mp hlt
  have hmu := (Nat.floor_le (ht.le.trans ht')).trans hx
  change (m:ℝ) ≤ _ at hmu
  have hmp : 1 ≤ m := by omega
  have hmpr : 1 ≤ (m:ℝ) := by exact_mod_cast hmp
  have hmu' : (m:ℝ) ≤ 2*t :=
    hmu.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  have hmem : m ∈ jumpList h := mem_Icc.mpr ⟨hmp, Nat.le_floor (by linarith)⟩
  refine ⟨?_, by linarith⟩
  unfold jumpMass
  apply le_trans _ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hmem)
  rw [ite_eq_left ⟨hml.le,hmu⟩]

end BH01

end
