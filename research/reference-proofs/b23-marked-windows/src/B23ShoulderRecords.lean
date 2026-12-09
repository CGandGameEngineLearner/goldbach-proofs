import B23ShoulderSigned
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Tauto

/-! The finite marked-record layer for the two orientations of the B23 shoulder.
The real representatives below use the exact left logarithmic endpoints;
the integer cells still consist of the same integers. -/
namespace B23ShoulderRecords

open Finset B23ShoulderSigned
open scoped BigOperators Classical
noncomputable section

inductive Direction where
  | original
  | reversed
  deriving DecidableEq

def Direction.first (dir : Direction) (Q : ℕ) : ℕ × ℕ :=
  match dir with
  | .original => (Q/2,Q)
  | .reversed => (Q,2*Q)

def Direction.second (dir : Direction) (Q : ℕ) : ℕ × ℕ :=
  match dir with
  | .original => (Q,2*Q)
  | .reversed => (Q/2,Q)

def clipped (w : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (max w.1 (2^i-1), min w.2 (2^(i+1)-1))

structure Pattern where
  selected : Finset ℕ
  active : Finset ℕ
  inCutoff : Finset ℕ
  activeSide : Bool
  deriving DecidableEq

structure Record where
  activeProduct : ℕ
  roughDivisor : ℕ
  leftRemainder : ℕ
  leftPrime : ℕ
  inactiveProduct : ℕ
  inactiveCutoff : ℕ
  shortDivisor : ℕ
  smoothDivisor : ℕ
  rightRemainder : ℕ
  rightPrime : ℕ
  deriving DecidableEq

namespace Record

def q (z : Record) := z.leftRemainder*z.leftPrime
def v (z : Record) := z.smoothDivisor*z.rightRemainder*z.rightPrime
def a (z : Record) := z.activeProduct*z.leftRemainder
def b (z : Record) := z.roughDivisor*z.smoothDivisor*z.rightRemainder
def x (z : Record) := z.activeProduct*z.q
def y (z : Record) := z.roughDivisor*z.v
def d (P : Pattern) (z : Record) :=
  (if P.activeSide then z.activeProduct else 1)*z.inactiveCutoff*z.shortDivisor
def c (z : Record) := z.smoothDivisor*z.roughDivisor

structure Positive (z : Record) : Prop where
  u : 0 < z.activeProduct
  m : 0 < z.roughDivisor
  a₀ : 0 < z.leftRemainder
  p : 0 < z.leftPrime
  P₀ : 0 < z.inactiveProduct
  cut : 0 < z.inactiveCutoff
  h : 0 < z.shortDivisor
  s : 0 < z.smoothDivisor
  b₀ : 0 < z.rightRemainder
  ℓ : 0 < z.rightPrime

theorem physical_decode (z : Record) :
    z.x = z.a*z.leftPrime ∧ z.y = z.b*z.rightPrime := by
  simp only [x,y,q,v,a,b]
  constructor <;> ring

theorem physical_phase (z : Record) (n : ℕ) :
    ((z.x : ℤ) + z.y - n) = ((z.a*z.leftPrime : ℕ) : ℤ) + (z.b*z.rightPrime : ℕ) - n := by
  rw [z.physical_decode.1, z.physical_decode.2]

end Record

def eligible (α : ℝ) (n i p : ℕ) : Prop :=
  let t := (2:ℝ)^i * (Real.log (n:ℝ))^(α/8)
  p.Prime ∧ ¬p ∣ n ∧ Real.exp t < p ∧ (p:ℝ) ≤ Real.exp (2*t)

def markCount (α : ℝ) (n i a : ℕ) : ℕ := by
  classical
  exact (a.primeFactors.filter (eligible α n i)).card

def choiceCount (α : ℝ) (n : ℕ) (P : Pattern) (a₀ : ℕ) : ℕ :=
  ∏ i ∈ P.selected, (markCount α n i a₀ + if i ∈ P.active then 1 else 0)

def μ (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

/-- The normalized left term and the signed complementary right term,
with both original von Mangoldt weights. -/
def signedWeight (α : ℝ) (n : ℕ) (P : Pattern) (z : Record) : ℂ :=
  (((choiceCount α n P z.leftRemainder : ℝ)⁻¹ *
    ((-1 : ℝ)^P.inCutoff.card * -μ z.shortDivisor) *
    ArithmeticFunction.vonMangoldt z.leftPrime) *
    (μ z.roughDivisor * μ z.smoothDivisor *
      ArithmeticFunction.vonMangoldt z.rightPrime) : ℝ)

structure Tests where
  firstLo : ℝ
  firstHi : ℝ
  secondLo : ℝ
  secondHi : ℝ
  cutoff : ℝ

structure Values where
  a : ℝ
  b : ℝ
  d : ℝ
  c : ℝ

def boundsFor (L R : ℕ × ℕ) (n i j : ℕ) : Tests :=
  let a := clipped L i
  let b := clipped R j
  ⟨Real.log a.1,Real.log a.2,Real.log b.1,Real.log b.2,Real.log (cutoff n)⟩

def bounds (dir : Direction) (n i j : ℕ) : Tests :=
  boundsFor (dir.first (Q n)) (dir.second (Q n)) n i j

def exactValues (P : Pattern) (z : Record) : Values :=
  ⟨Real.log z.a, Real.log z.b, Real.log (z.d P), Real.log z.c⟩

def exactSharp (T : Tests) (v : Values) : Prop :=
  (T.firstLo < v.a ∧ v.a ≤ T.firstHi) ∧ (T.secondLo < v.b ∧ v.b ≤ T.secondHi) ∧
    (v.d ≤ T.cutoff ∧ T.cutoff < v.c)

def keep (T : Tests) (v : Values) (E : ℝ) : Prop :=
  (T.firstLo+E < v.a ∧ v.a ≤ T.firstHi-E) ∧
    (T.secondLo+E < v.b ∧ v.b ≤ T.secondHi-E) ∧
    (v.d ≤ T.cutoff-E ∧ T.cutoff+E < v.c)

def boundary (T : Tests) (v : Values) (E : ℝ) : Prop :=
  (|v.a-T.firstLo| ≤ 2*E ∨ |v.a-T.firstHi| ≤ 2*E) ∨
    (|v.b-T.secondLo| ≤ 2*E ∨ |v.b-T.secondHi| ≤ 2*E) ∨
    (|v.d-T.cutoff| ≤ 2*E ∨ |v.c-T.cutoff| ≤ 2*E)

def close (v w : Values) (E : ℝ) :=
  |v.a-w.a| ≤ E ∧ |v.b-w.b| ≤ E ∧ |v.d-w.d| ≤ E ∧ |v.c-w.c| ≤ E

theorem guard {T : Tests} {v f : Values} {E : ℝ} (he : close v f E) :
    (keep T f E → exactSharp T v) ∧
      (exactSharp T v → ¬keep T f E → boundary T v E) := by
  obtain ⟨ha,hb,hd,hc⟩ := he
  have hA := window_guard (lo := T.firstLo) (hi := T.firstHi) ha
  have hB := window_guard (lo := T.secondLo) (hi := T.secondHi) hb
  have hC := cutoff_guard (T := T.cutoff) hd hc
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨hA.1 h₁,hB.1 h₂,hC.1 h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩ hn
    by_cases h₁' : T.firstLo+E < f.a ∧ f.a ≤ T.firstHi-E
    · by_cases h₂' : T.secondLo+E < f.b ∧ f.b ≤ T.secondHi-E
      · exact Or.inr (Or.inr (hC.2 h₃ (fun h => hn ⟨h₁',h₂',h⟩)))
      · exact Or.inr (Or.inl (hB.2 h₂ h₂'))
    · exact Or.inl (hA.2 h₁ h₁')

def cell (η : ℝ) (x : ℕ) : ℕ := ⌊Real.log (x:ℝ)/η⌋₊
def rep (η : ℝ) (i : ℕ) : ℝ := i*η

structure Grid where
  m : ℕ
  v : ℕ
  q : ℕ
  a₀ : ℕ
  cut : ℕ
  h : ℕ
  s : ℕ
  b₀ : ℕ
  deriving DecidableEq

def grid (η : ℝ) (z : Record) : Grid :=
  ⟨cell η z.roughDivisor,cell η z.v,cell η z.q,cell η z.leftRemainder,
    cell η z.inactiveCutoff,cell η z.shortDivisor,cell η z.smoothDivisor,cell η z.rightRemainder⟩

def base (η : ℝ) (g : Grid) : ℝ :=
  Real.exp (rep η g.m + rep η g.v)

def frozen (n : ℕ) (P : Pattern) (η : ℝ) (g : Grid) : Values :=
  let u := Real.log ((n:ℝ)-base η g)-rep η g.q
  ⟨u+rep η g.a₀, rep η g.m+rep η g.s+rep η g.b₀,
    (if P.activeSide then u else 0)+rep η g.cut+rep η g.h, rep η g.s+rep η g.m⟩

theorem cell_read (η : ℝ) (hη : 0 < η) {x : ℕ} (hx : 0 < x) :
    0 ≤ Real.log (x:ℝ)-rep η (cell η x) ∧
      Real.log (x:ℝ)-rep η (cell η x) ≤ η := by
  have hlog : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hlo := Nat.floor_le (div_nonneg hlog hη.le)
  have hhi := Nat.lt_floor_add_one (Real.log (x:ℝ)/η)
  unfold rep cell
  have h₁ := (le_div_iff₀ hη).mp hlo
  have h₂ := (div_lt_iff₀ hη).mp hhi
  constructor <;> linarith

theorem base_bounds (η : ℝ) (hη : 0 < η) (z : Record) (hz : z.Positive) :
    base η (grid η z) ≤ (z.roughDivisor:ℝ)*z.v ∧
      (z.roughDivisor:ℝ)*z.v ≤ base η (grid η z)*Real.exp (2*η) := by
  have hv : 0 < z.v := Nat.mul_pos (Nat.mul_pos hz.s hz.b₀) hz.ℓ
  have hm' : 0 < (z.roughDivisor:ℝ) := by exact_mod_cast hz.m
  have hv' : 0 < (z.v:ℝ) := by exact_mod_cast hv
  have hm := cell_read η hη hz.m
  have hV := cell_read η hη hv
  have hlog : Real.log ((z.roughDivisor:ℝ)*z.v) =
      Real.log (z.roughDivisor:ℝ)+Real.log (z.v:ℝ) := Real.log_mul hm'.ne' hv'.ne'
  unfold base grid
  dsimp only
  rw [← Real.exp_add, ← Real.exp_log (mul_pos hm' hv'), hlog]
  exact ⟨Real.exp_le_exp.mpr (by linarith [hm.1,hV.1]),
    Real.exp_le_exp.mpr (by linarith [hm.2,hV.2])⟩

theorem log_difference {x y D : ℝ} (hD : 0 < D) (hx : D ≤ x) (hy : x ≤ y) :
    |Real.log x - Real.log y| ≤ (y-x)/D := by
  have hx' := hD.trans_le hx
  have hy' := hx'.trans_le hy
  have h := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne', div_sub_one hx'.ne'] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx' hy))]
  exact (show -(Real.log x - Real.log y) ≤ (y-x)/x by linarith).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hy) hD hx)

theorem reading_error {n : ℕ} {P : Pattern} {η δ σ E : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E)
    {z witness : Record} (hz : z.Positive) (hw : witness.Positive)
    (hg : grid η z = grid η witness) (ht : z.x+z.y=n) (hn : 0 < n)
    (hbulk : (witness.y:ℝ) ≤ (1-δ)*(n:ℝ)) :
    close (exactValues P z) (frozen n P η (grid η z)) E := by
  let C := base η (grid η z)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hC₀ : 0 < C := Real.exp_pos _
  have hC₁ : C ≤ (1-δ)*(n:ℝ) := by
    dsimp only [C]
    rw [hg]
    exact (base_bounds η hη witness hw).1.trans (by simpa [Record.y] using hbulk)
  have hY : C ≤ (z.y:ℝ) ∧ (z.y:ℝ) ≤ C*Real.exp (2*η) := by
    simpa [Record.y,C] using base_bounds η hη z hz
  have hCn : C ≤ (n:ℝ) := by nlinarith only [hC₁, mul_pos hδ hn']
  have hmove : (z.y:ℝ)-C ≤ σ*(n:ℝ) := by
    have hd := mul_le_mul_of_nonneg_left hexp hC₀.le
    have hh := mul_le_mul_of_nonneg_left hCn hσ
    nlinarith only [hY.2,hd,hh]
  have hcast : (z.x:ℝ)+(z.y:ℝ)=n := by exact_mod_cast ht
  have hmin : 0 < δ*(n:ℝ)/2 := by positivity
  have hret : δ*(n:ℝ)/2 ≤ (n:ℝ)-z.y := by
    have hm := mul_le_mul_of_nonneg_right hσδ hn'.le
    linarith only [hmove,hC₁,hm]
  have hlogs := log_difference hmin hret (sub_le_sub_left hY.1 _)
  have hratio : ((n:ℝ)-C-((n:ℝ)-z.y))/(δ*(n:ℝ)/2) ≤ 2*σ/δ := by
    apply (div_le_iff₀ hmin).mpr
    have hc : (2*σ/δ)*(δ*(n:ℝ)/2)=σ*(n:ℝ) := by field_simp
    rw [hc]
    linarith only [hmove]
  have hlog := hlogs.trans hratio
  have hq : 0 < z.q := Nat.mul_pos hz.a₀ hz.p
  have hu' : (z.activeProduct:ℝ) ≠ 0 := by exact_mod_cast hz.u.ne'
  have hq' : (z.q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hu : Real.log (z.activeProduct:ℝ) = Real.log ((n:ℝ)-z.y)-Real.log (z.q:ℝ) := by
    have hx : (n:ℝ)-z.y = (z.activeProduct:ℝ)*z.q := by
      rw [← Nat.cast_mul]
      change (n:ℝ)-z.y = (z.x:ℝ)
      linarith only [hcast]
    rw [hx,Real.log_mul hu' hq']
    ring
  have hqcell := cell_read η hη hq
  have hurem : |Real.log (z.activeProduct:ℝ)-
      (Real.log ((n:ℝ)-C)-rep η (cell η z.q))| ≤ 2*σ/δ+η := by
    rw [hu]
    have hk := abs_le.mp hlog
    exact abs_le.mpr ⟨by linarith [hk.1,hqcell.2],by linarith [hk.2,hqcell.1]⟩
  have ha := cell_read η hη hz.a₀
  have hb := cell_read η hη hz.b₀
  have hm := cell_read η hη hz.m
  have hs := cell_read η hη hz.s
  have hcut := cell_read η hη hz.cut
  have hh := cell_read η hη hz.h
  have ha₀' : (z.leftRemainder:ℝ) ≠ 0 := by exact_mod_cast hz.a₀.ne'
  have hb₀' : (z.rightRemainder:ℝ) ≠ 0 := by exact_mod_cast hz.b₀.ne'
  have hs' : (z.smoothDivisor:ℝ) ≠ 0 := by exact_mod_cast hz.s.ne'
  have hm' : (z.roughDivisor:ℝ) ≠ 0 := by exact_mod_cast hz.m.ne'
  have ht' : (z.inactiveCutoff:ℝ) ≠ 0 := by exact_mod_cast hz.cut.ne'
  have hh' : (z.shortDivisor:ℝ) ≠ 0 := by exact_mod_cast hz.h.ne'
  have huu := abs_le.mp hurem
  have hbudget : 0 ≤ 2*σ/δ := by positivity
  let uf := Real.log ((n:ℝ)-C)-rep η (cell η z.q)
  change |Real.log (z.a:ℝ)-(uf+rep η (cell η z.leftRemainder))| ≤ E ∧
    |Real.log (z.b:ℝ)-(rep η (cell η z.roughDivisor)+rep η (cell η z.smoothDivisor)+
      rep η (cell η z.rightRemainder))| ≤ E ∧
    |Real.log (z.d P:ℝ)-((if P.activeSide then uf else 0)+
      rep η (cell η z.inactiveCutoff)+rep η (cell η z.shortDivisor))| ≤ E ∧
    |Real.log (z.c:ℝ)-(rep η (cell η z.smoothDivisor)+rep η (cell η z.roughDivisor))| ≤ E
  change -(2*σ/δ+η) ≤ Real.log (z.activeProduct:ℝ)-uf ∧
    Real.log (z.activeProduct:ℝ)-uf ≤ 2*σ/δ+η at huu
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Record.a,Nat.cast_mul,Real.log_mul hu' ha₀']
    exact abs_le.mpr ⟨by linarith [huu.1,ha.1],by linarith [huu.2,ha.2]⟩
  · simp only [Record.b,Nat.cast_mul,
      Real.log_mul (mul_ne_zero hm' hs') hb₀', Real.log_mul hm' hs']
    exact abs_le.mpr ⟨by linarith [hm.1,hs.1,hb.1],by linarith [hm.2,hs.2,hb.2]⟩
  · cases hactive : P.activeSide
    · simp only [Record.d,hactive,Bool.false_eq_true,ite_false,one_mul,Nat.cast_mul,
        Real.log_mul ht' hh',zero_add]
      exact abs_le.mpr ⟨by linarith [hcut.1,hh.1],by linarith [hcut.2,hh.2]⟩
    · simp only [Record.d,hactive,ite_true,Nat.cast_mul,
        Real.log_mul (mul_ne_zero hu' ht') hh',Real.log_mul hu' ht']
      exact abs_le.mpr ⟨by linarith [huu.1,hcut.1,hh.1],by linarith [huu.2,hcut.2,hh.2]⟩
  · simp only [Record.c,Nat.cast_mul,Real.log_mul hs' hm']
    exact abs_le.mpr ⟨by linarith [hs.1,hm.1],by linarith [hs.2,hm.2]⟩

theorem sharp_eq_windows (L R : ℕ × ℕ) (n i j : ℕ) (P : Pattern) (z : Record)
    (hz : z.Positive) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2) :
    exactSharp (boundsFor L R n i j) (exactValues P z) ↔
      window L.1 L.2 i z.a ∧ window R.1 R.2 j z.b ∧
      z.d P ≤ cutoff n ∧ cutoff n < z.c := by
  have hA : 0 < z.a := Nat.mul_pos hz.u hz.a₀
  have hB : 0 < z.b := Nat.mul_pos (Nat.mul_pos hz.m hz.s) hz.b₀
  have hD : 0 < z.d P := by
    have hh : 0 < (if P.activeSide then z.activeProduct else 1) := by
      split <;> first | exact hz.u | decide
    exact Nat.mul_pos (Nat.mul_pos hh hz.cut) hz.h
  have hC : 0 < z.c := Nat.mul_pos hz.s hz.m
  simp only [exactSharp,boundsFor,exactValues,window_iff_clipped,mem_Ioc,clipped] at *
  have ltLog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
      Real.log (a:ℝ) < Real.log (b:ℝ) ↔ a < b := by
    rw [Real.log_lt_log_iff (by exact_mod_cast ha) (by exact_mod_cast hb)]
    exact Nat.cast_lt
  have leLog {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
      Real.log (a:ℝ) ≤ Real.log (b:ℝ) ↔ a ≤ b := by
    rw [Real.log_le_log_iff (by exact_mod_cast ha) (by exact_mod_cast hb)]
    exact Nat.cast_le
  simp only [ltLog h₁ hA,leLog hA h₂,ltLog h₃ hB,leLog hB h₄,
    leLog hD hU,ltLog hU hC]

theorem sharp_eq_original (dir : Direction) (n i j : ℕ) (P : Pattern) (z : Record)
    (hz : z.Positive) (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2) :
    exactSharp (bounds dir n i j) (exactValues P z) ↔
      window (dir.first (Q n)).1 (dir.first (Q n)).2 i z.a ∧
      window (dir.second (Q n)).1 (dir.second (Q n)).2 j z.b ∧
      z.d P ≤ cutoff n ∧ cutoff n < z.c :=
  sharp_eq_windows _ _ n i j P z hz hU h₁ h₂ h₃ h₄

def bump (u : ℝ) : ℝ :=
  Real.smoothTransition (u-1)-Real.smoothTransition (u/2-1)

def bumpAt (u j : ℕ) : ℝ := bump ((u:ℝ)/(2:ℝ)^j)

theorem bumpAt_nonneg (u j : ℕ) : 0 ≤ bumpAt u j := by
  unfold bumpAt bump
  apply sub_nonneg.mpr
  apply Real.smoothTransition.monotone
  have h : 0 ≤ (u:ℝ)/(2:ℝ)^j := by positivity
  linarith

theorem bumpAt_support {u j : ℕ} (h : bumpAt u j ≠ 0) :
    2^j < u ∧ u < 4 * 2^j := by
  let x := (u:ℝ)/(2:ℝ)^j
  have hz₁ : ¬x ≤ 1 := by
    intro hle
    apply h
    change Real.smoothTransition (x-1)-Real.smoothTransition (x/2-1)=0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : x-1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x/2-1 ≤ 0),sub_zero]
  have hz₂ : ¬4 ≤ x := by
    intro hle
    apply h
    change Real.smoothTransition (x-1)-Real.smoothTransition (x/2-1)=0
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x-1),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x/2-1),sub_self]
  have hlo := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp (lt_of_not_ge hz₁)
  have hhi := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp (lt_of_not_ge hz₂)
  constructor
  · exact_mod_cast (by simpa only [one_mul] using hlo : (2:ℝ)^j < u)
  · exact_mod_cast hhi

theorem bumpAt_total {u J : ℕ} (hu : 2 ≤ u) (hJ : u ≤ 2^J) :
    ∑ j ∈ range J, bumpAt u j = 1 := by
  have htel (k : ℕ) :
      (∑ j ∈ range k, bumpAt u j) =
      Real.smoothTransition ((u:ℝ)-1)-Real.smoothTransition ((u:ℝ)/(2:ℝ)^k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih]
      simp only [bumpAt,bump,pow_succ,← div_div]
      ring
  rw [htel,Real.smoothTransition.one_of_one_le,Real.smoothTransition.zero_of_nonpos,sub_zero]
  · exact sub_nonpos.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hJ))
  · have hu' : (2:ℝ) ≤ u := by exact_mod_cast hu
    linarith

def bulk (n : ℕ) (δ : ℝ) (z : Record) : Prop :=
  δ*(n:ℝ) ≤ z.y ∧ (z.y:ℝ) ≤ (1-δ)*(n:ℝ)

def largeSquare (α : ℝ) (n : ℕ) (z : Record) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Real.exp ((Real.log (n:ℝ))^(α/8)) < p ∧ p^2 ∣ z.a

def original (α : ℝ) (n : ℕ) (P : Pattern) (T : Tests) (z : Record) : Prop :=
  z.x+z.y=n ∧ exactSharp T (exactValues P z) ∧ ¬largeSquare α n z

/-- These exclusions are separable in the right-side factors. The large-square
test is charged to the exceptional set and never inserted into a rectangle. -/
def excluded (n : ℕ) (Cβ : ℝ) (z : Record) : Prop :=
  ¬((z.smoothDivisor:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ))) ∨
  ¬z.roughDivisor.Coprime n ∨
  ¬(Real.log (n:ℝ)*(z.v.divisors.card:ℝ)^2 ≤ (Real.log (n:ℝ))^Cβ)

def witnesses (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ : ℝ) (j : ℕ) : Finset Record :=
  pool.filter fun z => original α n P T z ∧ bulk n δ z ∧ ¬excluded n Cβ z ∧
    bumpAt z.activeProduct j ≠ 0

def kept (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) (j : ℕ) : Finset Grid :=
  ((witnesses pool n P T α δ Cβ j).image (grid η)).filter fun g => keep T (frozen n P η g) E

def labelHas (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) (z : Record) (j : ℕ) : Prop :=
  z.x+z.y=n ∧ ¬excluded n Cβ z ∧ grid η z ∈ kept pool n P T α δ Cβ η E j

def allocation (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) (z : Record) : ℝ :=
  ∑ j ∈ (range (Nat.log 2 n+1)).filter (labelHas pool n P T α δ Cβ η E z),
    bumpAt z.activeProduct j

def bad (α : ℝ) (n : ℕ) (P : Pattern) (T : Tests) (δ Cβ E : ℝ) (z : Record) : Prop :=
  z.x+z.y=n ∧ (¬bulk n δ z ∨ excluded n Cβ z ∨ largeSquare α n z ∨
    boundary T (exactValues P z) E)

theorem allocation_is_original {pool : Finset Record} {n : ℕ} {P : Pattern} {T : Tests}
    {α δ Cβ η σ E : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E) (hn : 0 < n)
    (hpool : ∀ z ∈ pool, z.Positive ∧ 2 ≤ z.activeProduct)
    {z : Record} (hz : z ∈ pool) (hbad : ¬bad α n P T δ Cβ E z) :
    allocation pool n P T α δ Cβ η E z = if original α n P T z then 1 else 0 := by
  by_cases hT : z.x+z.y=n
  · have hBulk : bulk n δ z := by
      by_contra h
      exact hbad ⟨hT, Or.inl h⟩
    have hExc : ¬excluded n Cβ z := fun h => hbad ⟨hT, Or.inr (Or.inl h)⟩
    have hSq : ¬largeSquare α n z := fun h => hbad ⟨hT, Or.inr (Or.inr (Or.inl h))⟩
    have hBd : ¬boundary T (exactValues P z) E := fun h => hbad ⟨hT, Or.inr (Or.inr (Or.inr h))⟩
    obtain ⟨hp,hu⟩ := hpool z hz
    have huv : z.activeProduct ≤ z.x := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp.a₀ hp.p)
    have hun : z.activeProduct ≤ n := by omega
    have hJ := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le
    unfold allocation
    apply allocation_eq_indicator _ _ _ _ (bumpAt_total hu (hun.trans hJ))
    · rintro ⟨_,hOrig,_⟩ j _ hnon
      have he := reading_error (P := P) hη hδ hσ hσδ hexp hE hp hp rfl hT hn hBulk.2
      have hk : keep T (frozen n P η (grid η z)) E := by
        by_contra hh
        exact hBd ((guard he).2 hOrig hh)
      have hw : z ∈ witnesses pool n P T α δ Cβ j :=
        mem_filter.mpr ⟨hz,⟨hT,hOrig,hSq⟩,hBulk,hExc,hnon⟩
      exact ⟨hT,hExc,mem_filter.mpr ⟨mem_image_of_mem _ hw,hk⟩⟩
    · rintro j _ ⟨_,_,hj⟩
      obtain ⟨him,hkeep⟩ := mem_filter.mp hj
      obtain ⟨w,hw,hg⟩ := mem_image.mp him
      obtain ⟨hwp,_,hwbulk,_,_⟩ := mem_filter.mp hw
      have he := reading_error (P := P) hη hδ hσ hσδ hexp hE hp (hpool w hwp).1 hg.symm hT hn hwbulk.2
      exact ⟨hT,(guard he).1 hkeep,hSq⟩
  · have horig : ¬original α n P T z := fun h => hT h.1
    rw [ite_eq_right horig]
    unfold allocation
    rw [sum_filter]
    exact sum_eq_zero fun j _ => ite_eq_right (fun h => hT h.1)

def originalSum (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests) (α : ℝ) : ℂ :=
  ∑ z ∈ pool.filter (original α n P T), signedWeight α n P z

def rectangleSum (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) : ℂ :=
  ∑ j ∈ range (Nat.log 2 n+1), ∑ g ∈ kept pool n P T α δ Cβ η E j,
    ∑ z ∈ pool.filter (fun z => z.x+z.y=n ∧ ¬excluded n Cβ z ∧ grid η z=g),
      (bumpAt z.activeProduct j : ℂ)*signedWeight α n P z

theorem rectangleSum_eq_allocation (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) :
    rectangleSum pool n P T α δ Cβ η E =
      ∑ z ∈ pool, (allocation pool n P T α δ Cβ η E z : ℂ)*signedWeight α n P z := by
  unfold rectangleSum allocation
  simp only [Complex.ofReal_sum,sum_mul,sum_filter]
  rw [sum_comm (s := pool)]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  by_cases h : z.x+z.y=n ∧ ¬excluded n Cβ z
  · by_cases hc : grid η z ∈ kept pool n P T α δ Cβ η E j <;>
      simp [labelHas,h.1,h.2,hc]
  · have h' (g : Grid) : ¬(z.x+z.y=n ∧ ¬excluded n Cβ z ∧ grid η z=g) :=
      fun hg => h ⟨hg.1,hg.2.1⟩
    have hc : ¬labelHas pool n P T α δ Cβ η E z j := fun hh => h ⟨hh.1,hh.2.1⟩
    simp [h',hc]

theorem signed_rectangle_reconstruction_for (n : ℕ) (P : Pattern) (T : Tests)
    (pool : Finset Record) (α δ Cβ η σ E : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E)
    (hpool : ∀ z ∈ pool, z.Positive ∧ 2 ≤ z.activeProduct) :
    originalSum pool n P T α - rectangleSum pool n P T α δ Cβ η E =
      ∑ z ∈ pool.filter (bad α n P T δ Cβ E),
        ((if original α n P T z then signedWeight α n P z else 0) -
          (allocation pool n P T α δ Cβ η E z : ℂ)*signedWeight α n P z) := by
  rw [rectangleSum_eq_allocation]
  exact signed_exception_identity _ _ _ _ _ (fun _ hz hbad =>
    allocation_is_original hη hδ hσ hσδ hexp hE hn hpool hz hbad)

theorem signed_rectangle_reconstruction (dir : Direction) (n i j : ℕ) (P : Pattern)
    (pool : Finset Record) (α δ Cβ η σ E : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E)
    (hpool : ∀ z ∈ pool, z.Positive ∧ 2 ≤ z.activeProduct) :
    let T := bounds dir n i j
    originalSum pool n P T α - rectangleSum pool n P T α δ Cβ η E =
      ∑ z ∈ pool.filter (bad α n P T δ Cβ E),
        ((if original α n P T z then signedWeight α n P z else 0) -
          (allocation pool n P T α δ Cβ η E z : ℂ)*signedWeight α n P z) :=
  signed_rectangle_reconstruction_for n P (bounds dir n i j) pool α δ Cβ η σ E
    hn hη hδ hσ hσδ hexp hE hpool

def discrepancy (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) (z : Record) : ℂ :=
  (if original α n P T z then signedWeight α n P z else 0) -
    (allocation pool n P T α δ Cβ η E z : ℂ)*signedWeight α n P z

def positionDiscrepancy (pool : Finset Record) (n : ℕ) (P : Pattern) (T : Tests)
    (α δ Cβ η E : ℝ) (x : ℕ) : ℂ :=
  ∑ z ∈ (pool.filter (bad α n P T δ Cβ E)).filter (fun z => z.x=x),
    discrepancy pool n P T α δ Cβ η E z

theorem signed_rectangle_positions (dir : Direction) (n i j : ℕ) (P : Pattern)
    (pool : Finset Record) (A : Finset ℕ) (α δ Cβ η σ E : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E)
    (hpool : ∀ z ∈ pool, z.Positive ∧ 2 ≤ z.activeProduct)
    (hA : ∀ z ∈ pool.filter (bad α n P (bounds dir n i j) δ Cβ E), z.x∈A) :
    let T := bounds dir n i j
    originalSum pool n P T α - rectangleSum pool n P T α δ Cβ η E =
      ∑ x ∈ A, positionDiscrepancy pool n P T α δ Cβ η E x := by
  intro T
  rw [signed_rectangle_reconstruction dir n i j P pool α δ Cβ η σ E
    hn hη hδ hσ hσδ hexp hE hpool]
  exact (sum_fiberwise_of_maps_to hA (discrepancy pool n P T α δ Cβ η E)).symm

theorem signed_rectangle_moment (dir : Direction) (n i j : ℕ) (P : Pattern)
    (pool : Finset Record) (A : Finset ℕ) (α δ Cβ η σ E : ℝ)
    (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/2)
    (hexp : Real.exp (2*η) ≤ 1+σ) (hE : 5*η+2*σ/δ ≤ E)
    (hpool : ∀ z ∈ pool, z.Positive ∧ 2 ≤ z.activeProduct)
    (hA : ∀ z ∈ pool.filter (bad α n P (bounds dir n i j) δ Cβ E), z.x∈A)
    (hc : ∀ x ∈ A, ‖positionDiscrepancy pool n P (bounds dir n i j) α δ Cβ η E x‖ ≤
      (Real.log n)^2*((x.divisors.card : ℝ)^4 * ((n-x).divisors.card : ℝ)^3)) :
    let T := bounds dir n i j
    ‖originalSum pool n P T α - rectangleSum pool n P T α δ Cβ η E‖^2 ≤
      (Real.log n)^4*((A.card:ℝ)*
        ((∑ x ∈ A, (x.divisors.card:ℝ)^16)+(∑ x ∈ A, ((n-x).divisors.card:ℝ)^12))/2) := by
  intro T
  rw [signed_rectangle_positions dir n i j P pool A α δ Cβ η σ E
    hn hη hδ hσ hσδ hexp hE hpool hA]
  exact sparse_divisor_moment A n _ _ hc

structure Left where
  a₀ : ℕ
  p : ℕ
  inactive : ℕ
  inactiveCutoff : ℕ
  h : ℕ
  deriving DecidableEq

structure Right where
  s : ℕ
  b₀ : ℕ
  ℓ : ℕ
  deriving DecidableEq

def Left.key (l : Left) : ℕ := l.a₀*l.p
def Right.key (r : Right) : ℕ := r.s*r.b₀*r.ℓ

abbrev FactorTuple := (ℕ × Left) × (ℕ × Right)

def encode (t : FactorTuple) : Record :=
  ⟨t.1.1,t.2.1,t.1.2.a₀,t.1.2.p,t.1.2.inactive,t.1.2.inactiveCutoff,
    t.1.2.h,t.2.2.s,t.2.2.b₀,t.2.2.ℓ⟩

def decode (z : Record) : FactorTuple :=
  ((z.activeProduct,⟨z.leftRemainder,z.leftPrime,z.inactiveProduct,z.inactiveCutoff,z.shortDivisor⟩),
    (z.roughDivisor,⟨z.smoothDivisor,z.rightRemainder,z.rightPrime⟩))

@[simp] theorem decode_encode (t : FactorTuple) : decode (encode t) = t := by
  rcases t with ⟨⟨_,⟨_,_,_,_,_⟩⟩,⟨_,⟨_,_,_⟩⟩⟩
  rfl

@[simp] theorem encode_decode (z : Record) : encode (decode z) = z := by
  cases z
  rfl

def leftCoeff (α : ℝ) (n : ℕ) (P : Pattern) (l : Left) : ℂ :=
  (((choiceCount α n P l.a₀:ℝ)⁻¹ *
    ((-1:ℝ)^P.inCutoff.card * -μ l.h) *
    ArithmeticFunction.vonMangoldt l.p) : ℝ)

def rightCoeff (r : Right) : ℂ :=
  ((μ r.s * ArithmeticFunction.vonMangoldt r.ℓ) : ℝ)

theorem weight_separates (α : ℝ) (n : ℕ) (P : Pattern) (j : ℕ) (t : FactorTuple) :
    (bumpAt (encode t).activeProduct j : ℂ)*signedWeight α n P (encode t) =
      leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) * rightCoeff t.2.2 := by
  simp only [signedWeight,leftCoeff,rightCoeff,encode,Complex.ofReal_mul]
  ring

def factorPool (U M : Finset ℕ) (L : Finset Left) (R : Finset Right) : Finset Record :=
  ((U ×ˢ L) ×ˢ (M ×ˢ R)).image encode

def cellTuples (U M : Finset ℕ) (L : Finset Left) (R : Finset Right)
    (n : ℕ) (η Cβ : ℝ) (g : Grid) : Finset FactorTuple :=
  ((U ×ˢ (L.filter fun l =>
      cell η l.key=g.q ∧ cell η l.a₀=g.a₀ ∧
      cell η l.inactiveCutoff=g.cut ∧ cell η l.h=g.h)) ×ˢ
    ((M.filter fun m => cell η m=g.m ∧ m.Coprime n) ×ˢ
      (R.filter fun r => cell η r.key=g.v ∧ cell η r.s=g.s ∧ cell η r.b₀=g.b₀ ∧
        (r.s:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10 : ℝ)) ∧
        Real.log (n:ℝ)*(r.key.divisors.card:ℝ)^2 ≤ (Real.log (n:ℝ))^Cβ))).filter
    (fun t => t.1.1*t.1.2.key+t.2.1*t.2.2.key=n)

theorem mem_cellTuples {U M : Finset ℕ} {L : Finset Left} {R : Finset Right}
    {n : ℕ} {η Cβ : ℝ} {g : Grid} {t : FactorTuple} :
    t ∈ cellTuples U M L R n η Cβ g ↔
      t ∈ ((U ×ˢ L) ×ˢ (M ×ˢ R)) ∧
      (encode t).x+(encode t).y=n ∧ ¬excluded n Cβ (encode t) ∧ grid η (encode t)=g := by
  rcases t with ⟨⟨u,l⟩,⟨m,r⟩⟩
  cases g
  simp only [cellTuples, mem_filter, mem_product]
  simp only [grid, Grid.mk.injEq, encode,
    Record.x, Record.y, Record.v, Record.q, Left.key, Right.key, excluded, not_or, not_not]
  tauto

/-- The retained label is a genuine product of independent finite factor
sets, with only the fixed-target equation linking the two sides. -/
theorem rectangle_factors (U M : Finset ℕ) (L : Finset Left) (R : Finset Right)
    (n j : ℕ) (P : Pattern) (α η Cβ : ℝ) (g : Grid) :
    (∑ z ∈ (factorPool U M L R).filter
      (fun z => z.x+z.y=n ∧ ¬excluded n Cβ z ∧ grid η z=g),
        (bumpAt z.activeProduct j : ℂ)*signedWeight α n P z) =
      ∑ t ∈ cellTuples U M L R n η Cβ g,
        leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) * rightCoeff t.2.2 := by
  symm
  refine sum_bij' (fun t _ => encode t) (fun z _ => decode z) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hm,hs⟩ := mem_cellTuples.mp ht
    exact mem_filter.mpr ⟨mem_image_of_mem _ hm,hs⟩
  · intro z hz
    obtain ⟨hm,hs⟩ := mem_filter.mp hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    simpa only [decode_encode] using (mem_cellTuples.mpr ⟨ht,hs⟩ :
      t ∈ cellTuples U M L R n η Cβ g)
  · simp only [decode_encode,implies_true]
  · simp only [encode_decode,implies_true]
  · exact fun t _ => (weight_separates α n P j t).symm

theorem eligible_unique_index {α : ℝ} {n i j p : ℕ}
    (hi : eligible α n i p) (hj : eligible α n j p) : i=j := by
  have horder {a b : ℕ} (ha : eligible α n a p) (hb : eligible α n b p) :
      ¬a < b := by
    intro hab
    have hpow : (2:ℝ)^(a+1) ≤ (2:ℝ)^b :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hab)
    have hmul := mul_le_mul_of_nonneg_right hpow
      (Real.rpow_nonneg (Real.log_natCast_nonneg n) (α/8))
    have he : 2*((2:ℝ)^a * (Real.log (n:ℝ))^(α/8)) ≤
        (2:ℝ)^b * (Real.log (n:ℝ))^(α/8) := by
      rw [pow_succ] at hmul
      linarith only [hmul]
    exact (not_lt_of_ge (ha.2.2.2.trans (Real.exp_le_exp.mpr he))) hb.2.2.1
  exact le_antisymm (le_of_not_gt (horder hj hi)) (le_of_not_gt (horder hi hj))

private theorem prime_dvd_product {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ) :
    p ∣ ∏ i ∈ S, f i ↔ ∃ i ∈ S, p ∣ f i := by
  induction S using Finset.induction with
  | empty => simp [hp.ne_one]
  | insert i s hi ih => simp only [prod_insert hi,hp.dvd_mul,ih,mem_insert,exists_eq_or_imp]

/-- The active and inactive products each determine their individual
selected primes, since their intervals are pairwise disjoint. -/
theorem recover_selected_primes {α : ℝ} {n : ℕ} (S : Finset ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ∈ S, eligible α n i (f i)) (hg : ∀ i ∈ S, eligible α n i (g i))
    (hp : (∏ i ∈ S, f i)=(∏ i ∈ S, g i)) :
    ∀ i ∈ S, f i=g i := by
  intro i hi
  have hfi := hf i hi
  have hd := (prime_dvd_product hfi.1 S f).mpr ⟨i,hi,dvd_rfl⟩
  rw [hp] at hd
  obtain ⟨j,hj,hd⟩ := (prime_dvd_product hfi.1 S g).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hfi.1 (hg j hj).1).mp hd
  have hij := eligible_unique_index (he ▸ hfi) (hg j hj)
  simpa only [← hij] using he

def inactiveEncoding (α : ℝ) (n : ℕ) (P : Pattern) (l : Left) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ P.selected \ P.active, eligible α n i (f i)) ∧
    l.inactive=(∏ i ∈ P.selected \ P.active, f i) ∧
    l.inactiveCutoff=(∏ i ∈ P.inCutoff \ P.active, f i)

theorem inactiveCutoff_determined {α : ℝ} {n : ℕ} {P : Pattern} {l r : Left}
    (hP : P.inCutoff ⊆ P.selected) (hl : inactiveEncoding α n P l)
    (hr : inactiveEncoding α n P r) (he : l.inactive=r.inactive) :
    l.inactiveCutoff=r.inactiveCutoff := by
  obtain ⟨f,hf,hl₁,hl₂⟩ := hl
  obtain ⟨g,hg,hr₁,hr₂⟩ := hr
  have hprod := hl₁.symm.trans (he.trans hr₁)
  have hp := recover_selected_primes _ f g hf hg hprod
  rw [hl₂,hr₂]
  refine prod_congr rfl fun i hi => hp i ?_
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hP hi₁,hi₂⟩

theorem markCount_mul_active (α : ℝ) (n a₀ : ℕ) (ha₀ : a₀ ≠ 0)
    (K : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ K, eligible α n i (f i))
    (hnew : ∀ i ∈ K, ¬f i ∣ a₀) (j : ℕ) :
    markCount α n j ((∏ i ∈ K, f i)*a₀) =
      markCount α n j a₀ + if j∈K then 1 else 0 := by
  let u := ∏ i ∈ K, f i
  have hu : u ≠ 0 := (prod_pos fun i hi => (hf i hi).1.pos).ne'
  have he : u.primeFactors.filter (eligible α n j) =
      if j∈K then {f j} else ∅ := by
    ext p
    by_cases hj : j∈K
    · rw [ite_eq_left hj,mem_singleton]
      constructor
      · intro h
        obtain ⟨hp,he⟩ := mem_filter.mp h
        obtain ⟨i,hi,hd⟩ := (prime_dvd_product he.1 K f).mp (Nat.dvd_of_mem_primeFactors hp)
        have hf' := hf i hi
        have heq := (Nat.prime_dvd_prime_iff_eq he.1 hf'.1).mp hd
        have hij := eligible_unique_index (heq ▸ he) hf'
        simpa only [← hij] using heq
      · rintro rfl
        have hjp := hf j hj
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hjp.1,(prime_dvd_product hjp.1 K f).mpr ⟨j,hj,dvd_rfl⟩,hu⟩,hjp⟩
    · simp only [ite_eq_right hj,notMem_empty,iff_false]
      intro h
      obtain ⟨hp,he⟩ := mem_filter.mp h
      obtain ⟨i,hi,hd⟩ := (prime_dvd_product he.1 K f).mp (Nat.dvd_of_mem_primeFactors hp)
      have hf' := hf i hi
      have heq := (Nat.prime_dvd_prime_iff_eq he.1 hf'.1).mp hd
      exact hj ((eligible_unique_index (heq ▸ he) hf').symm ▸ hi)
  change #((u*a₀).primeFactors.filter (eligible α n j)) = _
  rw [Nat.primeFactors_mul hu ha₀,filter_union,he]
  unfold markCount
  by_cases hj : j∈K
  · have hd : Disjoint ({f j}:Finset ℕ) (a₀.primeFactors.filter (eligible α n j)) := by
      refine disjoint_singleton_left.mpr ?_
      exact fun h => hnew j hj (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)
    rw [ite_eq_left hj,ite_eq_left hj,card_union_of_disjoint hd,card_singleton,Nat.add_comm]
  · simp [hj]

theorem normalization_preserved (α : ℝ) (n a₀ : ℕ) (ha₀ : a₀ ≠ 0)
    (P : Pattern) (f : ℕ → ℕ) (hf : ∀ i ∈ P.active, eligible α n i (f i))
    (hnew : ∀ i ∈ P.active, ¬f i ∣ a₀) :
    (∏ j ∈ P.selected, markCount α n j ((∏ i ∈ P.active, f i)*a₀)) =
      choiceCount α n P a₀ := by
  unfold choiceCount
  exact prod_congr rfl fun j _ => markCount_mul_active α n a₀ ha₀ P.active f hf hnew j

theorem normalization_of_original_record {α : ℝ} {n : ℕ} {P : Pattern} {z : Record}
    (hz : z.Positive) (f : ℕ → ℕ)
    (hf : ∀ i ∈ P.active, eligible α n i (f i))
    (hu : z.activeProduct = ∏ i ∈ P.active, f i)
    (hsq : ¬largeSquare α n z) :
    (∏ j ∈ P.selected, markCount α n j z.a) = choiceCount α n P z.leftRemainder := by
  have hnew (i : ℕ) (hi : i∈P.active) : ¬f i ∣ z.leftRemainder := by
    intro hd
    have hp := hf i hi
    have hu' : f i ∣ z.activeProduct := hu.symm ▸ dvd_prod_of_mem f hi
    have hs : f i^2 ∣ z.a := by
      rw [pow_two]
      exact mul_dvd_mul hu' hd
    have he : Real.exp ((Real.log (n:ℝ))^(α/8)) < (f i:ℝ) :=
      (Real.exp_le_exp.mpr (le_mul_of_one_le_left
        (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))).trans_lt hp.2.2.1
    exact hsq ⟨f i,hp.1,he,hs⟩
  simp only [Record.a,hu]
  exact normalization_preserved α n z.leftRemainder hz.a₀.ne' P f hf hnew

theorem complement_sign {m s : ℕ} (h : m.Coprime s) :
    μ (s*m) = μ m * μ s := by
  unfold μ
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,Int.cast_mul,mul_comm]

theorem truncated_divisor_preserved (P : Pattern) (z : Record) (f : ℕ → ℕ)
    (hu : z.activeProduct=∏ i ∈ P.active, f i)
    (hcut : z.inactiveCutoff=∏ i ∈ P.inCutoff \ P.active, f i)
    (hcase : if P.activeSide then P.active ⊆ P.inCutoff else Disjoint P.active P.inCutoff) :
    z.d P = (∏ i ∈ P.inCutoff, f i)*z.shortDivisor := by
  unfold Record.d
  cases hb : P.activeSide
  · have hdis : Disjoint P.active P.inCutoff := by simpa only [hb, Bool.false_eq_true, ite_false] using hcase
    simp only [Bool.false_eq_true,ite_false,one_mul,hcut,sdiff_eq_self_of_disjoint hdis.symm]
  · have hsub : P.active ⊆ P.inCutoff := by simpa only [hb,ite_true] using hcase
    have he := prod_sdiff (f := f) hsub
    simp only [ite_true,hu,hcut]
    rw [mul_comm (∏ i ∈ P.active, f i),he]

/-- Forward reindexing of the original short product and the original
complementary divisor. The supplied products are read back on the nose. -/
def ofOriginal (a p b ℓ u inactive cut h s m : ℕ) : Record :=
  ⟨u,m,a/u,p,inactive,cut,h,s,b/(s*m),ℓ⟩

theorem original_roundtrip {a p b ℓ u inactive cut h s m : ℕ}
    (hu : u ∣ a) (hb : s*m ∣ b) :
    (ofOriginal a p b ℓ u inactive cut h s m).a=a ∧
      (ofOriginal a p b ℓ u inactive cut h s m).b=b ∧
      (ofOriginal a p b ℓ u inactive cut h s m).c=s*m := by
  refine ⟨Nat.mul_div_cancel' hu,?_,rfl⟩
  simp only [Record.b,ofOriginal]
  rw [mul_comm m s, Nat.mul_div_cancel' hb]

theorem reindex_signed_weight {α : ℝ} {n : ℕ} {P : Pattern} {z : Record}
    (hz : z.Positive) (f : ℕ → ℕ) (hf : ∀ i ∈ P.active, eligible α n i (f i))
    (hu : z.activeProduct=∏ i ∈ P.active, f i)
    (hsq : ¬largeSquare α n z) (hc : z.roughDivisor.Coprime z.smoothDivisor) :
    signedWeight α n P z =
      ((((∏ j ∈ P.selected, markCount α n j z.a : ℕ) : ℝ)⁻¹ *
        ((-1:ℝ)^P.inCutoff.card * -μ z.shortDivisor) *
        ArithmeticFunction.vonMangoldt z.leftPrime) *
        (μ z.c * ArithmeticFunction.vonMangoldt z.rightPrime) : ℝ) := by
  rw [normalization_of_original_record hz f hf hu hsq]
  simp only [Record.c,complement_sign hc,signedWeight]

/-- The rough factor cannot supply an eligible mark. This is the precise
restriction needed when the originally unmarked left side is moved right. -/
theorem opposite_mark_reads_on_remainder (α : ℝ) (k n m t : ℕ)
    (hf : ∀ i p : ℕ, i < ⌊(1/2-α/4)*Real.log (Real.log (n:ℝ))/Real.log 2⌋₊ →
      eligible α n i p → ¬p ∣ m) :
    marked α k n (m*t) ↔ marked α k n t := by
  unfold marked
  dsimp only
  constructor
  · rintro ⟨J,hJ,hc,hs⟩
    refine ⟨J,?_ ,hc,hs⟩
    intro i hi
    obtain ⟨hi',p,hp,hpn,hpmt,hlo,hhi⟩ := hJ i hi
    exact ⟨hi',p,hp,hpn,(hp.dvd_mul.mp hpmt).resolve_left (hf i p hi' ⟨hp,hpn,hlo,hhi⟩),hlo,hhi⟩
  · rintro ⟨J,hJ,hc,hs⟩
    refine ⟨J,?_ ,hc,hs⟩
    intro i hi
    obtain ⟨hi',p,hp,hpn,hpt,hlo,hhi⟩ := hJ i hi
    exact ⟨hi',p,hp,hpn,dvd_mul_of_dvd_right hpt _,hlo,hhi⟩

theorem opposite_mark_reads_on_rough_remainder {α : ℝ} {k n m t : ℕ}
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : 0 < α) (hα' : α < 1)
    (hm : ∀ p : ℕ, p.Prime → p ∣ m →
      Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ)) < (p:ℝ)) :
    marked α k n (m*t) ↔ marked α k n t := by
  apply opposite_mark_reads_on_remainder
  intro i p hi hp hd
  let L := Real.log (n:ℝ)
  let B := ⌊(1/2-α/4)*Real.log L/Real.log 2⌋₊
  have hi' : i+1 ≤ B := Nat.succ_le_of_lt hi
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 ≤ 1/2-α/4 := by linarith
  have hB : (B:ℝ) ≤ (1/2-α/4)*Real.log L/Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hβ (Real.log_nonneg hL)) h₂.le)
  have hpow : (2:ℝ)^B ≤ L^(1/2-α/4 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),
      Real.rpow_def_of_pos hL']
    apply Real.exp_le_exp.mpr
    simpa only [mul_comm] using (le_div_iff₀ h₂).mp hB
  have hEnd : 2*((2:ℝ)^i*L^(α/8)) ≤ L^(3/4 : ℝ) := by
    calc
      _ = (2:ℝ)^(i+1)*L^(α/8) := by rw [pow_succ]; ring
      _ ≤ L^(1/2-α/4 : ℝ)*L^(α/8) :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hi').trans hpow) (by positivity)
      _ = L^(1/2-α/8 : ℝ) := by rw [← Real.rpow_add hL']; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  exact (not_le_of_gt (hm p hp.1 hd)) (hp.2.2.2.trans (Real.exp_le_exp.mpr hEnd))

theorem decode_into_window_rows (L R : ℕ × ℕ) (α : ℝ) (n i j : ℕ)
    (P : Pattern) (z : Record) (hz : z.Positive)
    (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped L i).1)
    (h₂ : 0 < (clipped L i).2)
    (h₃ : 0 < (clipped R j).1)
    (h₄ : 0 < (clipped R j).2)
    (hp : cutoff n < z.leftPrime) (hℓ : cutoff n < z.rightPrime)
    (horig : original α n P (boundsFor L R n i j) z) :
    (z.a,z.leftPrime) ∈ rows n L.1 L.2 (cutoff n) ∧
    (z.b,z.rightPrime) ∈ rows n R.1 R.2 (cutoff n) ∧
    z.d P ≤ cutoff n ∧ cutoff n < z.c := by
  obtain ⟨ht,hs,_⟩ := horig
  obtain ⟨ha,hb,hd,hc⟩ := (sharp_eq_windows L R n i j P z hz hU h₁ h₂ h₃ h₄).mp hs
  have hA : z.a * z.leftPrime ≤ n := z.physical_decode.1 ▸ (show z.x ≤ n by omega)
  have hB : z.b * z.rightPrime ≤ n := z.physical_decode.2 ▸ (show z.y ≤ n by omega)
  have hpa : z.leftPrime ≤ z.a*z.leftPrime :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hz.u hz.a₀)
  have hpb : z.rightPrime ≤ z.b*z.rightPrime :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hz.m hz.s) hz.b₀)
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨ha.1,ha.2.1⟩,
    mem_Ioc.mpr ⟨hp,hpa.trans hA⟩⟩,hA⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hb.1,hb.2.1⟩,
    mem_Ioc.mpr ⟨hℓ,hpb.trans hB⟩⟩,hB⟩,hd,hc⟩

theorem decode_into_original_rows (dir : Direction) (α : ℝ) (n i j : ℕ)
    (P : Pattern) (z : Record) (hz : z.Positive)
    (hU : 0 < cutoff n)
    (h₁ : 0 < (clipped (dir.first (Q n)) i).1)
    (h₂ : 0 < (clipped (dir.first (Q n)) i).2)
    (h₃ : 0 < (clipped (dir.second (Q n)) j).1)
    (h₄ : 0 < (clipped (dir.second (Q n)) j).2)
    (hp : cutoff n < z.leftPrime) (hℓ : cutoff n < z.rightPrime)
    (horig : original α n P (bounds dir n i j) z) :
    (z.a,z.leftPrime) ∈ rows n (dir.first (Q n)).1 (dir.first (Q n)).2 (cutoff n) ∧
    (z.b,z.rightPrime) ∈ rows n (dir.second (Q n)).1 (dir.second (Q n)).2 (cutoff n) ∧
    z.d P ≤ cutoff n ∧ cutoff n < z.c :=
  decode_into_window_rows _ _ α n i j P z hz hU h₁ h₂ h₃ h₄ hp hℓ horig

end
end B23ShoulderRecords
