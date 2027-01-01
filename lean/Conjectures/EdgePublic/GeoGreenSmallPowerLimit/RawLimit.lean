import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Spinor

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

def topF (x : Fin n → Y) := sSup (F x '' univ)
def fee (p : ℝ) (x : Fin n → Y) := if p = 0 then topF x else B p x
def val (p : ℝ) (n : ℕ) := sInf (range (fee (n := n) p))
lemma fc₂ (n : ℕ) : Continuous (Function.uncurry (F (n := n))) := by
  unfold Function.uncurry F amp
  fun_prop

lemma attained (hp : 0 ≤ p) (n : ℕ) :
    ∃ x : Fin n → Y, fee p x = val p n ∧ ∀ v : Fin n → Y, fee p x ≤ fee p v := by
  have hc : Continuous (fee (n := n) p) := by
    change Continuous (fun x : Fin n → Y => fee p x)
    by_cases h : p = 0
    · simp only [fee,h,↓reduceIte,topF]
      exact isCompact_univ.continuous_sSup (f := F (n := n)) (fc₂ n)
    simp only [fee,h,↓reduceIte,B]
    have hc' : Continuous (Function.uncurry (fun (x : Fin n → Y) y => F x y ^ p)) :=
      (fc₂ n).rpow_const fun _ => Or.inr hp
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) hc' isCompact_univ)
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn
    ⟨fun _ => north,mem_univ _⟩ hc.continuousOn
  have h : IsLeast (range (fee p)) (fee p v) :=
    ⟨⟨v,rfl⟩,by rintro _ ⟨u,rfl⟩; exact hv (mem_univ u)⟩
  exact ⟨v,h.csInf_eq.symm,fun u => hv (mem_univ u)⟩

lemma val_le (hp : 0 ≤ p) (x : Fin n → Y) : val p n ≤ fee p x := by
  obtain ⟨_,e,h⟩ := attained hp n
  rw [← e]
  exact h x

end GLim
end

noncomputable section

namespace GLim.RawLimit

open MeasureTheory Metric

def dot₀ (x y : Raw) : ℝ := ∑ i, x i*y i
def sphere₀ (x : Raw) := dot₀ x x = 1
def chord₀ (x y : Raw) := Real.sqrt (∑ i, (x i-y i)^2)
def xyz₀ (z t : ℝ) (i : Fin 3) := if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
  else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
def avg₀ (f : Raw → ℝ) :=
  (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz₀ z t))/(4*Real.pi)
def amp₀ {n : ℕ} (x : Fin n → Raw) (z : Raw) := ∏ i, chord₀ z (x i)
def conf₀ (n : ℕ) (x : Fin n → Raw) := ∀ i, sphere₀ (x i)
def F₀ {n : ℕ} (x : Fin n → Raw) (z : Raw) := A n * amp₀ x z
def T₀ (p : ℝ) {n : ℕ} (x : Fin n → Raw) :=
  if p = 0 then sSup {y : ℝ | ∃ z, sphere₀ z ∧ F₀ x z = y}
  else avg₀ (fun z => F₀ x z^p)
def theta₀ (p : ℝ) (n : ℕ) := sInf {y : ℝ | ∃ x, conf₀ n x ∧ T₀ p x = y}

def pack (x : Raw) (hx : sphere₀ x) : Y :=
  ⟨toE (d := 2) x, mem_sphere_zero_iff_norm.mpr
    ((norm_toE_eq_one_iff (d := 2) x).mpr (by simpa only [sphere₀, dot₀, sq] using hx))⟩

lemma unit_plain (x : Y) : sphere₀ (plain x) :=
  (plain_dot x x).trans (dot_self x)

lemma chord_plain (x y : Y) : chord₀ (plain x) (plain y) = dist x y := by
  change _ = dist x.val y.val
  rw [dist_eq_norm]
  exact (norm_toE_eq_sqrt (d := 2) (fun i => x.val i - y.val i)).symm


lemma F_plain {n : ℕ} (x : Fin n → Y) (y : Y) :
    F₀ (fun i => plain (x i)) (plain y) = F x y := by
  simp only [F₀,amp₀,chord_plain,F,amp]

lemma T_plain {n : ℕ} (x : Fin n → Y) {p : ℝ} (hp : 0 < p) :
    T₀ p (fun i => plain (x i)) = B p x := by
  have hc := Fpc hp x
  rw [T₀, ite_eq_right hp.ne', avg₀,B, polar_int hc.measurable (ci hc)]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
  have he (t : ℝ) : xyz₀ z t = plain (point z t) := (funext (point_apply hz t)).symm
  simp only [he,F_plain]

lemma T_all {n : ℕ} (x : Fin n → Y) {p : ℝ} (hp : 0 ≤ p) :
    T₀ p (fun i => plain (x i)) = fee p x := by
  rcases hp.eq_or_lt with h|h
  · subst p
    rw [T₀,fee,ite_eq_left rfl,ite_eq_left rfl,topF]
    congr 1
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨pack z hz,Set.mem_univ _,(F_plain x (pack z hz)).symm⟩
    · rintro ⟨z,_,rfl⟩
      exact ⟨plain z,unit_plain z,F_plain x z⟩
  rw [fee,ite_eq_right h.ne',T_plain x h]

lemma theta_val {p : ℝ} (hp : 0 ≤ p) : theta₀ p = val p := by
  funext n
  rw [theta₀,val]
  congr 1
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fun i => pack (x i) (hx i),(T_all (fun i => pack (x i) (hx i)) hp).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨fun i => plain (x i),fun i => unit_plain (x i),T_all x hp⟩

end GLim.RawLimit
end
