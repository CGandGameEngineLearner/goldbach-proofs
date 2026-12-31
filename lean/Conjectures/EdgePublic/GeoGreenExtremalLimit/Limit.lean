import Conjectures.EdgePublic.GeoGreenExtremalLimit.Transfer

noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

theorem converges (hp : 0 ≤ p) : ∃ a : ℝ, Tendsto (val p) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := compare_degrees hp (show 0 < ε/3 by positivity)
  let V := val p '' Ici N
  have hV : V.Nonempty := ⟨_,N,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hb : BddBelow V := ⟨0,by rintro _ ⟨n,_,rfl⟩; exact val_nn hp n⟩
  obtain ⟨_,⟨k,hk,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hV
    (lt_add_of_pos_right (sInf V) (show 0 < ε/3 by positivity))
  have h (n : ℕ) (hn : k ≤ n) : sInf V ≤ val p n ∧ val p n < sInf V + ε := by
    have hn' : N ≤ n := le_trans hk hn
    exact ⟨csInf_le hb ⟨n,hn',rfl⟩,by linarith [hN k hk n hn]⟩
  refine ⟨k,fun i hi j hj => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(h i hi).1,(h i hi).2,(h j hj).1,(h j hj).2]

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

theorem answer :
    ∀ p : ℝ, 0 ≤ p → ∃ a : ℝ, Filter.Tendsto (theta₀ p) Filter.atTop (nhds a) := by
  intro p hp
  rw [theta_val hp]
  exact converges hp

end GLim.RawLimit
end
