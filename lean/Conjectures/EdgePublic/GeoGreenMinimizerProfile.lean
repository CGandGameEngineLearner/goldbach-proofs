import Mathlib
import Conjectures.EdgePublic.GeoGreenMinimizerProfile.Profile

noncomputable section

namespace GM.RawProfile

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

lemma minimize {n : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin n → Raw} (hx : conf₀ n x)
    (ht : T₀ p x = theta₀ p n) : Min p (fun i => pack (x i) (hx i)) := by
  have hb : BddBelow {y : ℝ | ∃ x, conf₀ n x ∧ T₀ p x = y} := by
    refine ⟨1,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    have h := B_one hp (fun i => pack (v i) (hv i))
    rw [← T_plain _ hp] at h
    exact h
  intro v
  rw [← T_plain _ hp,← T_plain _ hp]
  exact ht.le.trans (csInf_le hb ⟨_,fun i => unit_plain (v i),rfl⟩)

theorem answer :
    ∀ p : ℝ, 0 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ x, conf₀ n x → T₀ p x = theta₀ p n →
    let R := Real.sqrt (n:ℝ)
    (∀ i j, i ≠ j → c ≤ R*chord₀ (x i) (x j)) ∧ ∀ z, sphere₀ z →
    let d := R*sInf (Set.range (fun i => chord₀ z (x i)))
    d ≤ C ∧ c*min 1 d ≤ F₀ x z ∧ F₀ x z ≤ C*min 1 d := by
  intro p hp
  obtain ⟨c,C,hc,hC,h⟩ := result hp
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn x hx ht
  let v := fun i => pack (x i) (hx i)
  obtain ⟨hs,hp'⟩ := h n hn v (minimize hp hx ht)
  constructor
  · intro i j hij
    have he : chord₀ (x i) (x j) = dist (v i) (v j) := chord_plain (v i) (v j)
    rw [he]
    exact hs i j hij
  intro z hz
  let w := pack z hz
  have he (i) : chord₀ z (x i) = dist w (v i) := chord_plain w (v i)
  have he' : F₀ x z = F v w := F_plain v w
  dsimp only
  simp only [he,he']
  exact hp' w

end GM.RawProfile
end

theorem Conjectures.EdgePublic.GeoGreenMinimizerProfile : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

let xyz := fun (z t : ℝ) (i : Fin 3) => if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
 else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
let avg := fun f : X → ℝ => (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz z t))/(4*Real.pi)

let conf := fun (n : ℕ) (x : Fin n → X) => ∀ i, sphere (x i)
let F := fun {n : ℕ} (x : Fin n → X) z =>
 Real.exp ((n:ℝ)*(1/2-Real.log 2))*∏ i, chord z (x i)
let T := fun (p : ℝ) {n : ℕ} (x : Fin n → X) => if p = 0 then
 sSup {y : ℝ | ∃ z, sphere z ∧ F x z = y} else avg (fun z => F x z^p)
let theta := fun p n => sInf {y : ℝ | ∃ x, conf n x ∧ T p x = y}

∀ p : ℝ, 0 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
 ∀ x, conf n x → T p x = theta p n →
 let R := Real.sqrt (n:ℝ)
 (∀ i j, i ≠ j → c ≤ R*chord (x i) (x j)) ∧ ∀ z, sphere z →
 let d := R*sInf (Set.range (fun i => chord z (x i)))
 d ≤ C ∧ c*min 1 d ≤ F x z ∧ F x z ≤ C*min 1 d)) := by
  exact GM.RawProfile.answer
