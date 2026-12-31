import Mathlib
import Conjectures.EdgePublic.GeoLandauZeroCapCount.CapCount

noncomputable section

namespace LC.RawCap

open MeasureTheory Metric

def dot₀ (x y : Raw) : ℝ := ∑ i, x i*y i
def sphere₀ (x : Raw) := dot₀ x x = 1
def chord₀ (x y : Raw) := Real.sqrt (∑ i, (x i-y i)^2)
def xyz₀ (z t : ℝ) (i : Fin 3) := if i.val = 0 then Real.sqrt (1-z^2)*Real.cos t
  else if i.val = 1 then Real.sqrt (1-z^2)*Real.sin t else z
def avg₀ (f : Raw → ℝ) :=
  (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..(2*Real.pi), f (xyz₀ z t))/(4*Real.pi)
def amp₀ {n : ℕ} (x : Fin n → Raw) (z : Raw) := ∏ i, chord₀ z (x i)
def beta₀ {n : ℕ} (x : Fin n → Raw) :=
  avg₀ (fun z => amp₀ x z^4)/(avg₀ (fun z => amp₀ x z^2))^2
def config₀ (n : ℕ) (x : Fin n → Raw) := ∀ i, sphere₀ (x i)
def ground₀ (n : ℕ) (x : Fin n → Raw) :=
  config₀ n x ∧ ∀ y, config₀ n y → beta₀ x ≤ beta₀ y

def pack (x : Raw) (hx : sphere₀ x) : Y :=
  ⟨toE (d := 2) x, mem_sphere_zero_iff_norm.mpr
    ((norm_toE_eq_one_iff (d := 2) x).mpr (by simpa only [sphere₀, dot₀, sq] using hx))⟩

lemma unit_plain (x : Y) : sphere₀ (plain x) :=
  (plain_dot x x).trans (dot_self x)

lemma chord_plain (x y : Y) : chord₀ (plain x) (plain y) = dist x y := by
  change _ = dist x.val y.val
  rw [dist_eq_norm]
  exact (norm_toE_eq_sqrt (d := 2) (fun i => x.val i - y.val i)).symm

lemma avg_plain {n : ℕ} (x : Fin n → Y) (k : ℕ) :
    avg₀ (fun z => amp₀ (fun i => plain (x i)) z ^ k) = ∫ y, amp x y ^ k ∂μ := by
  have hc : Continuous (fun y => amp x y ^ k) := (amp_cont x).pow k
  rw [avg₀, polar_int hc.measurable (ci hc)]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
  have he (t : ℝ) : xyz₀ z t = plain (point z t) := (funext (point_apply hz t)).symm
  simp only [he, amp₀, chord_plain, amp]

lemma beta_plain {n : ℕ} (x : Fin n → Y) :
    beta₀ (fun i => plain (x i)) = beta x := by
  rw [beta₀, beta, avg_plain, avg_plain]

theorem answer :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x, ground₀ n x → ∀ z, sphere₀ z →
      ∀ r ∈ Set.Icc (0:ℝ) Real.pi,
      |((Finset.univ.filter (fun i => Real.cos r ≤ dot₀ z (x i))).card : ℝ) -
        (n:ℝ)*(1-Real.cos r)/2| ≤ C*(1+Real.sqrt n*Real.sin r) := by
  obtain ⟨C,hC,h⟩ := LC.result
  refine ⟨C,hC,?_⟩
  intro n hn x hx z hz r hr
  let v (i : Fin n) : Y := pack (x i) (hx.1 i)
  let w : Y := pack z hz
  have hv : Good n v := by
    intro u
    rw [← beta_plain v, ← beta_plain u]
    exact hx.2 (fun i => plain (u i)) (fun i => unit_plain (u i))
  have e : Finset.univ.filter (fun i => Real.cos r ≤ dot₀ z (x i)) =
      Finset.univ.filter (fun i => Real.cos r ≤ dot w (v i)) := by
    refine Finset.filter_congr fun i _ => ?_
    exact (congrArg (fun t => Real.cos r ≤ t) (plain_dot w (v i))).to_iff
  rw [e]
  exact h n hn v hv w r hr

end LC.RawCap

end

theorem Conjectures.EdgePublic.GeoLandauZeroCapCount : (by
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

let amp := fun {n : ℕ} (x : Fin n → X) z => ∏ i, chord z (x i)
let beta := fun {n : ℕ} (x : Fin n → X) =>
 avg (fun z => amp x z^4)/(avg (fun z => amp x z^2))^2
let config := fun (n : ℕ) (x : Fin n → X) => ∀ i, sphere (x i)
let ground := fun (n : ℕ) x => config n x ∧ ∀ y, config n y → beta x ≤ beta y

∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x, ground n x → ∀ z, sphere z →
 ∀ r ∈ Set.Icc (0:ℝ) Real.pi,
 let k := (Finset.univ.filter (fun i => Real.cos r ≤ dot z (x i))).card
 |(k:ℝ)-(n:ℝ)*(1-Real.cos r)/2| ≤ C*(1+Real.sqrt n*Real.sin r))) := by
  exact LC.RawCap.answer
