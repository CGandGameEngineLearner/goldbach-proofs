import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecUpper
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecLower

noncomputable section
namespace GSQ
open GeoLogCrit

lemma spec_estimate (hs : SpecCapEnergy) {P : ℕ → ℝ → ℝ} (h : CQ.Leg P)
    {β : ℝ} (hb : 1 < β) (hb' : β < 201/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → S 2,
      CapScale.Opt 0 x →
      (54:ℝ)^(-β) ≤ (∑' l, equalTerm β P x l) * (n:ℝ)^β ∧
      (∑' l, equalTerm β P x l) * (n:ℝ)^β ≤ C := by
  obtain ⟨C,hC,hh⟩ := spec_partial hs hb hb'
  refine ⟨C,hC,?_⟩
  intro n hn x hx
  obtain ⟨hsum,hup⟩ := spec_series h β x hn C (hh n hn x hx)
  exact ⟨spec_lower h x hn hb hb' hsum,hup⟩

theorem spec_finish (hs : SpecCapEnergy) : (by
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

∀ P : ℕ → ℝ → ℝ, (∀ t, P 0 t = 1) → (∀ t, P 1 t = t) →
 (∀ (l : ℕ) t, ((l:ℝ)+2)*P (l+2) t = (2*(l:ℝ)+3)*t*P (l+1) t-((l:ℝ)+1)*P l t) →

let err := fun (c : ℕ → ℝ) (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) =>
 c 0*((∑ i, w i)-1)^2 +
 ∑' l : ℕ, (2*(l:ℝ)+3)*c (l+1)*(∑ i, ∑ j, w i*w j*P (l+1) (dot (x i) (x j)))

∀ β : ℝ, 1 < β → β < 201/100 →
 ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 let e := err (fun l => (1+(l:ℝ)*((l:ℝ)+1))^(-β)) n x (fun _ => 1/(n:ℝ))
 c ≤ e*(n:ℝ)^β ∧ e*(n:ℝ)^β ≤ C)) := by
  classical
  intro X dot0 sphere0 chord good kernel cost opt P h0 h1 hr err β hb hb'
  obtain ⟨C,hC,hest⟩ := spec_estimate hs (P:=P) ⟨h0,h1,hr⟩ hb hb'
  refine ⟨54^(-β),C,by positivity,hC,?_⟩
  intro n hn x hx e
  let y : Fin n → S 2 := fun i => ⟨toE (d:=2) (x i),by
    rw [mem_sphere_zero_iff_norm,norm_toE_eq_one_iff]
    simpa only [pow_two] using hx.1.1 i⟩
  have cost_eq (w : Fin n → S 2) :
      CapScale.energy 0 w = cost 0 n (fun i => CQ.plain (w i)) := by
    unfold CapScale.energy cost
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : dist (w i) (w j) = chord (CQ.plain (w i)) (CQ.plain (w j)) :=
      dist_toE_eq_chord (d:=2) (CQ.plain (w i)) (CQ.plain (w j))
    rw [CapScale.pair,hd]
    rfl
  have hi : Function.Injective CQ.plain := by
    intro z t h
    apply Subtype.ext
    apply PiLp.ext
    exact congrFun h
  have hy : CapScale.Opt 0 y := by
    refine ⟨fun _ i j h => hx.1.2 (congrArg CQ.plain h),fun w hw => ?_⟩
    rw [cost_eq,cost_eq]
    apply hx.2
    refine ⟨fun i => ?_,hi.comp (hw le_rfl)⟩
    change (∑ k, CQ.plain (w i) k * CQ.plain (w i) k) = 1
    rw [CQ.plain_dot,CQ.dot_self]
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : e = ∑' l, equalTerm β P y l := by
    have hw : (∑ _i : Fin n, 1/(n:ℝ)) = 1 := by simp [hp.ne']
    have hdot (i j : Fin n) : dot0 (x i) (x j) = CQ.dot (y i) (y j) :=
      CQ.plain_dot (y i) (y j)
    unfold e err
    rw [hw,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    simp only [equalTerm,sob,CQ.quad,CQ.Z,hdot]
  rw [he]
  exact hest n hn y hy

end GSQ
