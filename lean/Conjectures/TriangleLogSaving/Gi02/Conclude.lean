import Conjectures.TriangleLogSaving.Gi02.Terms

open Finset Filter Real DR
open scoped Topology Classical
noncomputable section
namespace PhaseWin

private def ph (a : ℝ) (x : ℕ) :=
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ))

private theorem ph_eq (a : ℝ) (x : ℕ) : e (a*x) = ph a x := by
  unfold e ph
  congr 1
  push_cast
  ring

private theorem mass_ph (C : Finset (ℕ × ℕ)) (a : ℝ) :
    mass C a = ∑ h ∈ C, ph a (h.1*h.2) := by
  simp only [mass,ph_eq]

private theorem mass_one (G : Finset ℕ) (a : ℝ) :
    mass (G.image fun x => (x,1)) a = ∑ x ∈ G, ph a x := by
  rw [mass_ph,sum_image (by intro x _ y _ h; exact congrArg Prod.fst h)]
  simp only [mul_one]

private def gatedRows (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4

private theorem gates (n : ℕ) :
    gate (late n) n = (gatedRows n).filter (fun a => n^2 < a.1^5) ∧
    gate (early n) n = (gatedRows n).filter (fun a => a.1^5 ≤ n^2) ∧
    gate (comp n) n = ((gatedRows n).filter (fun a => a.1^5 ≤ n^2)).filter
      (fun a => ¬ a.2.Prime) ∧
    gate (single n) n = ((Icc 1 n).filter fun x =>
      n ≤ 4*x ∧ 2*x < n ∧ x.Prime ∧ (n-x).Prime).image (fun x => (x,1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext t
    simp only [gate,late,goodRows,gatedRows,mem_filter]
    tauto
  · ext t
    simp only [gate,early,goodRows,gatedRows,mem_filter]
    tauto
  · ext t
    simp only [gate,comp,early,goodRows,gatedRows,mem_filter]
    tauto
  · ext ⟨x,y⟩
    by_cases h : y = 1 <;> simp [gate,single,h,eq_comm,and_assoc,and_left_comm,and_comm]

private theorem eachNorm {a b c : ℂ} {t z : ℝ}
    (h : (‖a‖ + ‖b‖ + ‖c‖)*t^2 ≤ z) :
    ‖a‖*t^2 ≤ z ∧ ‖b‖*t^2 ≤ z ∧ ‖c‖*t^2 ≤ z := by
  refine ⟨?_,?_,?_⟩ <;> apply le_trans _ h <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;>
    linarith [norm_nonneg a,norm_nonneg b,norm_nonneg c]

theorem conclude (move : ∀ c d e : ℝ, before c d e → after c d e) (gi : (open scoped Classical in
let F := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let cD := ∫ a in (1/3:ℝ)..(2/5:ℝ), F a
let cE := Real.log (4/3) + cD
let cU := Real.log (3/2) + ∫ a in (2/5:ℝ)..(1/2:ℝ), F a
∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let G := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime
let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
 let p := a.1
 let u := a.2
 p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
 n < u.minFac^4
let E := A.filter fun a => a.1^5 ≤ n^2
let U := A.filter fun a => n^2 < a.1^5
let D := E.filter fun a => ¬ a.2.Prime
let phase := fun (a : ℝ) (x : ℕ) => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ))
let z := fun (C : Finset (ℕ × ℕ)) (a : ℝ) => ∑ h ∈ C, phase a (h.1*h.2)
let err := fun a : ℝ => ‖z U a - ((cU/cE:ℝ):ℂ)*z E a‖ + ‖z D a - ((cD/cE:ℝ):ℂ)*z E a‖ + ‖z E a - (cE:ℂ)*(∑ x ∈ G, phase a x)‖
∀ θ : ℝ, err θ * (Real.log n)^2 ≤ K*n)) : (open scoped Classical in
let F := fun a : ℝ => Real.log (3-4*a)/(a*(1-a))
let cD := ∫ a in (1/3:ℝ)..(2/5:ℝ), F a
let cE := Real.log (4/3) + cD
let cU := Real.log (3/2) + ∫ a in (2/5:ℝ)..(1/2:ℝ), F a
∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → 1024 ≤ x →
let L := Real.log x
∀ θ : ℝ,
let bad := ((Finset.Ico x (2*x)).filter Even).filter fun n : ℕ =>
 let G := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime ∧ (n-x).Prime
 let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
  let p := a.1
  let u := a.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
  (n-p*u).Prime ∧ n < u.minFac^4
 let E := A.filter fun a => a.1^5 ≤ n^2
 let U := A.filter fun a => n^2 < a.1^5
 let D := E.filter fun a => ¬ a.2.Prime
 let phase := fun (a : ℝ) (x : ℕ) => Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) * (x:ℂ))
 let z := fun (C : Finset (ℕ × ℕ)) (a : ℝ) => ∑ h ∈ C, phase a (h.1*h.2)
 let err := fun a : ℝ => ‖z U a - ((cU/cE:ℝ):ℂ)*z E a‖ + ‖z D a - ((cD/cE:ℝ):ℂ)*z E a‖ + ‖z E a - (cE:ℂ)*(∑ x ∈ G, phase a x)‖
 ∃ a : ℝ, |a-θ| * (x:ℝ) ≤ 1 ∧ (x:ℝ) < err a * L^((17:ℝ)/8)
(bad.card:ℝ)*L^((1:ℝ)/4) ≤ K*x) := by
  intro F cD cE cU
  have hbefore : before (cU/cE) (cD/cE) cE := by
    obtain ⟨B,hB,n₀,hgi⟩ := gi
    refine ⟨B,hB,?_⟩
    filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 1024] with n hn hn'
    intro he
    have aux (a : ℝ) :
        (‖mass (late n) a - ((cU/cE:ℝ):ℂ)*mass (early n) a‖ +
        ‖mass (comp n) a - ((cD/cE:ℝ):ℂ)*mass (early n) a‖ +
        ‖mass (early n) a - (cE:ℂ)*mass (single n) a‖) * (log n)^2 ≤ B*n := by
      rw [single,mass_one,mass_ph,mass_ph,mass_ph]
      exact hgi n hn hn' he a
    exact ⟨fun a => (eachNorm (aux a)).1,fun a => (eachNorm (aux a)).2.1,
      fun a => (eachNorm (aux a)).2.2⟩
  obtain ⟨K,hK,h⟩ := move _ _ _ hbefore
  obtain ⟨x₀,hx⟩ := eventually_atTop.1 h
  refine ⟨K,hK,x₀,?_⟩
  intro x hxx _ L θ
  have hθ := hx x hxx θ
  simp only [allThree,diffAt,fun n => (gates n).1,fun n => (gates n).2.1,
    fun n => (gates n).2.2.1,fun n => (gates n).2.2.2,mass_one] at hθ
  simp only [mass_ph] at hθ
  exact hθ

end PhaseWin
