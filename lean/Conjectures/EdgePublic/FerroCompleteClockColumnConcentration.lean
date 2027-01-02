import Mathlib
import Conjectures.EdgePublic.FerroCompleteClockColumnConcentration.AssembleFinal

theorem Conjectures.EdgePublic.FerroCompleteClockColumnConcentration : (by classical exact (
let X := fun l:ℕ => Fin 3 → ZMod (l+3)
let E := fun l:ℕ => X l × Fin 3
let V := fun l:ℕ => (l+3)^3
let W := fun l => E l → Finset ℝ
let tip := fun {l:ℕ} (e:E l) => fun i => e.1 i+if i=e.2 then 1 else 0
let perm := fun {l:ℕ} (w:W l) =>
 let A := (Finset.univ:Finset (E l)).biUnion (fun e => (w e).image (fun t => (e,t)))
 (A.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))).foldl
  (fun (p:Equiv.Perm (X l)) z => p.trans (Equiv.swap z.1.1 (tip z.1))) 1
let len := fun {l:ℕ} (w:W l) (x:X l) =>
 ((List.range (V l+1)).filter (fun n => decide (0 < n ∧ (perm w^n) x=x))).headD 0
let wt := fun {l:ℕ} (b:ℝ) (w:W l) =>
 ∏ x:X l, (2*Real.cosh (b*(len w x:ℝ)/2))^((1:ℝ)/len w x)
let clock := fun {l n:ℕ} (e:Fin n → E l) (t:Fin n → ℝ) =>
 fun a:E l => ((Finset.univ:Finset (Fin n)).filter (fun i => e i=a)).image t
let raw := fun l (a b:ℝ) (F:W l → ℝ) => ∑' n:ℕ,
 (a/2)^n/(n.factorial:ℝ)*∑ e:Fin n → E l,
 ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => 1), wt b (clock e t)*F (clock e t)
let av := fun l a b (F:W l → ℝ) => raw l a b F/raw l a b (fun _ => 1)
let Z := Fin 3 → ℤ
let EI := Z × Fin 3
∀ β:ℝ, 0 < β → ∀ a b:ℕ → ℝ,
(∀ l, 0 < a l) → Filter.Tendsto a Filter.atTop (nhds β) →
Filter.Tendsto b Filter.atTop (nhds 0) →
∀ S:Finset EI,
let C := {e:EI // e ∈ S} → Finset ℝ
letI : MeasurableSpace C := MeasurableSpace.comap
 (fun w:C => fun z:{e:EI // e ∈ S} × ℚ =>
  ((w z.1).filter (fun t => t ≤ (z.2:ℝ))).card) inferInstance
let view := fun {l:ℕ} (x:X l) (w:W l) => fun e:{e:EI // e ∈ S} =>
 w ((fun i => x i+(e.1.1 i:ZMod (l+3))),e.1.2)
let read := fun (o:Option ℕ) (F:C → ℝ) l (x:X l) (w:W l) =>
 match o with
 | none => F (view x w)
 | some k => if k < len w x then 1 else 0
let center := fun (o:Option ℕ) (F:C → ℝ) =>
 Filter.limsup (fun l => av l β 0 (read o F l 0)) Filter.atTop
(∀ (o:Option ℕ) (F:C → ℝ), Measurable F →
 (∃ M:ℝ, ∀ z, |F z| ≤ M) →
 Filter.Tendsto (fun l => av l (a l) (b l) (read o F l 0))
  Filter.atTop (nhds (center o F))) ∧
(∀ q:ℕ, ∀ kind:Fin q → Option ℕ, ∀ M ε:ℝ, 0 < M → 0 < ε →
 ∃ c:ℝ, 0 < c ∧ ∃ N:ℕ, ∀ l ≥ N,
 ∀ F:X l → Fin q → C → ℝ,
 (∀ x j, Measurable (F x j) ∧ ∀ z, |F x j z| ≤ M) →
 ∀ coeff:X l → Fin q → ℝ, (∀ x j, |coeff x j| ≤ 1) →
 av l (a l) (b l) (fun w =>
  if |∑ x:X l, ∑ j:Fin q, coeff x j*
   (read (kind j) (F x j) l x w-center (kind j) (F x j))| > ε*(V l:ℝ)
  then 1 else 0) ≤ Real.exp (-c*(V l:ℝ))) ∧
∀ (o:Option ℕ) (F:C → ℝ), Measurable F →
(∃ M:ℝ, ∀ z, |F z| ≤ M) → ∀ ε:ℝ, 0 < ε →
∃ c:ℝ, 0 < c ∧ ∃ r₀ N:ℕ, ∀ l ≥ N, ∀ r:ℕ,
r₀ ≤ r → 0 < r → r ≤ l+3 → ∀ n:ℕ, ∀ p:Fin n → X l,
let B := fun j:Fin n => (Finset.univ:Finset (Fin 3 → Fin r)).image
 (fun z => fun i => p j i+((z i).val:ZMod (l+3)))
(∀ i j, i≠j → Disjoint (B i) (B j)) →
av l (a l) (b l) (fun w =>
 if ∀ j:Fin n,
  |((B j).card:ℝ)⁻¹*(∑ x ∈ B j, read o F l x w)-center o F| > ε
 then 1 else 0) ≤ Real.exp (-c*(n:ℝ)*(r:ℝ)^3))) := by
  classical
  exact FCCC.Asm.full_theorem
