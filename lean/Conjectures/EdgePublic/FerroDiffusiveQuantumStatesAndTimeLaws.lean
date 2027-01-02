import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.Bo3
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.Bo5Main

theorem Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws : (by classical exact (let X := fun l:ℕ => Fin 3 → ZMod (l+3)
let E := fun l:ℕ => X l × Fin 3
let V := fun l:ℕ => (l+3)^3
let R := fun l:ℕ => (l:ℝ)+3
let Q := fun l => Finset (X l)
let M := fun l => Matrix (Q l) (Q l) ℂ
let tip := fun {l:ℕ} (e:E l) => fun i => e.1 i+if i=e.2 then 1 else 0
let ex := fun {l:ℕ} (A:M l) => ∑' n:ℕ, ((n.factorial:ℂ)⁻¹) • A^n
let H := fun l => Matrix.of (fun A B:Q l => (1/2:ℂ)*∑ e:E l,
 ((if A=B then 1 else 0)-(if A.image (Equiv.swap e.1 (tip e))=B then 1 else 0)):M l)
∀ t b:ℝ, 0 < t → 0 < b →
let heat := fun l => ex (((-t*R l^2:ℝ):ℂ) • H l)
let top := fun {l:ℕ} (p:ℕ) (A B:Q l) => ∑ j ∈ Finset.range (p+1),
 (-1:ℝ)^j*((((A ∩ B).card.choose (p-j)):ℕ):ℝ)/
 ((((V l-2*p+j+1).choose j):ℕ):ℝ)
let rho := fun (sel:Bool) l => Matrix.of (fun A B:Q l =>
 if sel then
  if A.card=B.card ∧ 2*A.card ≤ V l then
   (((V l:ℝ)-2*A.card+1):ℂ)/Matrix.trace (heat l)*
    ∑ C ∈ (Finset.univ:Q l).powersetCard A.card, (top A.card A C:ℂ)*heat l C B
  else 0
 else (Real.exp (-b*A.card):ℂ)*heat l A B/
  (∑ C:Q l, (Real.exp (-b*C.card):ℂ)*heat l C C):M l)
(
let C := fun p : ℕ => Fin p → Fin 3 → ℝ
let box := fun p => Set.Icc (0:C p) (fun _ _ => 1)
let mc := fun p => MeasureTheory.volume.restrict (box p)
let sites := fun (p l : ℕ) (x : C p) => fun j i => ((⌊R l*x j i⌋:ℤ):ZMod (l+3))
let state := fun p l (x : C p) => (Finset.univ : Finset (Fin p)).image (sites p l x)
let orth := fun (M n : ℕ) (f : (p : ℕ) → Fin n → C p → ℂ) =>
 (∀ p ≤ M, ∀ i, MeasureTheory.MemLp (f p i) 2 (mc p)) ∧
 ∀ i j, (∑ p ∈ Finset.range (M+1), ∫ x, star (f p i x)*f p j x ∂mc p)
  = if i=j then 1 else 0
∀ sel : Bool,
let part := fun l => if sel then (Matrix.trace (heat l)).re/((V l:ℝ)+1)
 else (∑ A : Q l, Real.exp (-b*A.card)*(heat l A A).re)
let K := Fin 3 → ℤ
let keep := fun k : K => sel=false ∨ k≠0
let cost := fun k : K => t*2*Real.pi^2*(∑ i, (k i:ℝ)^2)+(if sel then 0 else b)
let Z := Real.exp (∑' k : K, if keep k then -Real.log (1-Real.exp (-cost k)) else 0)
let kernel := fun x y : Fin 3 → ℝ => ∑' k : K, if keep k then
 (Real.exp (-cost k):ℂ)*Complex.exp (Complex.I*((2*Real.pi*(∑ i, (k i:ℝ)*(x i-y i)):ℝ):ℂ)) else 0
let free := fun p (_l : ℕ) (x y : C p) =>
 ((1/Z:ℝ):ℂ)*(∑ σ : Equiv.Perm (Fin p), ∏ i, kernel (x i) (y (σ i)))/(p.factorial:ℂ)
let actual := fun p l (x y : C p) =>
 if (state p l x).card=p ∧ (state p l y).card=p then
 (((V l:ℝ)^p/(p.factorial:ℝ):ℝ):ℂ)*rho sel l (state p l x) (state p l y)
 else 0
(∀ l, Matrix.trace (rho sel l)=1) ∧ Filter.Tendsto part Filter.atTop (nhds Z) ∧
∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ M n : ℕ,
 ∀ f g : (p : ℕ) → Fin n → C p → ℂ, orth M n f → orth M n g →
 ‖∑ p ∈ Finset.range (M+1), ∑ i,
   ∫ x, ∫ y, star (f p i x)*(actual p l x y-free p l x y)*g p i y ∂mc p ∂mc p‖ ≤ ε) ∧
(
let C := Fin 3 → ℝ
let sample := fun {l:ℕ} (x:X l) => fun i => ((x i).val:ℝ)/R l
let smooth := fun f:C → ℂ => ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
 ∀ (x:C) (k:Fin 3 → ℤ), f (fun i => x i+(k i:ℝ))=f x
let create := fun l (f:C → ℂ) => Matrix.of (fun A B:Q l =>
 (Real.sqrt (V l:ℝ):ℂ)⁻¹*∑ x:X l,
  if x ∉ B ∧ A=insert x B then f (sample x) else 0:M l)
let op := fun l (j:Fin 3) (f:C → ℂ) => if j=0 then create l f else
 if j=1 then (create l f).conjTranspose else
 Matrix.of (fun A B:Q l => if A=B then ∑ x ∈ A, f (sample x) else 0:M l)
let K := Fin 3 → ℤ
let O := K →₀ ℕ
let eps := fun k:K => 2*Real.pi^2*∑ i, (k i:ℝ)^2
let energy := fun a:O => a.sum (fun k n => (n:ℝ)*eps k)
let number := fun a:O => a.sum (fun _ n => n)
let w := fun (sel:Bool) (a:O) =>
 if sel then (if a 0=0 then Real.exp (-t*energy a) else 0)
 else Real.exp (-t*energy a-b*(number a:ℝ))
let z := fun sel => ∑' a:O, w sel a
let hat := fun (f:C → ℂ) (k:K) => ∫ x in Set.Icc (0:C) (fun _ => 1),
 Complex.exp (-Complex.I*((2*Real.pi*∑ i, (k i:ℝ)*x i:ℝ):ℂ))*f x
let ac := fun (f:C → ℂ) (a d:O) => ∑ k ∈ a.support,
 if a=d+Finsupp.single k 1 then hat f k*(Real.sqrt ((d k:ℝ)+1):ℂ) else 0
let free := fun (j:Fin 3) (f:C → ℂ) (a d:O) => if j=0 then ac f a d else
 if j=1 then star (ac f d a) else
 ∑ k ∈ a.support, ∑ h ∈ d.support,
  if a=d-Finsupp.single h 1+Finsupp.single k 1 then
   hat f (k-h)*(Real.sqrt (d h:ℝ):ℂ)*
    (Real.sqrt (((((d-(Finsupp.single h 1:O):O) k):ℕ):ℝ)+1):ℂ) else 0
∀ sel:Bool,
Summable (w sel) ∧ 0 < z sel ∧
∀ q:ℕ, ∀ kind:Fin q → Fin 3, ∀ f:Fin q → C → ℂ,
(∀ j, smooth (f j)) → ∀ time:ℕ → Fin q → ℝ, ∀ s:Fin q → ℝ,
(∀ j, Filter.Tendsto (fun l => time l j) Filter.atTop (nhds (s j))) →
let term := fun a:Fin (q+1) → O => if a (Fin.last q)=a 0 then
 ((w sel (a 0)/z sel:ℝ):ℂ)*∏ j:Fin q,
  Complex.exp (Complex.I*((s j*(energy (a j.castSucc)-energy (a j.succ)):ℝ):ℂ))*
   free (kind j) (f j) (a j.castSucc) (a j.succ) else 0
Summable (fun a => ‖term a‖) ∧
Filter.Tendsto (fun l => Matrix.trace (rho sel l*
 (List.ofFn (fun j:Fin q =>
  ex ((Complex.I*((time l j*R l^2:ℝ):ℂ)) • H l)*op l (kind j) (f j)*
   ex ((-Complex.I*((time l j*R l^2:ℝ):ℂ)) • H l))).prod))
 Filter.atTop (nhds (∑' a:Fin (q+1) → O, term a))))) := by
  intro X E V R Q M tip ex H t b ht hb heat top rho
  have hH : ∀ l, H l = FerroDQSTL.H l := fun l => by
    ext A B; dsimp only [H, FerroDQSTL.H, Matrix.of_apply, tip, FerroDQSTL.tip]
    congr 1
  have hheat : ∀ l, heat l = FerroDQSTL.heat l t := fun l => by
    dsimp only [heat, FerroDQSTL.heat, ex, FerroDQSTL.ex]; rw [hH l]
  have hrho : ∀ sel l, rho sel l = FerroDQSTL.rho sel t b l := fun sel l => by
    ext A B; dsimp only [rho, FerroDQSTL.rho, Matrix.of_apply]
    by_cases hs : sel = true
    · rw [ite_eq_left hs, ite_eq_left hs]
      by_cases hc : A.card = B.card ∧ 2 * A.card ≤ V l
      · rw [ite_eq_left hc, ite_eq_left hc, hheat l]
        have hcast : ((V l : ℝ) : ℂ) - 2 * (A.card : ℂ) + 1 =
            (((V l : ℝ) - 2 * (A.card : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]
    · rw [ite_eq_right hs, ite_eq_right hs, hheat l]
  refine ⟨fun sel => ?_, fun sel => ?_⟩
  · have h := FerroDQSTL.conjunct1_bo3 ht hb sel
    have hZ : Real.exp (∑' k : Fin 3 → ℤ,
        if sel = false ∨ k ≠ 0 then
          -Real.log (1 - Real.exp (-(t * 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 + (if sel = true then 0 else b))))
        else 0) = FerroDQSTL.Zcont sel t b := by
      dsimp only [FerroDQSTL.Zcont, FerroDQSTL.keepMode, FerroDQSTL.modeCost, FerroDQSTL.eps]
      refine congrArg Real.exp (tsum_congr fun k => ?_)
      by_cases hk : sel = false ∨ k ≠ 0
      · simp only [hk, ↓reduceIte]; ring_nf
      · simp only [hk, ↓reduceIte]
    refine ⟨fun l => by rw [hrho sel l]; exact h.1 l,
      by
        have hpart : (fun l => if sel = true then (Matrix.trace (heat l)).re / ((V l : ℝ) + 1)
            else ∑ A : Q l, Real.exp (-b * A.card) * (heat l A A).re) =
          (fun l => if sel = true then (Matrix.trace (FerroDQSTL.heat l t)).re / ((FerroDQSTL.V l : ℝ) + 1)
            else ∑ A : FerroDQSTL.Q l, Real.exp (-b * A.card) * (FerroDQSTL.heat l t A A).re) :=
          funext fun l => by simp only [hheat l]; rfl
        rw [hpart, hZ]; exact h.2.1,
      fun ε hε => ?_⟩
    obtain ⟨L, hL⟩ := h.2.2 ε hε
    refine ⟨L, fun l hl M' n f g hf hg => ?_⟩
    have heq := hL l hl M' n f g hf hg
    have hker : ∀ x y : Fin 3 → ℝ,
        (∑' k : Fin 3 → ℤ,
          if sel = false ∨ k ≠ 0 then
            (Real.exp (-(t * 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 + (if sel = true then 0 else b))) : ℂ) *
              Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * (x i - y i) : ℝ) : ℂ))
          else 0) = FerroDQSTL.freeKernel sel t b x y := fun x y => by
      dsimp only [FerroDQSTL.freeKernel, FerroDQSTL.keepMode, FerroDQSTL.modeCost, FerroDQSTL.eps]
      refine tsum_congr fun k => ?_
      by_cases hk : sel = false ∨ k ≠ 0
      · simp only [hk, ↓reduceIte]; ring_nf
      · simp only [hk, ↓reduceIte]
    have hfree_eq : ∀ p x y,
        (((1 / Real.exp (∑' k : Fin 3 → ℤ,
          if sel = false ∨ k ≠ 0 then
            -Real.log (1 - Real.exp (-(t * 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 + (if sel = true then 0 else b))))
          else 0) : ℝ) : ℂ) *
          (∑ σ : Equiv.Perm (Fin p), ∏ i : Fin p,
            ∑' k : Fin 3 → ℤ,
              if sel = false ∨ k ≠ 0 then
                (Real.exp (-(t * 2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 + (if sel = true then 0 else b))) : ℂ) *
                  Complex.exp (Complex.I * ((2 * Real.pi * ∑ j : Fin 3, (k j : ℝ) * (x i j - y (σ i) j) : ℝ) : ℂ))
              else 0) / (p.factorial : ℂ)) =
        FerroDQSTL.freeDens sel t b p x y := fun p x y => by
      dsimp only [FerroDQSTL.freeDens]; rw [hZ]
      refine congrArg (· / (p.factorial : ℂ)) (congrArg (((1 / FerroDQSTL.Zcont sel t b : ℝ) : ℂ) * ·) ?_)
      exact Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => hker (x i) (y (σ i))
    have hlhs : ∀ p x y,
        (if (Finset.image (fun j i => ((⌊R l * x j i⌋ : ℤ) : ZMod (l + 3))) Finset.univ).card = p ∧
            (Finset.image (fun j i => ((⌊R l * y j i⌋ : ℤ) : ZMod (l + 3))) Finset.univ).card = p then
          (((V l : ℝ) ^ p / (p.factorial : ℝ) : ℝ) : ℂ) * rho sel l
            (Finset.image (fun j i => ((⌊R l * x j i⌋ : ℤ) : ZMod (l + 3))) Finset.univ)
            (Finset.image (fun j i => ((⌊R l * y j i⌋ : ℤ) : ZMod (l + 3))) Finset.univ) else 0) =
        FerroDQSTL.actualDens sel t b p l x y := fun p x y => by
      dsimp only [FerroDQSTL.actualDens]; rw [hrho sel l]; rfl
    refine (le_of_eq (congrArg norm ?_)).trans heq
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact congrArg (· * g p i y) (congrArg (star (f p i x) * ·)
      (congrArg₂ (· - ·) (hlhs p x y) (hfree_eq p x y)))
  · obtain ⟨h1, h2, h3⟩ := FerroDQSTL.conjunct2_bo5 ht hb sel
    refine ⟨h1, h2, fun q kind f hf time s htime => ?_⟩
    obtain ⟨h4, h5⟩ := h3 q kind f hf time s htime
    refine ⟨h4, h5.congr fun l => ?_⟩
    have hw : (List.ofFn fun j : Fin q =>
        ex ((Complex.I * ((time l j * R l ^ 2 : ℝ) : ℂ)) • H l) *
          (if kind j = 0 then Matrix.of (fun A B : Q l =>
              (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l,
                if x ∉ B ∧ A = insert x B then f j (fun i => ((x i).val : ℝ) / R l) else 0)
            else if kind j = 1 then (Matrix.of (fun A B : Q l =>
              (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l,
                if x ∉ B ∧ A = insert x B then f j (fun i => ((x i).val : ℝ) / R l) else 0)).conjTranspose
            else Matrix.of (fun A B : Q l =>
              if A = B then ∑ x ∈ A, f j (fun i => ((x i).val : ℝ) / R l) else 0)) *
          ex ((-Complex.I * ((time l j * R l ^ 2 : ℝ) : ℂ)) • H l)).prod =
        FerroDQSTL.wordMat l kind f (time l) := by
      dsimp only [FerroDQSTL.wordMat, FerroDQSTL.stepMat, FerroDQSTL.unitU, FerroDQSTL.op,
        FerroDQSTL.create, FerroDQSTL.dens, FerroDQSTL.sample, ex, FerroDQSTL.ex]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
      rw [hH l, show -Complex.I * ((time l j * R l ^ 2 : ℝ) : ℂ) = Complex.I * ((-time l j * R l ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
      rfl
    change Matrix.trace (FerroDQSTL.rho sel t b l * FerroDQSTL.wordMat l kind f (time l)) =
      Matrix.trace (rho sel l * _)
    rw [hrho sel l, hw]
