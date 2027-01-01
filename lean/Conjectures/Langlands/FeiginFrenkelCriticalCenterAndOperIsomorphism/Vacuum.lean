import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/- The critical vacuum, translation and singular trace generators. -/

/- The vacuum and quadratic lemmas are adapted from p21_r83, Critical.lean. -/
noncomputable section
namespace Critical83
open TrivSqZeroExt

/-- A first-order deformation of the generators which respects the relations
    yields a derivation of the quotient. -/
theorem descend {X : Type} (s : FreeAlgebra ℂ X → FreeAlgebra ℂ X → Prop)
    (d : X → RingQuot s)
    (D : FreeAlgebra ℂ X →ₐ[ℂ] TrivSqZeroExt (RingQuot s) (RingQuot s))
    (hD : ∀ x, D (FreeAlgebra.ι ℂ x) = (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x), d x))
    (h : ∀ ⦃x y⦄, s x y → D x = D y) :
    ∃ δ : Module.End ℂ (RingQuot s),
      δ 1 = 0 ∧ (∀ a b, δ (a*b) = δ a * b + a * δ b) ∧
      ∀ x, δ (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x)) = d x := by
  let F := RingQuot.liftAlgHom ℂ (s := s) ⟨D,h⟩
  have hm (x) : F (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x)) =
      (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x), d x) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ D h _).trans (hD x)
  have hf : (fstHom ℂ (RingQuot s) (RingQuot s)).comp F = AlgHom.id ℂ _ := by
    apply RingQuot.ringQuot_ext' ℂ
    apply FreeAlgebra.hom_ext
    funext x
    change (F (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x))).fst = _
    rw [hm]; rfl
  have he (a) : (F a).fst = a := DFunLike.congr_fun hf a
  let δ : Module.End ℂ (RingQuot s) :=
    { toFun := fun a => (F a).snd
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro c a; rw [map_smul]; rfl }
  refine ⟨δ, ?_, ?_, ?_⟩
  · change (F 1).snd = _
    rw [map_one, snd_one]
  · intro a b
    change (F (a*b)).snd = (F a).snd * b + a * (F b).snd
    rw [map_mul, snd_mul, he, he, add_comm]
    rfl
  · intro x
    change (F (RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ x))).snd = _
    rw [hm]; rfl

/-- The annihilator construction on the cyclic vacuum module. -/
theorem cyclic {R X : Type} [Ring R] (a : X → R)
    (I : Submodule R R) (hI : I = Submodule.span R (Set.range a)) :
    let V := R ⧸ I
    let v := I.mkQ 1
    (∀ f : Module.End R V, ∀ x, a x • f v = 0) ∧
    ∀ w : V, (∀ x, a x • w = 0) → ∃! f : Module.End R V, f v = w := by
  intro V v
  have hv (x) : a x • v = 0 := by
    change a x • I.mkQ 1 = 0
    rw [← map_smul, smul_eq_mul, mul_one]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr
      (by rw [hI]; exact Submodule.subset_span ⟨x,rfl⟩)
  refine ⟨fun f x => by rw [← map_smul,hv,map_zero], ?_⟩
  intro w hw
  let F : R →ₗ[R] V :=
    { toFun := fun u => u • w
      map_add' := fun a b => add_smul a b w
      map_smul' := fun a b => mul_smul a b w }
  have hF : I ≤ LinearMap.ker F := by
    refine (le_of_eq hI).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hw x)
  have h1 : I.liftQ F hF v = w := one_smul R w
  refine ⟨I.liftQ F hF, h1, ?_⟩
  intro f hf
  apply LinearMap.ext
  intro z
  obtain ⟨b,rfl⟩ := I.mkQ_surjective z
  have hb : I.mkQ b = b • v := by rw [show v = I.mkQ 1 from rfl, ← map_smul, smul_eq_mul,mul_one]
  rw [hb,map_smul,map_smul,hf,h1]

/-- Descent through the left ideal of nonnegative modes. -/
theorem translate {R X : Type} [Ring R] [Algebra ℂ R] (a : ℤ → X → R)
    (I : Submodule R R) (hI : I = Submodule.span R (Set.range (fun p : ℕ × X => a p.1 p.2)))
    (δ : Module.End ℂ R) (h1 : δ 1 = 0) (hm : ∀ u v, δ (u*v) = δ u * v + u * δ v)
    (ha : ∀ r x, δ (a r x) = (-(r : ℂ)) • a (r-1) x) :
    ∃ T : Module.End ℂ (R ⧸ I), T (I.mkQ 1) = 0 ∧
      (∀ r x v, T (a r x • v) = (-(r : ℂ)) • (a (r-1) x • v) + a r x • T v) ∧
      ∀ v : R ⧸ I, (∀ r : ℕ, ∀ x, a r x • v = 0) → ∀ r : ℕ, ∀ x, a r x • T v = 0 := by
  have mem (n : ℕ) (x : X) : a n x ∈ I := by
    rw [hI]; exact Submodule.subset_span ⟨(n,x),rfl⟩
  have stable : ∀ u ∈ I, δ u ∈ I := by
    intro u hu
    have h := (le_of_eq hI) hu
    clear hu
    induction h using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨r,x⟩,rfl⟩ := hu
      rw [ha]
      cases r with
      | zero => simp
      | succ n =>
        rw [Int.natCast_succ,add_sub_cancel_right]
        exact I.smul_of_tower_mem _ (mem n x)
    | zero => rw [map_zero]; exact I.zero_mem
    | add x y _ _ hi hj => rw [map_add];exact I.add_mem hi hj
    | smul c x hx ih =>
      rw [smul_eq_mul,hm]
      exact I.add_mem (I.smul_mem (δ c) (le_of_eq hI.symm hx)) (I.smul_mem c ih)
  let F := (I.mkQ.restrictScalars ℂ).comp δ
  have hF : I.restrictScalars ℂ ≤ LinearMap.ker F := by
    intro u hu
    exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (stable u hu))
  let T : Module.End ℂ (R ⧸ I) := (I.restrictScalars ℂ).liftQ F hF
  have hT (u) : T (I.mkQ u) = I.mkQ (δ u) := rfl
  have ht (r : ℤ) (x : X) (v : R ⧸ I) :
      T (a r x • v) = (-(r : ℂ)) • (a (r-1) x • v) + a r x • T v := by
    obtain ⟨u,rfl⟩ := I.mkQ_surjective v
    rw [← map_smul, hT, hT, smul_eq_mul, hm, ha, smul_mul_assoc, map_add,
       LinearMap.map_smul_of_tower]
    rfl
  refine ⟨T, by rw [hT,h1,map_zero], ht, ?_⟩
  intro v hv r x
  have hh := ht (r : ℤ) x v
  rw [hv,map_zero] at hh
  cases r with
  | zero => simpa using hh.symm
  | succ n =>
    rw [Int.natCast_succ,add_sub_cancel_right,hv,smul_zero,zero_add] at hh
    exact hh.symm
end Critical83
end
namespace Critical83
open TrivSqZeroExt

theorem compatibility {R : Type} [Ring R] [Algebra ℂ R] (A B C : ℤ → R) (k : ℂ)
    (comm : ∀ i j, A i * B j - B j * A i =
      C (i+j) + (if i+j = 0 then k * (i:ℂ) else 0) • (1:R)) (r s : ℤ) :
    (A r * ((-(s:ℂ)) • B (s-1)) + ((-(r:ℂ)) • A (r-1)) * B s) -
    (B s * ((-(r:ℂ)) • A (r-1)) + ((-(s:ℂ)) • B (s-1)) * A r) =
      (-((r+s:ℤ):ℂ)) • C (r+s-1) := by
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  have hi : r-1+s = r+s-1 := by omega
  have hj : r+(s-1) = r+s-1 := by omega
  have he : (-(s:ℂ)) * (if r+s-1 = 0 then k * (r:ℂ) else 0) +
      (-(r:ℂ)) * (if r+s-1 = 0 then k * ((r-1:ℤ):ℂ) else 0) = 0 := by
    split
    · rename_i he
      have hs : s = 1-r := by omega
      rw [hs]
      push_cast
      ring
    · ring
  calc
    _ = (-(s:ℂ)) • (A r * B (s-1) - B (s-1) * A r) +
        (-(r:ℂ)) • (A (r-1) * B s - B s * A (r-1)) := by rw [smul_sub,smul_sub]; abel
    _ = _ := by
      rw [comm,comm,hi,hj,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
          ← add_smul,← add_smul,he,zero_smul,add_zero,Int.cast_add]
      congr 1
      ring

set_option maxHeartbeats 1600000 in
theorem vacuum_translation : 
∀ (n : ℕ) (_hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ v ∈ Zset, ∃! f : Module.End U V, f vac = v) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) =
    (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) := by
  classical
  intro n hn2 g FA ιF rel U πU mode Iplus V vac Zset
  have comm (r s : ℤ) (x y : g) : mode r x * mode s y - mode s y * mode r x =
      mode (r + s) ⁅x,y⁆ +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1 * y.1) * (r:ℂ) else 0) • (1:U) := by
    have h : rel (ιF (r,x)*ιF (s,y)-ιF (s,y)*ιF (r,x))
        (ιF (r+s,⁅x,y⁆) +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1*y.1) * (r:ℂ) else 0) • (1:FA)) :=
      Or.inl ⟨r,s,x,y,rfl,rfl⟩
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_sub,map_mul,map_mul,map_add,map_smul,map_one] at e
    exact e
  have add (r : ℤ) (x y : g) : mode r (x+y) = mode r x + mode r y := by
    have h : rel (ιF (r,x+y)) (ιF (r,x)+ιF (r,y)) := Or.inr (Or.inl ⟨r,x,y,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_add] at e
    exact e
  have smul (r : ℤ) (c : ℂ) (x : g) : mode r (c • x) = c • mode r x := by
    have h : rel (ιF (r,c • x)) (c • ιF (r,x)) := Or.inr (Or.inr ⟨r,c,x,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_smul] at e
    exact e
  let d : ℤ × g → U := fun p => (-(p.1:ℂ)) • mode (p.1-1) p.2
  let D : FA →ₐ[ℂ] TrivSqZeroExt U U :=
    FreeAlgebra.lift ℂ (fun p : ℤ × g => ((mode p.1 p.2,d p) : TrivSqZeroExt U U))
  have hD (p : ℤ × g) : D (ιF p) = (mode p.1 p.2,d p) := by
    exact FreeAlgebra.lift_ι_apply (R := ℂ) (A := TrivSqZeroExt U U)
      (fun q : ℤ × g => (mode q.1 q.2,d q)) p
  have h : ∀ ⦃a b⦄, rel a b → D a = D b := by
    rintro _ _ (⟨r,s,x,y,rfl,rfl⟩ | ⟨r,x,y,rfl,rfl⟩ | ⟨r,c,x,rfl,rfl⟩)
    · rw [map_sub,map_mul,map_mul,map_add,map_smul,map_one,hD,hD,hD]
      apply TrivSqZeroExt.ext
      · exact comm r s x y
      · erw [snd_add,snd_smul,snd_one,smul_zero,add_zero]
        exact compatibility (fun i => mode i x) (fun i => mode i y) (fun i => mode i ⁅x,y⁆)
          (-(n:ℂ) * Matrix.trace (x.1 * y.1)) (fun i j => comm i j x y) r s
    · rw [map_add,hD,hD,hD]
      apply TrivSqZeroExt.ext
      · exact add r x y
      · change (-(r:ℂ)) • mode (r-1) (x+y) = (-(r:ℂ)) • mode (r-1) x + (-(r:ℂ)) • mode (r-1) y
        rw [add,smul_add]
    · rw [map_smul,hD,hD]
      apply TrivSqZeroExt.ext
      · exact smul r c x
      · change (-(r:ℂ)) • mode (r-1) (c • x) = c • (-(r:ℂ)) • mode (r-1) x
        rw [smul,smul_comm]
  obtain ⟨δ,h1,hm,hδ⟩ := descend rel d D hD h
  let a : ℕ × g → U := fun p => mode p.1 p.2
  have hI : Iplus = Submodule.span U (Set.range a) := by
    unfold Iplus
    congr 1
    ext u
    exact ⟨fun ⟨r,x,hx⟩ => ⟨(r,x),hx.symm⟩,fun ⟨⟨r,x⟩,hx⟩ => ⟨r,x,hx.symm⟩⟩
  obtain ⟨T,ht,htr,hst⟩ := translate mode Iplus hI δ h1 hm (fun r x => hδ (r,x))
  obtain ⟨hc,hs⟩ := cyclic a Iplus hI
  let Z : Subalgebra ℂ (Module.End U V) := ⊤
  refine ⟨Z,T,fun f => ⟨fun _ r x => hc f (r,x), fun _ => Set.mem_univ _⟩,
      fun v hv => hs v (fun p => hv p.1 p.2), ⟨ht,htr⟩, ?_⟩
  intro f
  obtain ⟨g,hg,-⟩ := hs (T (f.val vac)) (fun p =>
    hst _ (fun r x => hc f.val (r,x)) p.1 p.2)
  exact ⟨⟨g, Set.mem_univ _⟩,hg⟩

end Critical83


noncomputable section
namespace Critical83

open Matrix LieAlgebra.SpecialLinear
variable {n : ℕ}
abbrev mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev lieN (n : ℕ) := sl (Fin n) ℂ
abbrev e (a b : Fin n) : mat n := single a b 1

def proj (hn : 2 ≤ n) : mat n →ₗ[ℂ] lieN n where
  toFun x := ⟨x - (trace x * (n:ℂ)⁻¹) • (1 : mat n), by
    change trace (x - (trace x * (n:ℂ)⁻¹) • (1 : mat n)) = 0
    have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,mul_assoc,
      inv_mul_cancel₀ hn0,mul_one,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change x + y - (trace (x+y) * (n:ℂ)⁻¹) • (1:mat n) = _ - _ + (_ - _)
    rw [trace_add,add_mul,add_smul]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change c • x - (trace (c • x) * (n:ℂ)⁻¹) • (1:mat n) =
      c • (x - (trace x * (n:ℂ)⁻¹) • (1:mat n))
    rw [trace_smul,smul_eq_mul,mul_assoc,smul_sub,smul_smul]

abbrev E (hn : 2 ≤ n) (a b : Fin n) := proj hn (e a b)
variable (hn : 2 ≤ n)

theorem tr0 (x : lieN n) : trace x.val = 0 := x.property

theorem evalE (a b : Fin n) :
    (E hn a b).val = e a b - (if a = b then (n:ℂ)⁻¹ else 0) • (1:mat n) := by
  change e a b - (trace (e a b) * (n:ℂ)⁻¹) • (1:mat n) = _
  by_cases h : a = b
  · subst b; simp [e]
  · simp [e,h]

theorem proj_sl (x : lieN n) : proj hn x.val = x := by
  apply Subtype.ext
  change x.val - (trace x.val * (n:ℂ)⁻¹) • (1:mat n) = x.val
  rw [tr0,zero_mul,zero_smul,sub_zero]

theorem bracketE (x : lieN n) (a b : Fin n) :
    (⁅x,E hn a b⁆ : lieN n).val = x.val * e a b - e a b * x.val := by
  rw [sl_bracket,evalE,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  abel

theorem dualE (x : lieN n) (a b : Fin n) :
    trace (x.val * (E hn a b).val) = x.val b a := by
  rw [evalE,mul_sub,mul_smul_comm,mul_one,trace_sub,trace_smul,tr0,smul_zero,sub_zero,
      trace_mul_single]
  change x.val b a * 1 = _
  rw [mul_one]

theorem expandE (x : lieN n) : (∑ a, ∑ b, x.val a b • E hn a b) = x := by
  unfold E
  simp_rw [← map_smul, ← map_sum]
  have he : (∑ a, ∑ b, x.val a b • e a b) = x.val := by
    simp only [e, Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single x.val).symm
  rw [he,proj_sl]

theorem actE (x : lieN n) (a b : Fin n) :
    ⁅x,E hn a b⁆ = (∑ j, x.val j a • E hn j b) - ∑ j, x.val b j • E hn a j := by
  have hy : (∑ j, x.val j a • e j b) = x.val * e a b := by
    ext i k
    by_cases hk : k = b
    · subst k
      simp [e,Matrix.sum_apply,Matrix.single_apply]
    · simp [e,Matrix.sum_apply,Ne.symm hk,hk]
  have hz : (∑ j, x.val b j • e a j) = e a b * x.val := by
    ext i k
    by_cases hi : i = a
    · subst i
      simp [e,Matrix.sum_apply,Matrix.single_apply]
    · simp [e,Matrix.sum_apply,Ne.symm hi,hi]
  unfold E
  simp_rw [← map_smul,← map_sum]
  rw [hy,hz,← map_sub,← bracketE,proj_sl]

theorem adjoint_norm (x : lieN n) :
    (∑ a, ∑ b, ⁅⁅x,E hn a b⁆,E hn b a⁆) = ((n:ℂ)+(n:ℂ)) • x := by
  have h₁ : (∑ a : Fin n, e a a) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [e, Matrix.sum_apply,Matrix.single_apply]
    · simp [e, Matrix.sum_apply,Matrix.single_apply,h]
  have h₂ (a b : Fin n) :
      (⁅⁅x,E hn a b⁆,E hn b a⁆ : lieN n).val =
        (x.val * e a a - x.val b b • e a a) + (e b b * x.val - x.val a a • e b b) := by
    rw [bracketE,bracketE,sub_mul,mul_sub,Matrix.mul_assoc x.val,← Matrix.mul_assoc _ _ x.val,
        ← Matrix.mul_assoc (e b a) x.val,sub_sub_eq_add_sub]
    simp only [e, Matrix.single_mul_single_same,Matrix.single_mul_mul_single,one_mul,mul_one,
      Matrix.smul_single,smul_eq_mul]
    abel
  apply Subtype.ext
  let L : lieN n →ₗ[ℂ] mat n := { toFun := fun u => u.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change L (∑ a, ∑ b, ⁅⁅x,E hn a b⁆,E hn b a⁆) = ((n:ℂ)+(n:ℂ)) • x.val
  have hL (u : lieN n) : L u = u.val := rfl
  simp only [map_sum]
  simp only [hL,h₂,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => e b b * x.val - x.val a a • e b b)]
  have hx : ∑ i, x.val i i = 0 := tr0 x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, hx, zero_smul, sub_zero,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,← Finset.smul_sum,
    ← Matrix.mul_sum, ← Matrix.sum_mul,h₁,mul_one,one_mul,add_smul,Nat.cast_smul_eq_nsmul]

theorem invariant {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : lieN n →ₗ[ℂ] lieN n →ₗ[ℂ] V) (x : lieN n) :
    ∑ a, ∑ b, (F ⁅x,E hn a b⁆ (E hn b a) + F (E hn a b) ⁅x,E hn b a⁆) = 0 := by
  have hA (f : Fin n → Fin n → Fin n → V) :
      ∑ a, ∑ b, ∑ i, f a b i = ∑ a, ∑ b, ∑ i, f i b a := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (f := fun a i => f a _ i)]
    rw [Finset.sum_comm]
  have hB (f : Fin n → Fin n → Fin n → V) :
      ∑ a, ∑ b, ∑ i, f a b i = ∑ a, ∑ b, ∑ i, f a i b := by
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp only [actE hn,map_sub,map_sum,map_smul,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hA (fun a b i => x.val i a • F (E hn i b) (E hn b a)),
      hB (fun a b i => x.val b i • F (E hn a i) (E hn b a))]
  abel

theorem pairTrace (x : lieN n) (a b : Fin n) :
    trace ((⁅x,E hn a b⁆ : lieN n).val * (E hn b a).val) = x.val a a - x.val b b := by
  rw [dualE,bracketE]
  simp [e]
end Critical83
end
namespace Critical83
open Matrix

set_option maxHeartbeats 1600000 in
theorem quadratic_singular {n : ℕ} (hn : 2 ≤ n) {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : ℤ → lieN n →ₗ[ℂ] Module.End ℂ V) (v : V)
    (vac : ∀ (r : ℕ) x, A r x v = 0)
    (act : ∀ (r : ℤ) (x y : lieN n) w, A r x (A (-1) y w) =
      A (-1) y (A r x w) + A (r-1) ⁅x,y⁆ w +
      (if r = 1 then - (n:ℂ) * trace (x.val * y.val) else 0) • w) :
    ∀ (r : ℕ) (x : lieN n), A r x (∑ a, ∑ b, A (-1) (E hn a b) (A (-1) (E hn b a) v)) = 0 := by
  let B := A (-1)
  let F : lieN n →ₗ[ℂ] lieN n →ₗ[ℂ] V :=
    { toFun := fun y =>
        { toFun := fun z => B y (B z v)
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let L : lieN n →ₗ[ℂ] V :=
    { toFun := fun y => B y v
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have h0 (x y : lieN n) (w : V) : A 0 x (B y w) = B y (A 0 x w) + B ⁅x,y⁆ w := by
    simpa [B] using act 0 x y w
  have v0 (x : lieN n) : A 0 x v = 0 := vac 0 x
  have single0 (x y : lieN n) : A 0 x (B y v) = L ⁅x,y⁆ := by
    rw [h0,v0,map_zero,zero_add];rfl
  have h1 (x y : lieN n) (w : V) : A 1 x (B y w) = B y (A 1 x w) + A 0 ⁅x,y⁆ w +
      (-(n:ℂ) * trace (x.val*y.val)) • w := by
    simpa [B] using act 1 x y w
  have single1 (x y : lieN n) : A 1 x (B y v) = (-(n:ℂ) * trace (x.val*y.val)) • v := by
    rw [h1,v0,show A 1 x v = 0 from vac 1 x,map_zero,zero_add,zero_add]
  have hs (r : ℕ) (x y : lieN n) (w : V) :
      A ((r+2 : ℕ) : ℤ) x (B y w) =
      B y (A ((r+2 : ℕ) : ℤ) x w) + A ((r+1 : ℕ) : ℤ) ⁅x,y⁆ w := by
    have hne : ((r+2 : ℕ) : ℤ) ≠ 1 := by omega
    have he : ((r+2 : ℕ) : ℤ) - 1 = ((r+1 : ℕ) : ℤ) := by omega
    rw [show B = A (-1) from rfl,act,he,ite_eq_right hne,zero_smul,add_zero]
  have singles (r : ℕ) (x y : lieN n) : A ((r+2 : ℕ) : ℤ) x (B y v) = 0 := by
    rw [hs,vac,vac,map_zero,add_zero]
  intro r x
  rw [map_sum]
  simp only [map_sum]
  change (∑ a, ∑ b, A (r : ℤ) x (B (E hn a b) (B (E hn b a) v))) = 0
  match r with
  | 0 =>
    have hh (y z : lieN n) : A (↑(0:ℕ)) x (B y (B z v)) =
        F ⁅x,y⁆ z + F y ⁅x,z⁆ := by
      rw [Nat.cast_zero,h0,single0,add_comm];rfl
    simp only [hh]
    exact invariant hn F x
  | 1 =>
    have hh (y z : lieN n) : A (↑(1:ℕ)) x (B y (B z v)) =
        (-(n:ℂ)) • L (trace (x.val*z.val) • y) + L ⁅⁅x,y⁆,z⁆ +
          (-(n:ℂ)) • L (trace (x.val*y.val) • z) := by
      rw [Nat.cast_one,h1,single1,map_smul,single0,map_smul,map_smul,smul_smul,smul_smul]
      rfl
    simp only [hh, dualE, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum]
    rw [Finset.sum_comm (f := fun a b => x.val b a • E hn b a),
        expandE,adjoint_norm, map_smul, add_smul,neg_smul]
    abel
  | 2 =>
    have hh (a b : Fin n) : A (↑(2:ℕ)) x (B (E hn a b) (B (E hn b a) v)) =
        (-(n:ℂ)*(x.val a a - x.val b b)) • v := by
      rw [hs 0, singles, map_zero,zero_add]
      change A 1 _ _ = _
      rw [single1,pairTrace]
    simp only [hh,← Finset.sum_smul,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,← Finset.smul_sum, sub_self,mul_zero,zero_smul]
  | r+3 =>
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [hs (r+1),singles,map_zero,zero_add]
    exact singles r _ _
end Critical83
namespace Critical83
open Matrix

theorem difference {W : Type} [AddCommGroup W] [Module ℂ W] (v : W) (P : Submodule ℂ W) :
    ∃ c : ℂ, c ≠ 0 ∧ v - c • v ∈ P := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul,sub_self]
  exact P.zero_mem

/- The degree-two critical vector and its full translation sequence, together
    with the degree and filtration bounds for every cyclic trace expression. -/
set_option maxHeartbeats 2400000 in
theorem critical_quadratic :
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
let weightSub : ℕ → Submodule ℂ V := fun d =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let pbwFil : ℕ → Submodule ℂ V := fun m =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let E0 : Fin n → Fin n → g := fun a b =>
  ⟨Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)),
   by
     change Matrix.trace (Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
     simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
     by_cases h : a = b
     · subst h
       have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
       simp [Matrix.trace_single_eq_same, inv_mul_cancel₀ hn]
     · simp [h]⟩
let chevalley : ℕ → V := fun d =>
  Finset.sum Finset.univ (fun α : Fin d → Fin n =>
    (List.ofFn (fun j : Fin d => E0 (α j) (α ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (le_refl _))⟩))).foldr
      (fun x acc => mode (-1) x • acc) vac)
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ v ∈ Zset, ∃! f : Module.End U V, f vac = v) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) =
    (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) ∧
  (∀ d, chevalley d ∈ weightSub d ∧ chevalley d ∈ pbwFil d) ∧
  (∀ k : ℕ, ∃! f : Z, f.val vac = (T ^ k) (chevalley 2)) ∧
  ∃ S₂ : Z, S₂.val vac = chevalley 2 ∧ S₂.val vac ∈ weightSub 2 ∧
    S₂.val vac ∈ pbwFil 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ S₂.val vac - c • chevalley 2 ∈ pbwFil 1 := by
  classical
  intro n hn2 g FA ιF rel U πU mode Iplus V vac Zset weightSub pbwFil E0 chevalley
  obtain ⟨Z,T,hZ,hcy,hT,hder⟩ := vacuum_translation n hn2
  have hv (r : ℕ) (x : g) : mode (r:ℤ) x • vac = 0 := by
    have h := (hZ (1 : Module.End U V)).mp Z.one_mem
    exact h r x
  have comm (r s : ℤ) (x y : g) : mode r x * mode s y - mode s y * mode r x =
      mode (r + s) ⁅x,y⁆ +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1 * y.1) * (r:ℂ) else 0) • (1:U) := by
    have h : rel (ιF (r,x)*ιF (s,y)-ιF (s,y)*ιF (r,x))
        (ιF (r+s,⁅x,y⁆) +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1*y.1) * (r:ℂ) else 0) • (1:FA)) :=
      Or.inl ⟨r,s,x,y,rfl,rfl⟩
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_sub,map_mul,map_mul,map_add,map_smul,map_one] at e
    exact e
  have add (r : ℤ) (x y : g) : mode r (x+y) = mode r x + mode r y := by
    have h : rel (ιF (r,x+y)) (ιF (r,x)+ιF (r,y)) := Or.inr (Or.inl ⟨r,x,y,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_add] at e
    exact e
  have smul (r : ℤ) (c : ℂ) (x : g) : mode r (c • x) = c • mode r x := by
    have h : rel (ιF (r,c • x)) (c • ιF (r,x)) := Or.inr (Or.inr ⟨r,c,x,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_smul] at e
    exact e
  let A (r : ℤ) : g →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun x =>
        { toFun := fun v => mode r x • v
          map_add' := fun v w => smul_add _ _ _
          map_smul' := by intro c v; rw [RingHom.id_apply,smul_comm] }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        change mode r (x+y) • v = mode r x • v + mode r y • v
        rw [add,add_smul]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        change mode r (c • x) • v = c • mode r x • v
        rw [smul,smul_assoc] }
  have ha (r : ℤ) (x y : g) (w : V) :
      A r x (A (-1) y w) = A (-1) y (A r x w) + A (r-1) ⁅x,y⁆ w +
      (if r = 1 then - (n:ℂ) * trace (x.val * y.val) else 0) • w := by
    have ht : mode r x * mode (-1) y - mode (-1) y * mode r x =
        mode (r-1) ⁅x,y⁆ + (if r = 1 then -(n:ℂ) * trace (x.val*y.val) else 0) • (1:U) := by
      rw [comm,← sub_eq_add_neg]
      by_cases hr : r = 1
      · subst r; simp
      · simp only [sub_eq_zero,hr,↓reduceIte]
    change mode r x • mode (-1) y • w = mode (-1) y • mode r x • w + mode (r-1) ⁅x,y⁆ • w + _
    rw [← mul_smul,← mul_smul,sub_eq_iff_eq_add.mp ht, add_smul,add_smul,smul_assoc,one_smul]
    abel
  have he (a b : Fin n) : E0 a b = E hn2 a b := Subtype.ext (evalE hn2 a b).symm
  have hq : chevalley 2 = ∑ a, ∑ b, A (-1) (E hn2 a b) (A (-1) (E hn2 b a) vac) := by
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
    intro α
    change mode (-1) (E0 (α 0) (α 1)) • (mode (-1) (E0 (α 1) (α 0)) • vac) = _
    rw [he,he]
    rfl
  have hz : chevalley 2 ∈ Zset := by
    rw [hq]
    exact quadratic_singular hn2 A vac hv ha
  have heval (v : V) (h : v ∈ Zset) : ∃! f : Z, f.val vac = v := by
    obtain ⟨f,hf,hu⟩ := hcy v h
    exact ⟨⟨f,(hZ f).mpr (hf.symm ▸ h)⟩,hf,fun y hy => Subtype.ext (hu _ hy)⟩
  have hk (k : ℕ) : (T ^ k) (chevalley 2) ∈ Zset := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      obtain ⟨f,hf,_⟩ := heval _ ih
      obtain ⟨f',hf'⟩ := hder f
      rw [pow_succ',mul_apply_eq_comp,← hf,← hf']
      exact (hZ f'.val).mp f'.property
  have hwords (l : List g) :
      let y := l.foldr (fun u acc => mode (-1) u • acc) vac
      y ∈ weightSub l.length ∧ y ∈ pbwFil l.length := by
    let t := l.map (fun u => ((1:ℕ),u))
    have hp : ∀ p ∈ t, 1 ≤ p.1 := by
      intro p h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    have hd : (t.map Prod.fst).sum = l.length := by
      unfold t
      clear hp t
      induction l with
      | nil => rfl
      | cons b l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
    have hf : l.foldr (fun u acc => mode (-1) u • acc) vac =
        t.foldr (fun p acc => mode (-(p.1:ℤ)) p.2 • acc) vac := by
      simp [t,List.foldr_map]
    exact ⟨Submodule.subset_span ⟨t,hp,hd,hf⟩,
      Submodule.subset_span ⟨t,hp,by simp [t],hf⟩⟩
  have hdeg (d : ℕ) : chevalley d ∈ weightSub d ∧ chevalley d ∈ pbwFil d := by
    let w := fun (α : Fin d → Fin n) => List.ofFn (fun j : Fin d =>
      E0 (α j) (α ⟨(j.1+1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩))
    have hw (α) := hwords (w α)
    simp only [show ∀ α, (w α).length = d from fun _ => List.length_ofFn] at hw
    exact ⟨Submodule.sum_mem _ (fun α _ => (hw α).1),Submodule.sum_mem _ (fun α _ => (hw α).2)⟩
  refine ⟨Z,T,hZ,hcy,hT,hder,hdeg,fun k => heval _ (hk k),?_⟩
  obtain ⟨S,hS,_⟩ := heval _ hz
  refine ⟨S,hS,by rw [hS];exact (hdeg _).1,by rw [hS];exact (hdeg _).2,?_⟩
  rw [hS]
  exact difference (chevalley 2) (pbwFil 1)

end Critical83

/- Locality by finite differences on the diagonals of the current commutator. -/
noncomputable section
namespace CriticalFields
open Function

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def step (f : ℤ → V) := fun i => f (i+1) - f i
def short : ℕ → (ℤ → V) → Prop
  | 0, f => ∀ i, f i = 0
  | n+1, f => short n (step f)
variable {n m : ℕ} {f g : ℤ → V}

omit [Module ℂ V] in
theorem zero_short (n : ℕ) : short n (fun _ => (0:V)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => rw [short,show step (fun _ => (0:V)) = fun _ => 0 from funext fun _ => sub_self _]; exact ih

omit [Module ℂ V] in
theorem short.up (h : short n f) : short (n+1) f := by
  induction n generalizing f with
  | zero =>
    have e : f = fun _ => (0:V) := funext h
    rw [e]
    exact zero_short _
  | succ n ih => exact ih (f := step f) h

omit [Module ℂ V] in
theorem short.mono (h : short n f) (le : n ≤ m) : short m f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.up

omit [Module ℂ V] in
theorem short.add (h : short n f) (t : short n g) :
    short n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => intro i; dsimp only; rw [h i,t i,add_zero]
  | succ n ih =>
    have e : step (fun i => f i + g i) = fun i => step f i + step g i := by
      funext i
      simp only [step]
      abel
    rw [short,e]
    exact ih h t

theorem short.map (h : short n f) (L : Module.End ℂ V) :
    short n (fun i => L (f i)) := by
  induction n generalizing f with
  | zero => intro i; dsimp only; rw [h i,map_zero]
  | succ n ih =>
    rw [short]
    unfold step
    simpa only [step,map_sub] using ih (f := step f) h

theorem short.smul (h : short n f) (c : ℂ) : short n (fun i => c • f i) :=
  h.map (c • LinearMap.id)

omit [Module ℂ V] in
theorem short.finite_sum {F : ℤ → ℤ → V}
    (h : ∀ s, short n (fun i => F i s)) (fin : ∀ i, HasFiniteSupport (F i)) :
    short n (fun i => ∑ᶠ s, F i s) := by
  induction n generalizing F with
  | zero =>
    intro i
    exact finsum_eq_zero_of_forall_eq_zero fun s => h s i
  | succ n ih =>
    let G := fun (i s : ℤ) => F (i+1) s - F i s
    have e : step (fun i => ∑ᶠ s, F i s) = fun i => ∑ᶠ s, G i s :=
      funext fun i => (finsum_sub_distrib (fin (i+1)) (fin i)).symm
    rw [short,e]
    exact ih (fun s => h s) (fun i => (fin (i+1)).sub (fin i))

omit [Module ℂ V] in
theorem short.vanish (h : short n f) (b : ℤ) (hz : ∀ i ≥ b, f i = 0) :
    ∀ i, f i = 0 := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    have e := ih (f := step f) h fun i hi => by
      unfold step
      rw [hz _ (by omega),hz _ hi,sub_zero]
    have same (i : ℤ) : f (i+1) = f i := sub_eq_zero.mp (e i)
    have prior (j : ℕ) : f (b - j) = 0 := by
      induction j with
      | zero => simpa using hz b le_rfl
      | succ j t =>
        rw [← same,show b - ((j+1:ℕ):ℤ) + 1 = b - j by omega]
        exact t
    intro i
    by_cases hi : b ≤ i
    · exact hz i hi
    simpa only [show b - ((b-i).toNat:ℤ) = i by omega] using prior (b-i).toNat

abbrev Ops (V : Type) [AddCommGroup V] [Module ℂ V] := ℤ → Module.End ℂ V
def trunc (P : Ops V) := ∀ v, ∃ b : ℤ, ∀ i ≥ b, P i v = 0
def diag (A P : Ops V) (k : ℤ) (v : V) (i : ℤ) :=
  A i (P (k-i) v) - P (k-i) (A i v)
def locality (A P : Ops V) (n : ℕ) := ∀ k v, short n (diag A P k v)
def pair (B P : Ops V) (c j s : ℤ) : Module.End ℂ V :=
  if s < c then B s * P (j-1-s) else P (j-1-s) * B s

variable {A B C P Q : Ops V}
theorem pair_left {c j s : ℤ} (h : s < c) (v : V) :
    pair B P c j s v = B s (P (j-1-s) v) := by
  rw [pair,ite_eq_left h,mul_apply_eq_comp]
theorem pair_right {c j s : ℤ} (h : c ≤ s) (v : V) :
    pair B P c j s v = P (j-1-s) (B s v) := by
  rw [pair,ite_eq_right (not_lt.mpr h),mul_apply_eq_comp]

theorem finite_pair (b : trunc B) (p : trunc P) (c j : ℤ) (v : V) :
    HasFiniteSupport (fun s => pair B P c j s v) := by
  obtain ⟨l,bl⟩ := b v
  obtain ⟨r,pr⟩ := p v
  apply (Set.finite_Icc (min c (j-1-r)) (max c l)).subset
  intro s hs
  change pair B P c j s v ≠ 0 at hs
  by_cases h : s < c
  · have u : j-1-s < r := by
      by_contra! ne
      exact hs (by rw [pair_left h,pr _ ne,map_zero])
    exact ⟨by omega,by omega⟩
  have u : s < l := by
    by_contra! ne
    exact hs (by rw [pair_right (le_of_not_gt h),bl _ ne,map_zero])
  exact ⟨by omega,by omega⟩

def normal (b : trunc B) (p : trunc P) (c j : ℤ) : Module.End ℂ V where
  toFun v := ∑ᶠ s, pair B P c j s v
  map_add' v w := by
    simp only [map_add]
    exact finsum_add_distrib (finite_pair b p c j v) (finite_pair b p c j w)
  map_smul' a v := by
    simp only [map_smul,RingHom.id_apply]
    exact (smul_finsum a (fun s => pair B P c j s v)).symm

theorem normal_apply (b : trunc B) (p : trunc P) (c j : ℤ) (v : V) :
    normal b p c j v = ∑ᶠ s, pair B P c j s v := rfl

theorem trunc.normal_zero (b : trunc B) (p : trunc P) : trunc (normal b p 0) := by
  intro v
  obtain ⟨l,bl⟩ := b v
  choose r pr using (show ∀ v, ∃ b : ℤ, ∀ i ≥ b, P i v = 0 from p)
  let I := Finset.Ico 0 l
  let M := I.sup (fun s => (r (B s v) + s + 1).toNat)
  refine ⟨max (r v) (M:ℤ),?_⟩
  intro j hj
  rw [normal_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro s
  by_cases h : s < 0
  · rw [pair_left h,pr _ _ (by omega),map_zero]
  rw [pair_right (le_of_not_gt h)]
  by_cases hs : s < l
  · have m : (r (B s v) + s + 1).toNat ≤ M :=
      Finset.le_sup (f := fun s => (r (B s v) + s + 1).toNat)
        (show s ∈ I from Finset.mem_Ico.mpr ⟨by omega,hs⟩)
    exact pr _ _ (by omega)
  rw [bl _ (by omega),map_zero]

theorem normal_diff (b : trunc B) (p : trunc P) (j : ℤ) (v : V) :
    step (fun i => normal b p i j v) = diag B P (j-1) v := by
  funext i
  simp only [step]
  rw [normal_apply,normal_apply,← finsum_sub_distrib (finite_pair b p _ _ _) (finite_pair b p _ _ _)]
  rw [finsum_eq_single _ i]
  · rw [pair_left (by omega : i < i+1),pair_right le_rfl]; rfl
  intro s ne
  by_cases lt : s < i
  · rw [pair_left (by omega : s < i+1),pair_left lt,sub_self]
  rw [pair_right (by omega : i+1 ≤ s),pair_right (by omega : i ≤ s),sub_self]

/-- The affine relation at a fixed pair of currents. -/
def law (A B C : Ops V) (a : ℂ) :=
  ∀ i s v, A i (B s v) = B s (A i v) + C (i+s) v +
    (if i+s = 0 then (i:ℂ)*a else 0) • v

def bracket (A P : Ops V) (i j : ℤ) : Module.End ℂ V :=
  A i * P (j-i) - P (j-i) * A i
theorem bracket_apply (i j : ℤ) (v : V) :
    bracket A P i j v = diag A P j v i := rfl

theorem bracket_trunc (p : trunc P) (A : Ops V) (i : ℤ) :
    trunc (bracket A P i) := by
  intro v
  obtain ⟨r,h⟩ := p v
  obtain ⟨s,g⟩ := p (A i v)
  refine ⟨max r s + i,fun j hj => ?_⟩
  rw [bracket_apply,diag,h _ (by omega),g _ (by omega),map_zero,sub_zero]

theorem bracket_normal_short (b : trunc B) (p : trunc P) (h : locality A P n)
    (k : ℤ) (v : V) :
    short n (fun i => normal b (bracket_trunc p A i) 0 k v) := by
  apply short.finite_sum (F := fun i s => pair B (bracket A P i) 0 k s v) _
    (fun i => finite_pair b (bracket_trunc p A i) 0 k v)
  intro s
  by_cases lt : s < 0
  · simp only [pair_left lt,bracket_apply]
    exact (h _ _).map _
  simp only [pair_right (le_of_not_gt lt),bracket_apply]
  exact h _ _

variable {a : ℂ}
theorem bracket_pair (h : law A B C a) (P : Ops V) (i k s : ℤ) (v : V) :
    A i (pair B P 0 (k-i) s v) - pair B P 0 (k-i) s (A i v) =
      pair B (bracket A P i) 0 k s v + pair C P i k (i+s) v +
        (if i+s = 0 then ((i:ℂ)*a) • P (k-1) v else 0) := by
  have ix : k-1-(i+s) = k-i-1-s := by omega
  have jx : k-1-s-i = k-i-1-s := by omega
  by_cases lt : s < 0
  · rw [pair_left lt,pair_left lt,pair_left lt,pair_left (by omega : i+s < i),
        bracket_apply,diag,h i s,ix,jx,map_sub]
    by_cases eq : i+s = 0
    · rw [ite_eq_left eq,ite_eq_left eq,show k-i-1-s = k-1 by omega]
      abel
    rw [ite_eq_right eq,ite_eq_right eq,zero_smul]
    abel
  have ge := le_of_not_gt lt
  rw [pair_right ge,pair_right ge,pair_right ge,pair_right (by omega : i ≤ i+s),
      bracket_apply,diag,h i s,ix,jx,map_add,map_add,map_smul]
  by_cases eq : i+s = 0
  · rw [ite_eq_left eq,ite_eq_left eq,show k-i-1-s = k-1 by omega]
    abel
  rw [ite_eq_right eq,ite_eq_right eq,zero_smul]
  abel

omit [Module ℂ V] in
theorem shift_finite {g : ℤ → V} (h : HasFiniteSupport g) (i : ℤ) :
    HasFiniteSupport (fun s => g (i+s)) :=
  h.preimage (add_right_injective i).injOn

theorem map_sum (L : Module.End ℂ V) {g : ℤ → V} (hg : HasFiniteSupport g) :
    L (∑ᶠ s, g s) = ∑ᶠ s, L (g s) :=
  L.toAddMonoidHom.map_finsum hg

theorem map_finite (L : Module.End ℂ V) {g : ℤ → V} (hg : HasFiniteSupport g) :
    HasFiniteSupport (fun i => L (g i)) := by
  exact (show (support g).Finite from hg).subset fun i hi h => hi (by
    change L (g i) = 0
    rw [h,map_zero])

theorem bracket_normal (b : trunc B) (p : trunc P) (c : trunc C) (h : law A B C a)
    (i k : ℤ) (v : V) :
    diag A (normal b p 0) k v i =
      normal b (bracket_trunc p A i) 0 k v + normal c p i k v +
        ((i:ℂ)*a) • P (k-1) v := by
  let z := fun s : ℤ => if i+s = 0 then ((i:ℂ)*a) • P (k-1) v else 0
  have out (s) (ne : s ≠ -i) : z s = 0 := ite_eq_right (by omega)
  have fin : HasFiniteSupport z := (Set.finite_singleton (-i)).subset fun s hs =>
    show s = -i from Classical.byContradiction fun t => hs (out s t)
  have sum : (∑ᶠ s, z s) = ((i:ℂ)*a) • P (k-1) v := by
    rw [finsum_eq_single z (-i) out]
    simp [z]
  have f := finite_pair b (bracket_trunc p A i) 0 k v
  have g := shift_finite (finite_pair c p i k v) i
  have eq : (∑ᶠ s, pair C P i k (i+s) v) = normal c p i k v :=
    finsum_comp_equiv (Equiv.addLeft i) (f := fun t => pair C P i k t v)
  rw [diag,normal_apply,normal_apply,map_sum (A i) (finite_pair b p _ _ _),
    ← finsum_sub_distrib (map_finite _ (finite_pair b p _ _ _)) (finite_pair b p _ _ _)]
  simp_rw [bracket_pair h]
  change (∑ᶠ s, (pair B (bracket A P i) 0 k s v + pair C P i k (i+s) v + z s)) = _
  have fg : HasFiniteSupport (fun s => pair B (bracket A P i) 0 k s v + pair C P i k (i+s) v) := f.add g
  rw [finsum_add_distrib fg fin,sum]
  change (∑ᶠ s, (pair B (bracket A P i) 0 k s v + pair C P i k (i+s) v)) + _ = _
  rw [finsum_add_distrib f g,eq,normal_apply b]

theorem normal_locality (b : trunc B) (p : trunc P) (c : trunc C) (h : law A B C a)
    (ha : locality A P n) (hc : locality C P n) : locality A (normal b p 0) (n+2) := by
  intro k v
  have e : diag A (normal b p 0) k v = fun i =>
      normal b (bracket_trunc p A i) 0 k v + normal c p i k v +
        ((i:ℂ)*a) • P (k-1) v := funext fun i => bracket_normal b p c h i k v
  have mid : short (n+1) (fun i => normal c p i k v) := by
    rw [short,normal_diff]
    exact hc _ _
  have last : short 2 (fun i : ℤ => ((i:ℂ)*a) • P (k-1) v) := by
    rw [short,short]
    intro i
    simp only [step,Int.cast_add,Int.cast_one]
    module
  rw [e]
  exact ((bracket_normal_short b p ha k v).up.up.add mid.up).add (last.mono (by omega))


end CriticalFields
end

noncomputable section
namespace CriticalFields
open Function
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {B P : Ops V} {T L : Module.End ℂ V} {w : V}

def creative (P : Ops V) (T : Module.End ℂ V) (w : V) :=
  (∀ i ≥ 0, P i w = 0) ∧ ∀ i, T (P i w) = (-(i:ℂ)) • P (i-1) w

def preserves (P : Ops V) (L : Module.End ℂ V) :=
  ∀ i v, L (P i v) = P i (L v)

theorem preserves.normal (b : trunc B) (p : trunc P)
    (hb : preserves B L) (hp : preserves P L) : preserves (normal b p 0) L := by
  intro j v
  rw [normal_apply,normal_apply,map_sum L (finite_pair b p _ _ _)]
  congr 1
  funext s
  by_cases h : s < 0
  · rw [pair_left h,pair_left h,hb,hp]
  rw [pair_right (le_of_not_gt h),pair_right (le_of_not_gt h),hp,hb]

theorem creative.state (b : trunc B) (p : trunc P)
    (hb : creative B T w) (hp : creative P T w) :
    normal b p 0 (-1) w = B (-1) (P (-1) w) := by
  rw [normal_apply,finsum_eq_single _ (-1)]
  · rw [pair_left (by decide : (-1:ℤ) < 0)]
    rfl
  intro s hs
  by_cases h : s < 0
  · rw [pair_left h,hp.1 _ (by omega),map_zero]
  rw [pair_right (le_of_not_gt h),hb.1 _ (by omega),map_zero]

theorem creative.normal (b : trunc B) (p : trunc P)
    (hb : creative B T w) (hp : creative P T w)
    (ht : ∀ i v, T (B i v) = (-(i:ℂ)) • B (i-1) v + B i (T v)) :
    creative (normal b p 0) T w := by
  constructor
  · intro j hj
    rw [normal_apply]
    apply finsum_eq_zero_of_forall_eq_zero
    intro s
    by_cases h : s < 0
    · rw [pair_left h,hp.1 _ (by omega),map_zero]
    rw [pair_right (le_of_not_gt h),hb.1 _ (by omega),map_zero]
  intro j
  let a := fun s : ℤ => (-((s:ℂ)+1)) • pair B P 0 (j-1) s w
  have ha : HasFiniteSupport a := by
    apply (show (support _).Finite from finite_pair b p 0 (j-1) w).subset
    intro s hs h
    change a s ≠ 0 at hs
    change pair B P 0 (j-1) s w = 0 at h
    exact hs (by simp [a,h])
  have fa : HasFiniteSupport (fun s => a (s-1)) :=
    (show (support a).Finite from ha).preimage (Equiv.subRight (1:ℤ)).injective.injOn
  have hb' : HasFiniteSupport (fun s => (-(j:ℂ)) • pair B P 0 (j-1) s w) :=
    map_finite ((-(j:ℂ)) • LinearMap.id) (finite_pair b p _ _ _)
  have aux (s : ℤ) : T (pair B P 0 j s w) =
      (-(j:ℂ)) • pair B P 0 (j-1) s w + (a (s-1) - a s) := by
    unfold a
    by_cases h : s < 0
    · rw [pair_left h,pair_left h,pair_left (by omega : s-1 < 0),ht,hp.2,map_smul,
        show j-1-1-(s-1) = j-1-s by omega,show j-1-s-1 = j-1-1-s by omega]
      push_cast
      module
    have ge := le_of_not_gt h
    rw [pair_right ge,pair_right ge,hb.1 _ ge,map_zero,map_zero,map_zero,smul_zero]
    by_cases hs : s = 0
    · subst s
      simp
    rw [pair_right (by omega : 0 ≤ s-1),hb.1 _ (by omega),map_zero,smul_zero,smul_zero,sub_zero,add_zero]
  have eq : (∑ᶠ s, a (s-1)) = ∑ᶠ s, a s :=
    finsum_comp_equiv (Equiv.subRight (1:ℤ)) (f := a)
  have fab : HasFiniteSupport (fun s => a (s-1) - a s) := fa.sub ha
  rw [normal_apply,normal_apply,map_sum _ (finite_pair b p _ _ _)]
  simp_rw [aux]
  rw [finsum_add_distrib hb' fab,finsum_sub_distrib fa ha,eq,sub_self,add_zero,smul_finsum]

omit [Module ℂ V] in
theorem short.shift {n : ℕ} {f : ℤ → V} (h : short n f) (a : ℤ) :
    short n (fun i => f (i+a)) := by
  induction n generalizing f with
  | zero => exact fun i => h (i+a)
  | succ n ih =>
    rw [short,show step (fun i => f (i+a)) = fun i => step f (i+a) by
        funext i
        unfold step
        simp only [show i+1+a = i+a+1 by omega]]
    exact ih h

variable {A C : Ops V} {a : ℂ} {n : ℕ}

theorem bracket_locality (law' : law B A C a) (hb : locality B P n)
    (hc : locality C P n) (i : ℤ) : locality B (bracket A P i) n := by
  intro k v
  have eq : diag B (bracket A P i) k v = fun s =>
      A i (diag B P (k-i) v s) + (-(1:ℂ)) • diag B P (k-i) (A i v) s +
      diag C P k v (s+i) := by
    funext s
    simp only [diag,bracket_apply,map_sub,law' s i,map_add,map_smul,neg_smul,one_smul,
        show k-i-s = k-s-i by omega,show k-(s+i) = k-s-i by omega]
    abel
  rw [eq]
  exact (((hb _ _).map _).add ((hb _ _).smul _)).add ((hc _ _).shift i)

end CriticalFields
end

noncomputable section
namespace CriticalFields
open Function

variable {V X : Type} [AddCommGroup V] [Module ℂ V]
variable {A : X → Ops V} {w : V} {T : Module.End ℂ V}

def generates (A : X → Ops V) (w : V) :=
  ∀ P : V → Prop, P w → P 0 → (∀ v u, P v → P u → P (v+u)) →
    (∀ (c : ℂ) v, P v → P (c • v)) → (∀ x v, P v → P (A x (-1) v)) → ∀ v, P v

structure SystemData (A : X → Ops V) (w : V) (T : Module.End ℂ V) : Prop where
  span : generates A w
  comm : ∀ x y, ∃ z c, law (A x) (A y) (A z) c
  vac : ∀ x i, 0 ≤ i → A x i w = 0
  dt : T w = 0
  trans : ∀ x i v, T (A x i v) = (-(i:ℂ)) • A x (i-1) v + A x i (T v)

variable (D : SystemData A w T)
include D

theorem truncation (x : X) : trunc (A x) := by
  have all : ∀ v, ∃ b : ℤ, ∀ i ≥ b, ∀ y, A y i v = 0 := by
    apply D.span
    · exact ⟨0,fun i hi y => D.vac y i hi⟩
    · exact ⟨0,fun _ _ _ => map_zero _⟩
    · rintro v u ⟨b,h⟩ ⟨c,g⟩
      refine ⟨max b c,fun i hi y => ?_⟩
      rw [map_add,h _ (by omega),g _ (by omega),add_zero]
    · rintro a v ⟨b,h⟩
      refine ⟨b,fun i hi y => ?_⟩
      rw [map_smul,h _ hi,smul_zero]
    · rintro y v ⟨b,h⟩
      refine ⟨max (b+1) 2,fun i hi z => ?_⟩
      obtain ⟨t,a,e⟩ := D.comm z y
      rw [e,h _ (by omega),h _ (by omega),map_zero,ite_eq_right (by omega : i + -1 ≠ 0),
          zero_smul,add_zero,add_zero]
  intro v
  obtain ⟨b,h⟩ := all v
  exact ⟨b,fun i hi => h i hi x⟩

def represents (A : X → Ops V) (w : V) (T : Module.End ℂ V) (v : V) :=
  ∃ (P : Ops V) (n : ℕ), trunc P ∧ creative P T w ∧ P (-1) w = v ∧
    (∀ x, locality (A x) P n) ∧
    ∀ L : Module.End ℂ V, (∀ x, preserves (A x) L) → preserves P L

theorem all_states (v : V) : represents A w T v := by
  revert v
  apply D.span
  · let I : Ops V := fun i => if i = -1 then 1 else 0
    have z (i : ℤ) (hi : 0 ≤ i) (v) : I i v = 0 := by
      simp [I,show i ≠ -1 by omega]
    refine ⟨I,0,fun u => ⟨0,fun i hi => z i hi u⟩,⟨fun i hi => z i hi w,?_⟩,
        by simp [I],?_,?_⟩
    · intro i
      by_cases hi : i = 0
      · subst i; simp [I]
      by_cases h : i = -1 <;> simp [I,h,show i-1 ≠ -1 by omega,D.dt]
    · intro x j u i
      unfold diag
      by_cases h : j-i = -1 <;> simp [I,h]
    · intro L _ i u
      by_cases h : i = -1 <;> simp [I,h]
  · refine ⟨0,0,fun v => ⟨0,fun i _ => rfl⟩,⟨fun _ _ => rfl,?_⟩,rfl,?_,?_⟩
    · intro i; simp
    · intro x j u i; simp [diag]
    · intro L _ i u; simp
  · rintro v u ⟨P,n,p,cp,rfl,hp,lp⟩ ⟨Q,m,q,cq,rfl,hq,lq⟩
    refine ⟨P+Q,max n m,?_,⟨?_,?_⟩,rfl,?_,?_⟩
    · intro u
      obtain ⟨b,h⟩ := p u
      obtain ⟨c,g⟩ := q u
      refine ⟨max b c,fun i hi => ?_⟩
      simp only [Pi.add_apply,LinearMap.add_apply,h i (by omega),g i (by omega),add_zero]
    · intro i hi
      simp only [Pi.add_apply,LinearMap.add_apply,cp.1 i hi,cq.1 i hi,add_zero]
    · intro i
      simp only [Pi.add_apply,LinearMap.add_apply,map_add,cp.2,cq.2,smul_add]
    · intro x j u
      have e : diag (A x) (P+Q) j u = fun i => diag (A x) P j u i + diag (A x) Q j u i := by
        funext i
        simp only [diag,Pi.add_apply,LinearMap.add_apply,map_add]
        abel
      rw [e]
      exact ((hp x j u).mono (le_max_left n m)).add ((hq x j u).mono (le_max_right n m))
    · intro L h i u
      simp only [Pi.add_apply,LinearMap.add_apply,map_add,lp L h i u,lq L h i u]
  · rintro a v ⟨P,n,p,cp,rfl,hp,lp⟩
    refine ⟨a • P,n,?_,⟨?_,?_⟩,rfl,?_,?_⟩
    · intro u
      obtain ⟨b,h⟩ := p u
      refine ⟨b,fun i hi => ?_⟩
      simp only [Pi.smul_apply,LinearMap.smul_apply,h i hi,smul_zero]
    · intro i hi
      simp only [Pi.smul_apply,LinearMap.smul_apply,cp.1 i hi,smul_zero]
    · intro i
      simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,cp.2]
      rw [smul_comm]
    · intro x j u
      have e : diag (A x) (a • P) j u = fun i => a • diag (A x) P j u i := by
        funext i
        simp only [diag,Pi.smul_apply,LinearMap.smul_apply,map_smul,smul_sub]
      rw [e]
      exact (hp x j u).smul _
    · intro L h i u
      simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,lp L h i u]
  · rintro x v ⟨P,n,p,cp,rfl,hp,lp⟩
    have b := truncation D x
    have cb : creative (A x) T w := ⟨D.vac x,fun i => by rw [D.trans,D.dt,map_zero,add_zero]⟩
    refine ⟨normal b p 0,n+2,b.normal_zero p,creative.normal b p cb cp (D.trans x),
      creative.state b p cb cp,?_,fun L h => preserves.normal b p (h x) (lp L h)⟩
    intro y
    obtain ⟨z,c,e⟩ := D.comm y x
    exact normal_locality b p (truncation D z) e (hp y) (hp z)


end CriticalFields
end

noncomputable section
namespace CriticalFields
variable {V X : Type} [AddCommGroup V] [Module ℂ V]
variable {A : X → Ops V} {w : V} {T : Module.End ℂ V}
variable (D : SystemData A w T)
include D

theorem uniqueness {Q : Ops V} {n : ℕ} (h : ∀ x, locality (A x) Q n)
    (z : ∀ i, Q i w = 0) (v : V) : ∀ i, Q i v = 0 := by
  revert v
  apply D.span (fun v => ∀ i, Q i v = 0) z (fun _ => map_zero _)
  · intro u v hu hv i
    rw [map_add,hu,hv,add_zero]
  · intro c v hv i
    rw [map_smul,hv,smul_zero]
  intro x u hu i
  obtain ⟨b,hb⟩ := truncation D x u
  have ht (s : ℤ) (hs : b ≤ s) : diag (A x) Q (i-1) u s = 0 := by
    rw [diag,hu,hb _ hs,map_zero,map_zero,sub_zero]
  have e := (h x (i-1) u).vanish b ht (-1)
  rw [diag,show i-1- -1 = i by omega,hu,map_zero,zero_sub,neg_eq_zero] at e
  exact e

def highest (A : X → Ops V) (v : V) := ∀ x i, 0 ≤ i → A x i v = 0

theorem highest_dt (u : V) (hu : highest A u) : highest A (T u) := by
  intro x i hi
  have e := D.trans x i u
  rw [hu _ _ hi,map_zero] at e
  by_cases h : i = 0
  · subst i; simpa using e.symm
  rw [hu _ _ (by omega),smul_zero,zero_add] at e
  exact e.symm

theorem highest_creative {P : Ops V} (c : creative P T w) (h : highest A (P (-1) w)) :
    ∀ i, highest A (P i w) := by
  have down (r : ℕ) : highest A (P (-1-r) w) := by
    induction r with
    | zero => simpa using h
    | succ r ih =>
      have e := highest_dt D _ ih
      rw [c.2,show (-1:ℤ)-r-1 = -1-((r+1:ℕ):ℤ) by omega] at e
      intro x i hi
      have f := e x i hi
      rw [map_smul,smul_eq_zero] at f
      exact f.resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega)))
  intro i
  by_cases hi : 0 ≤ i
  · intro x j _
    rw [c.1 _ hi,map_zero]
  simpa only [show (-1:ℤ)-((-1-i).toNat:ℤ) = i by omega] using down (-1-i).toNat

theorem central_field {P : Ops V} {n : ℕ} (c : creative P T w)
    (h : highest A (P (-1) w)) (hp : ∀ x, locality (A x) P n) :
    ∀ x, preserves (A x) (P (-1)) := by
  intro x i v
  have hq (y : X) : locality (A y) (bracket (A x) P i) n := by
    obtain ⟨z,a,e⟩ := D.comm y x
    exact bracket_locality e (hp y) (hp z) i
  have vac (j : ℤ) : bracket (A x) P i j w = 0 := by
    rw [bracket_apply]
    apply (hp x j w).vanish 0 _ i
    intro s hs
    rw [diag,highest_creative D c h _ _ _ hs,D.vac _ _ hs,map_zero,sub_zero]
  have e := uniqueness D hq vac v (i-1)
  rw [bracket_apply,diag,show i-1-i = -1 by omega,sub_eq_zero] at e
  exact e.symm

theorem determine {F G : Module.End ℂ V} (f : ∀ x, preserves (A x) F)
    (g : ∀ x, preserves (A x) G) (z : F w = G w) : F = G := by
  apply LinearMap.ext
  apply D.span (fun v => F v = G v) z ((map_zero F).trans (map_zero G).symm)
  · intro v u hv hu
    rw [map_add,map_add,hv,hu]
  · intro c v hv
    rw [map_smul,map_smul,hv]
  intro x v hv
  rw [f x _ _,g x _ _,hv]

theorem centralizer {F G : Module.End ℂ V} (f : ∀ x, preserves (A x) F)
    (g : ∀ x, preserves (A x) G) (v : V) : F (G v) = G (F v) := by
  obtain ⟨P,n,_,c,h,hp,hL⟩ := all_states D (F w)
  have sing : highest A (P (-1) w) := by
    intro x i hi
    rw [h,← f x i w,D.vac x _ hi,map_zero]
  have eq := determine D (central_field D c sing hp) f h
  rw [← eq]
  exact (hL G g _ v).symm

end CriticalFields
end

noncomputable section
namespace CriticalFields
variable {V X : Type} [AddCommGroup V] [Module ℂ V]
variable {A : X → Ops V} {w : V}

inductive built (A : X → Ops V) (w : V) : V → Prop where
  | start : built A w w
  | zero : built A w 0
  | add {u v} : built A w u → built A w v → built A w (u+v)
  | scalar (c : ℂ) {u} : built A w u → built A w (c • u)
  | gen (x : X) {u} : built A w u → built A w (A x (-1) u)

theorem built.nonneg (lawA : ∀ x y, ∃ z c, law (A x) (A y) (A z) c)
    (hv : highest A w) {v : V} (b : built A w v) :
    ∀ (i : ℤ), 0 ≤ i → ∀ x, built A w (A x i v) := by
  induction b with
  | start => intro i hi x; rw [hv x i hi]; exact .zero
  | zero => intro i _ x; rw [map_zero]; exact .zero
  | add _ _ a b =>
    intro i hi x
    rw [map_add]
    exact .add (a i hi x) (b i hi x)
  | scalar c _ a =>
    intro i hi x
    rw [map_smul]
    exact .scalar c (a i hi x)
  | gen y b ih =>
    intro i hi x
    obtain ⟨z,c,e⟩ := lawA x y
    rw [e]
    refine .add (.add (.gen _ (ih i hi x)) ?_) (.scalar _ b)
    by_cases h : i = 0
    · subst i; rw [zero_add]; exact .gen z b
    exact ih _ (by omega) z

theorem generate_quotient (s : FreeAlgebra ℂ (ℤ × X) → FreeAlgebra ℂ (ℤ × X) → Prop)
    (I : Submodule (RingQuot s) (RingQuot s))
    (A : X → Ops (RingQuot s ⧸ I))
    (act : ∀ x r v, A x r v = RingQuot.mkAlgHom ℂ s (FreeAlgebra.ι ℂ (r,x)) • v)
    (st : ∀ (i : ℤ) x v, built A (I.mkQ 1) v → built A (I.mkQ 1) (A x i v)) :
    generates A (I.mkQ 1) := by
  let p := RingQuot.mkAlgHom ℂ s
  let R := built A (I.mkQ 1)
  have m (a : FreeAlgebra ℂ (ℤ × X)) : ∀ v, R v → R (p a • v) := by
    induction a with
    | grade0 c =>
      intro v hv
      rw [AlgHom.commutes,algebraMap_smul]
      exact .scalar c hv
    | grade1 t =>
      intro v hv
      exact (act t.2 t.1 v) ▸ st t.1 t.2 v hv
    | mul a b ha hb =>
      intro v hv
      rw [map_mul,mul_smul]
      exact ha _ (hb _ hv)
    | add a b ha hb =>
      intro v hv
      rw [map_add,add_smul]
      exact .add (ha _ hv) (hb _ hv)
  intro P h0 hz ha hs hg v
  have b : built A (I.mkQ 1) v := by
    obtain ⟨u,rfl⟩ := I.mkQ_surjective v
    obtain ⟨a,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ s u
    have e := m a (I.mkQ 1) .start
    rw [← map_smul,smul_eq_mul,mul_one] at e
    exact e
  induction b with
  | start => exact h0
  | zero => exact hz
  | scalar c _ ih => exact hs c _ ih
  | add _ _ i j => exact ha _ _ i j
  | gen x _ ih => exact hg x _ ih

end CriticalFields
end

noncomputable section
namespace Critical83
open Matrix Function
open CriticalFields hiding map_sum
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Curr (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  ℤ → lieN n →ₗ[ℂ] Module.End ℂ V

def ops (A : Curr n V) (x : lieN n) : Ops V := fun i => A i x
def affine (A : Curr n V) : Prop := ∀ (x y : lieN n),
  law (ops A x) (ops A y) (ops A ⁅x,y⁆) (-(n:ℂ) * trace (x.val*y.val))

variable (hn : 2 ≤ n) (A : Curr n V) (H : affine A)

theorem affine.eqn (h : affine A) (x y : lieN n) (r s : ℤ) (v : V) :
    A r x (A s y v) = A s y (A r x v) + A (r+s) ⁅x,y⁆ v +
      (if r+s = 0 then (r:ℂ)*(-(n:ℂ)*trace (x.val*y.val)) else 0) • v :=
  h x y r s v

theorem affine.laws (h : affine A) : ∀ x y, ∃ z c, law (ops A x) (ops A y) (ops A z) c :=
  fun x y => ⟨_,_,h x y⟩

include hn in
theorem perfect (P : Submodule ℂ V) (i : ℤ) (v : V)
    (h : ∀ x y : lieN n, A i ⁅x,y⁆ v ∈ P) (x : lieN n) : A i x v ∈ P := by
  have c : (n:ℂ)+(n:ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have t : A i (∑ a, ∑ b, ⁅⁅x,E hn a b⁆,E hn b a⁆) v ∈ P := by
    simp only [map_sum,LinearMap.sum_apply]
    exact P.sum_mem fun _ _ => P.sum_mem fun _ _ => h _ _
  rw [adjoint_norm hn,map_smul,LinearMap.smul_apply] at t
  have q := P.smul_mem ((n:ℂ)+(n:ℂ))⁻¹ t
  rwa [inv_smul_smul₀ c] at q

def reachable (w : V) : Submodule ℂ V :=
  Submodule.ofLinearComb {v : V | built (ops A) w v} ⟨0, built.zero⟩
    fun _ h _ k a b => built.add (built.scalar a h) (built.scalar b k)

include hn H in
theorem negative (w : V) (i : ℕ) (x : lieN n) (v : V) (b : v ∈ reachable A w) :
    A (-1-i) x v ∈ reachable A w := by
  induction i generalizing v x with
  | zero => rw [Nat.cast_zero,sub_zero]; exact built.gen x b
  | succ i ih =>
    apply perfect hn A
    intro y z
    have t := H.eqn A y z (-1-i) (-1) v
    rw [ite_eq_right (by omega : (-1:ℤ)-i+ -1 ≠ 0),zero_smul,add_zero,
      show (-1:ℤ)-i+ -1 = -1-((i+1:ℕ):ℤ) by omega] at t
    rw [← sub_eq_iff_eq_add'.mpr t]
    exact (reachable A w).sub_mem (ih _ _ (built.gen z b)) (built.gen z (ih _ _ b))

include hn H in
theorem stable (w : V) (hw : highest (ops A) w) (i : ℤ) (x : lieN n)
    (v : V) (b : built (ops A) w v) : built (ops A) w (ops A x i v) := by
  by_cases hi : 0 ≤ i
  · exact built.nonneg (H.laws A) hw b _ hi _
  rw [show i = -1-((-1-i).toNat:ℤ) by omega]
  exact negative hn A H w _ x v b

include hn H in
theorem highest_of_two (w : V) (h0 : ∀ x, A 0 x w = 0) (h1 : ∀ x, A 1 x w = 0) :
    highest (ops A) w := by
  have h (i : ℕ) (x : lieN n) : A i x w = 0 := by
    induction i generalizing x with
    | zero => exact h0 x
    | succ i ih =>
      apply (show A ((i+1:ℕ):ℤ) x w ∈ (⊥ : Submodule ℂ V) → A ((i+1:ℕ):ℤ) x w = 0 from id)
      apply perfect hn A
      intro y z
      have t := H.eqn A y z i 1 w
      rw [ih,h1,map_zero,map_zero,zero_add,
        ite_eq_right (by omega : (i:ℤ)+1 ≠ 0),zero_smul,add_zero] at t
      rw [Int.natCast_succ,← t]
      exact Submodule.zero_mem _
  intro x i hi
  simpa only [ops, Int.toNat_of_nonneg hi] using h i.toNat x

end Critical83
end

noncomputable section
namespace Critical83
open CriticalFields hiding map_sum
open Matrix

set_option maxHeartbeats 2600000 in
theorem critical_commutative :
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
let weightSub : ℕ → Submodule ℂ V := fun d =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let pbwFil : ℕ → Submodule ℂ V := fun m =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let E0 : Fin n → Fin n → g := fun a b =>
  ⟨Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)),
   by
     change Matrix.trace (Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
     simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
     by_cases h : a = b
     · subst h
       have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
       simp [Matrix.trace_single_eq_same, inv_mul_cancel₀ hn]
     · simp [h]⟩
let chevalley : ℕ → V := fun d =>
  Finset.sum Finset.univ (fun α : Fin d → Fin n =>
    (List.ofFn (fun j : Fin d => E0 (α j) (α ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (le_refl _))⟩))).foldr
      (fun x acc => mode (-1) x • acc) vac)
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ f g₁ : Z, f * g₁ = g₁ * f) ∧
  (∀ v ∈ Zset, ∃! f : Module.End U V, f vac = v) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) =
    (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) ∧
  (∀ d, chevalley d ∈ weightSub d ∧ chevalley d ∈ pbwFil d) ∧
  (∀ k : ℕ, ∃! f : Z, f.val vac = (T ^ k) (chevalley 2)) ∧
  (∃ A : Curr n V, (∀ (i : ℤ) x v, A i x v = mode i x • v) ∧ affine A ∧ SystemData (ops A) vac T) ∧
  ∃ S₂ : Z, S₂.val vac = chevalley 2 ∧ S₂.val vac ∈ weightSub 2 ∧
    S₂.val vac ∈ pbwFil 2 ∧ ∃ c : ℂ, c ≠ 0 ∧ S₂.val vac - c • chevalley 2 ∈ pbwFil 1 := by
  classical
  intro n hn2 g FA ιF rel U πU mode Iplus V vac Zset weightSub pbwFil E0 chevalley
  obtain ⟨Z,T,hZ,hcy,hT,hder,hbounds,hjets,hquad⟩ := critical_quadratic n hn2
  have hv (r : ℕ) (x : g) : mode (r:ℤ) x • vac = 0 := by
    have h := (hZ (1 : Module.End U V)).mp Z.one_mem
    exact h r x
  have comm (r s : ℤ) (x y : g) : mode r x * mode s y - mode s y * mode r x =
      mode (r + s) ⁅x,y⁆ +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1 * y.1) * (r:ℂ) else 0) • (1:U) := by
    have h : rel (ιF (r,x)*ιF (s,y)-ιF (s,y)*ιF (r,x))
        (ιF (r+s,⁅x,y⁆) +
        (if r+s = 0 then -(n:ℂ) * Matrix.trace (x.1*y.1) * (r:ℂ) else 0) • (1:FA)) :=
      Or.inl ⟨r,s,x,y,rfl,rfl⟩
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_sub,map_mul,map_mul,map_add,map_smul,map_one] at e
    exact e
  have add (r : ℤ) (x y : g) : mode r (x+y) = mode r x + mode r y := by
    have h : rel (ιF (r,x+y)) (ιF (r,x)+ιF (r,y)) := Or.inr (Or.inl ⟨r,x,y,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_add] at e
    exact e
  have smul (r : ℤ) (c : ℂ) (x : g) : mode r (c • x) = c • mode r x := by
    have h : rel (ιF (r,c • x)) (c • ιF (r,x)) := Or.inr (Or.inr ⟨r,c,x,rfl,rfl⟩)
    have e := RingQuot.mkAlgHom_rel ℂ h
    rw [map_smul] at e
    exact e
  let A (r : ℤ) : g →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun x =>
        { toFun := fun v => mode r x • v
          map_add' := fun v w => smul_add _ _ _
          map_smul' := by intro c v; rw [RingHom.id_apply,smul_comm] }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        change mode r (x+y) • v = mode r x • v + mode r y • v
        rw [add,add_smul]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        change mode r (c • x) • v = c • mode r x • v
        rw [smul,smul_assoc] }
  have hA : affine A := by
    intro x y r s v
    change mode r x • mode s y • v =
      mode s y • mode r x • v + mode (r+s) ⁅x,y⁆ • v + _
    have hc := comm r s x y
    rw [mul_comm (-(n:ℂ) * trace (x.val*y.val))] at hc
    rw [← mul_smul,← mul_smul,sub_eq_iff_eq_add.mp hc,add_smul,add_smul,smul_assoc,one_smul]
    abel
  have hw : highest (ops A) vac := by
    intro x i hi
    rw [← Int.toNat_of_nonneg hi]
    exact hv _ _
  have data : SystemData (ops A) vac T := by
    refine ⟨?_,hA.laws A,hw,hT.1,fun x i v => hT.2 i x v⟩
    exact generate_quotient rel Iplus (ops A) (fun _ _ _ => rfl)
      (stable hn2 A hA vac hw)
  refine ⟨Z,T,hZ,?_,hcy,hT,hder,hbounds,hjets,⟨A,fun _ _ _ => rfl,hA,data⟩,hquad⟩
  intro f g₁
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have preservesA (u : Z) (x : g) : preserves (ops A x) (u.val.restrictScalars ℂ) :=
    fun i y => map_smul u.val (mode i x) y
  exact centralizer data (preservesA f) (preservesA g₁) v

end Critical83
end

noncomputable section
namespace CriticalPowers
open Finset
variable {V I : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

abbrev MatOp (I V : Type) [AddCommGroup V] [Module ℂ V] := I → I → Module.End ℂ V
variable (L : MatOp I V)

def powers : ℕ → MatOp I V
  | 0 => fun a b => if a = b then 1 else 0
  | d+1 => fun a b => ∑ i, L a i * powers d i b

theorem next (d : ℕ) (a b : I) (w : V) :
    powers L (d+1) a b w = ∑ i, L a i (powers L d i b w) := by
  simp only [powers,LinearMap.sum_apply,mul_apply_eq_comp]

def Manin : Prop := ∀ a i b j v,
  L a i (L b j v) - L b j (L a i v) = L b i (L a j v) - L a j (L b i v)

def row (F : I → I → V) (a b : I) := ∑ i, L a i (F i b)
def col (F : I → I → V) (a b : I) := ∑ i, L b i (F a i)
def symm (F : I → I → V) := ∀ a b, F a b = F b a

omit [DecidableEq I] in
theorem rcsymm (F : I → I → V) (h : symm F) :
    symm (row L F + col L F) := by
  intro a b
  change row L F a b + col L F a b = row L F b a + col L F b a
  unfold row col
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [h a i]
  · exact sum_congr rfl fun i _ => by rw [h i b]

omit [DecidableEq I] in
theorem crsymm (hL : Manin L) (F : I → I → V) (h : symm F) :
    symm (col L (row L F)) := by
  intro a b
  have aux (u v : I) : col L (row L F) u v + col L (row L F) u v =
      ∑ i, ∑ j, (L v j (L u i (F i j)) + L v i (L u j (F i j))) := by
    simp only [sum_add_distrib,col,row,map_sum]
    rw [sum_comm (f := fun i j => L v j (L u i (F i j)))]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]
  have e : col L (row L F) a b + col L (row L F) a b =
      col L (row L F) b a + col L (row L F) b a := by
    rw [aux,aux]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have t := hL a i b j (F i j)
    rw [sub_eq_sub_iff_add_eq_add] at t
    exact (add_comm _ _).trans (t.symm.trans (add_comm _ _))
  have he : (2:ℂ) • col L (row L F) a b = (2:ℂ) • col L (row L F) b a := by
    simpa only [two_smul ℂ] using e
  exact (smul_right_injective V (by norm_num : (2:ℂ) ≠ 0)) he

def convolution (c d : I) (w : V) (m : ℕ) (a b : I) : V :=
  ∑ k ∈ antidiagonal m, powers L k.1 a c (powers L k.2 b d w)

theorem recurrence (c d : I) (w : V) (m : ℕ) (a b : I) :
    convolution L c d w (m+1) a b =
      (if a = c then powers L (m+1) b d w else 0) + row L (convolution L c d w m) a b := by
  rw [convolution,Finset.Nat.sum_antidiagonal_succ]
  simp only [row,convolution,next,map_sum]
  rw [sum_comm (s := univ) (t := antidiagonal m)]
  by_cases h : a = c <;> simp [powers,h]

theorem recurrence_two (c d : I) (w : V) (m : ℕ) :
    convolution L c d w (m+2) =
      (row L (convolution L c d w (m+1)) + col L (convolution L c d w (m+1))) -
      col L (row L (convolution L c d w m)) := by
  funext a b
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [recurrence L c d w (m+1)]
  have h : col L (convolution L c d w (m+1)) a b =
      (if a = c then powers L (m+2) b d w else 0) + col L (row L (convolution L c d w m)) a b := by
    simp only [col,recurrence L c d w m,map_add,sum_add_distrib]
    by_cases e : a = c <;> simp [e,next]
  rw [h]
  abel

def both (c d : I) (w : V) (m : ℕ) :=
  convolution L c d w m + convolution L d c w m

theorem both_step (c d : I) (w : V) (m : ℕ) :
    both L c d w (m+2) =
      (row L (both L c d w (m+1)) + col L (both L c d w (m+1))) -
      col L (row L (both L c d w m)) := by
  unfold both
  rw [recurrence_two,recurrence_two]
  funext a b
  simp only [row,col,Pi.add_apply,Pi.sub_apply,map_sum,map_add,sum_add_distrib]
  abel

theorem both_symm (hL : Manin L) (c d : I) (w : V) (m : ℕ) :
    symm (both L c d w m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro a b
    simp only [both,Pi.add_apply,convolution,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,powers]
    split_ifs <;> simp
  | one =>
    intro a b
    have e (a b c d : I) : convolution L c d w 1 a b =
        (if a = c then L b d w else 0) + (if b = d then L a c w else 0) := by
      rw [convolution,Finset.Nat.sum_antidiagonal_succ]
      have t (a b : I) : powers L 1 a b = L a b := by
        rw [powers]
        simp only [powers,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
      simp only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton,t,show 0+1 = (1:ℕ) from rfl]
      simp only [powers]
      split_ifs <;> simp
    simp only [both,Pi.add_apply,e]
    abel
  | more m h k =>
    rw [both_step]
    intro a b
    simp only [Pi.sub_apply]
    rw [rcsymm L _ k a b,crsymm L hL _ h a b]

end CriticalPowers
end

noncomputable section
namespace CriticalPowers
open Finset
variable {V I : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
variable (L : MatOp I V) (w : V) (p q : I)

def correction (F : I → I → V) (a b : I) :=
  ((if a = q then F p b else 0) + (if a = b then F p q else 0)) -
  (if b = p then F a q + (if a = q then ∑ i, F i i else 0) else 0)

def onVac (m : ℕ) (a b : I) := powers L m a b w
def part (m : ℕ) (a b : I) :=
  both L q b w m a p - (if b = p then ∑ i, both L q i w m a i else 0)

theorem tr_part (h : Manin L) (m : ℕ) : ∑ i, part L w p q m i i = 0 := by
  simp only [part,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  exact sub_eq_zero.mpr (sum_congr rfl fun i _ => both_symm L h q i w m i p)

theorem sboth (m : ℕ) (a b c d : I) : both L c d w (m+1) a b =
    ((if a = c then onVac L w (m+1) b d else 0) +
      (if a = d then onVac L w (m+1) b c else 0)) +
    ∑ i, L a i (both L c d w m i b) := by
  simp only [both,Pi.add_apply,recurrence,onVac,row,map_add,sum_add_distrib]
  abel

theorem contract (m : ℕ) (a : I) :
    ∑ i, both L q i w (m+1) a i =
       (onVac L w (m+1) a q + (if a = q then ∑ i, onVac L w (m+1) i i else 0)) +
       ∑ j, L a j (∑ i, both L q i w m j i) := by
  simp only [sboth,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,map_sum]
  rw [sum_comm (f := fun i j => L a j (both L q i w m j i))]
  by_cases h : a = q <;> simp only [h,↓reduceIte,sum_const_zero] <;> abel

theorem part_step (m : ℕ) (a b : I) :
    part L w p q (m+1) a b =
      (∑ i, L a i (part L w p q m i b)) + correction p q (onVac L w (m+1)) a b := by
  rw [part,sboth,contract]
  by_cases h : b = p <;> simp only [part,correction,h,↓reduceIte,map_sub,map_zero,
      sum_sub_distrib,sum_const_zero] <;> abel

theorem part_start (a b : I) :
    part L w p q 0 a b = correction p q (onVac L w 0) a b := by
  have eq (a b c d : I) :
      both L c d w 0 a b = (if a = c then onVac L w 0 b d else 0) +
        (if a = d then onVac L w 0 b c else 0) := by
    simp only [both,Pi.add_apply,convolution,Finset.Nat.antidiagonal_zero,sum_singleton,onVac,powers]
    split_ifs <;> simp
  simp only [part,correction,eq,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte]
  by_cases h : a = q <;> simp [h,add_comm]

def ladder (D : Module.End ℂ V) :=
  ∀ (m : ℕ) (a b : I), D (onVac L w (m+1) a b) =
      (∑ i, L a i (D (onVac L w m i b))) + correction p q (onVac L w m) a b

def trState (m : ℕ) := ∑ i, onVac L w m i i

theorem vanish (h : Manin L) (D : Module.End ℂ V) (z : D w = 0)
    (hr : ladder L w p q D) (m : ℕ) : D (trState L w m) = 0 := by
  have zero (a b : I) : D (onVac L w 0 a b) = 0 := by
    unfold onVac
    rw [powers]
    by_cases ha : a = b <;> simp [ha,z]
  have e (k : ℕ) (a b : I) : D (onVac L w (k+1) a b) = part L w p q k a b := by
    induction k generalizing a b with
    | zero => rw [hr]; simp only [zero,map_zero,sum_const_zero,zero_add,part_start]
    | succ k ih =>
      rw [hr,part_step]
      simp only [ih]
  rw [trState,map_sum]
  cases m with
  | zero => exact sum_eq_zero fun _ _ => zero _ _
  | succ k => simp only [e]; exact tr_part L w p q h k

end CriticalPowers
end

noncomputable section
namespace Critical83
open Matrix Finset CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (H : affine A) (D : SystemData (ops A) w T)

def unitMode (r : ℤ) (a b : Fin n) := A r (E hn a b)
def Lax (a b : Fin n) := unitMode hn A (-1) a b + if a = b then T else 0

theorem lash (a b : Fin n) (v : V) :
    Lax hn A T a b v = unitMode hn A (-1) a b v + if a = b then T v else 0 := by
  by_cases h : a = b <;> simp [Lax,h]

theorem br_units (p q a b : Fin n) :
    ⁅E hn p q,E hn a b⁆ =
    (if a = q then E hn p b else 0) - (if b = p then E hn a q else 0) := by
  have h := bracketE hn (E hn p q) a b
  rw [evalE,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    sub_sub_sub_cancel_right] at h
  apply_fun proj hn at h
  rw [proj_sl,map_sub] at h
  have t (i j k l : Fin n) :
      proj hn (e i j * e k l) = if j = k then E hn i l else 0 := by
    by_cases h : j = k
    · subst k; simp [E,e]
    simp [e,h]
  rw [h,t,t]
  simp only [eq_comm (a:=a) (b:=q)]

include H in
theorem um_comm (p q a b : Fin n) (r s : ℤ) (v : V) :
    unitMode hn A r p q (unitMode hn A s a b v) -
      unitMode hn A s a b (unitMode hn A r p q v) =
    ((if a = q then unitMode hn A (r+s) p b v else 0) -
      (if b = p then unitMode hn A (r+s) a q v else 0)) +
    (if r+s = 0 then (r:ℂ)*(-(n:ℂ)*trace ((E hn p q).val*(E hn a b).val)) else 0) • v := by
  unfold unitMode
  rw [H.eqn A,br_units hn,map_sub,LinearMap.sub_apply]
  by_cases h : a = q <;> by_cases k : b = p <;>
    simp only [h,k,↓reduceIte,map_zero,LinearMap.zero_apply] <;> abel

include D in
theorem shift_um (a b : Fin n) (v : V) :
    T (unitMode hn A (-1) a b v) =
    unitMode hn A (-2) a b v + unitMode hn A (-1) a b (T v) := by
  have h := D.trans (E hn a b) (-1) v
  simpa only [unitMode,ops,Int.cast_neg,Int.cast_one,neg_neg,one_smul,show (-1:ℤ)-1 = -2 by rfl] using h

include H D in
theorem lax_br (a i b j : Fin n) (v : V) :
    Lax hn A T a i (Lax hn A T b j v) - Lax hn A T b j (Lax hn A T a i v) =
      ((if b = i then unitMode hn A (-2) a j v else 0) -
        (if j = a then unitMode hn A (-2) b i v else 0)) +
      ((if a = i then unitMode hn A (-2) b j v else 0) -
        (if b = j then unitMode hn A (-2) a i v else 0)) := by
  have h := um_comm hn A H a i b j (-1) (-1) v
  rw [ite_eq_right (by decide : (-1:ℤ)+ -1 ≠ 0),zero_smul,add_zero,
    show (-1:ℤ)+ -1 = -2 by rfl] at h
  simp only [lash,map_add,apply_ite T,apply_ite (unitMode hn A (-1) _ _),map_zero,shift_um hn A w T D]
  rw [sub_eq_iff_eq_add.mp h]
  split_ifs <;> abel

include H D in
theorem lax_manin : Manin (Lax hn A T) := by
  intro a i b j v
  rw [lax_br hn A w T H D,lax_br hn A w T H D]
  simp only [eq_comm (a:=j) (b:=a),eq_comm (a:=j) (b:=b)]
  abel

include D in
theorem t_action (p q : Fin n) (r : ℤ) (v : V) :
    unitMode hn A r p q (T v) = T (unitMode hn A r p q v) +
      (r:ℂ) • unitMode hn A (r-1) p q v := by
  have e : T (unitMode hn A r p q v) =
      (-(r:ℂ)) • unitMode hn A (r-1) p q v + unitMode hn A r p q (T v) :=
    D.trans _ _ _
  rw [e,neg_smul]
  abel

include H D in
theorem act_zero (p q a b : Fin n) (v : V) :
    unitMode hn A 0 p q (Lax hn A T a b v) =
      Lax hn A T a b (unitMode hn A 0 p q v) +
      ((if a = q then Lax hn A T p b v else 0) -
        (if b = p then Lax hn A T a q v else 0)) := by
  have h := um_comm hn A H p q a b 0 (-1) v
  rw [zero_add,ite_eq_right (by decide : (-1:ℤ) ≠ 0),zero_smul,add_zero] at h
  simp only [lash,map_add,apply_ite (unitMode hn A 0 p q),map_zero,t_action hn A w T D,
    Int.cast_zero,zero_smul,add_zero,sub_eq_iff_eq_add.mp h]
  simp only [eq_comm (a:=p) (b:=b)]
  split_ifs <;> abel

theorem level (p q a b : Fin n) :
    -(n:ℂ)*trace ((E hn p q).val*(E hn a b).val) =
    (if a = q then (if b = p then -(n:ℂ) else 0) else 0) +
    (if a = b then (if p = q then 1 else 0) else 0) := by
  rw [dualE,evalE,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [e,Matrix.single_apply,eq_comm (a:=b) (b:=a),eq_comm (a:=p) (b:=b),
    eq_comm (a:=q) (b:=a)]
  split_ifs <;> simp [mul_sub,nz] <;> tauto

include H D in
theorem act_one (p q a b : Fin n) (v : V) :
    unitMode hn A 1 p q (Lax hn A T a b v) =
      Lax hn A T a b (unitMode hn A 1 p q v) +
      (if a = b then unitMode hn A 0 p q v else 0) +
      ((if a = q then unitMode hn A 0 p b v else 0) -
        (if b = p then unitMode hn A 0 a q v else 0)) +
      ((if a = q then (if b = p then -(n:ℂ) else 0) else 0) +
       (if a = b then (if p = q then 1 else 0) else 0)) • v := by
  have h := um_comm hn A H p q a b 1 (-1) v
  rw [show (1:ℤ)+ -1 = 0 by rfl,ite_eq_left rfl,Int.cast_one,one_mul,level hn] at h
  simp only [lash,map_add,apply_ite (unitMode hn A 1 p q),map_zero,t_action hn A w T D,
    Int.cast_one,one_smul,sub_self,sub_eq_iff_eq_add.mp h]
  split_ifs <;> abel

end Critical83
end

noncomputable section
namespace Critical83
open Finset CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (hn : 2 ≤ n) (A : Curr n V) (w : V) (T : Module.End ℂ V)
variable (H : affine A) (D : SystemData (ops A) w T)

theorem step_vac (L : MatOp (Fin n) V) (d : ℕ) (a b : Fin n) :
    onVac L w (d+1) a b = ∑ i, L a i (onVac L w d i b) := next L d a b w

include H D in
theorem covariant (p q : Fin n) (d : ℕ) (a b : Fin n) :
    unitMode hn A 0 p q (onVac (Lax hn A T) w d a b) =
      (if a = q then onVac (Lax hn A T) w d p b else 0) -
      (if b = p then onVac (Lax hn A T) w d a q else 0) := by
  induction d generalizing a b with
  | zero =>
    have z : unitMode hn A 0 p q w = 0 := D.vac _ _ le_rfl
    simp only [onVac,powers,eq_comm (a:=p) (b:=b)]
    split_ifs <;> simp [z]
  | succ d ih =>
    simp only [step_vac,map_sum,act_zero hn A w T H D,ih,map_sub,apply_ite (Lax hn A T _ _),
      map_zero,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    by_cases h : a = q <;> by_cases e : b = p <;>
      simp only [h,e,↓reduceIte,sum_const_zero] <;> abel

include H D in
theorem ladder_lax (p q : Fin n) :
    ladder (Lax hn A T) w p q (unitMode hn A 1 p q) := by
  intro m a b
  let F := onVac (Lax hn A T) w m
  have aux : ∑ i, (if a = q then unitMode hn A 0 p i (F i b) else 0) =
      if a = q then (n:ℂ) • F p b - (if b = p then ∑ i, F i i else 0) else 0 := by
    by_cases e : a = q
    · simp only [e,↓reduceIte,F,covariant hn A w T H D,sum_sub_distrib,sum_const,
        card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
      by_cases h : b = p <;> simp [h]
    simp [e]
  have c₁ : ∑ i, (if a = q then (if i = p then -(n:ℂ) else 0) else 0) • F i b =
      if a = q then -(n:ℂ) • F p b else 0 := by
    by_cases h : a = q <;> simp [h,ite_smul]
  have c₂ : ∑ i, (if a = i then (if p = q then (1:ℂ) else 0) else 0) • F i b =
      if p = q then F a b else 0 := by
    by_cases h : p = q <;> simp [h,ite_smul]
  rw [step_vac,map_sum]
  simp only [act_one hn A w T H D,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq,sum_ite_eq',mem_univ,↓reduceIte,add_smul]
  rw [aux,c₁,c₂]
  unfold F
  simp only [covariant hn A w T H D,correction,eq_comm (a:=b) (b:=a),neg_smul]
  split_ifs <;> abel

theorem expand_ann (r : ℤ) (v : V) (h : ∀ a b, unitMode hn A r a b v = 0) (x : lieN n) :
    A r x v = 0 := by
  rw [← expandE hn x]
  unfold unitMode at h
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,smul_zero,sum_const_zero]

include H D in
theorem sugawara (d : ℕ) : highest (ops A) (trState (Lax hn A T) w d) := by
  apply highest_of_two hn A H
  · apply expand_ann hn
    intro p q
    rw [trState,map_sum]
    simp only [covariant hn A w T H D,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,sub_self]
  apply expand_ann hn
  intro p q
  exact vanish _ w p q (lax_manin hn A w T H D) _ (D.vac _ _ (by decide))
    (ladder_lax hn A w T H D p q) d

end Critical83
end

noncomputable section
namespace CriticalPowers
variable {I V X : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
variable (E : I → I → X) (M : X → Module.End ℂ V) (w : V)

def following {d : ℕ} (α : Fin d → I) (b : I) (j : Fin d) :=
  if h : j.val+1 < d then α ⟨j.val+1,h⟩ else b

def path {d : ℕ} (α : Fin d → I) (b : I) :=
  (List.ofFn (fun j => E (α j) (following α b j))).foldr (fun x acc => M x acc) w

omit [Fintype I] [DecidableEq I] in
theorem path_cons {d : ℕ} (a b : I) (α : Fin (d+1) → I) :
    path E M w (Fin.cons a α : Fin (d+2) → I) b =
       M (E a (α 0)) (path E M w α b) := by
  have eq (j : Fin (d+1)) :
      following (Fin.cons a α : Fin (d+2) → I) b j.succ = following α b j := by
    unfold following
    simp only [Fin.val_succ,Nat.add_lt_add_iff_right]
    split
    · rename_i h
      change (Fin.cons a α : Fin (d+2) → I) (Fin.succ (⟨j.val+1,by omega⟩ : Fin (d+1))) = _
      rw [Fin.cons_succ]
    rfl
  have h0 : following (Fin.cons a α : Fin (d+2) → I) b 0 = α 0 := by
    rw [following,dite_eq_left (by simp)]
    change (Fin.cons a α : Fin (d+2) → I) (Fin.succ (0:Fin (d+1))) = _
    rw [Fin.cons_succ]
  unfold path
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h0,eq,List.foldr_cons]

omit [DecidableEq I] [Module ℂ V] in
theorem sum_cons {d : ℕ} (F : (Fin (d+1) → I) → V) :
    ∑ α, F α = ∑ a, ∑ β : Fin d → I, F (Fin.cons a β) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d+1) => I)) _ F (fun _ => rfl)

theorem path_entry (d : ℕ) (a b : I) :
    (∑ α : Fin d → I, path E M w (Fin.cons a α : Fin (d+1) → I) b) =
      onVac (fun i j => M (E i j)) w (d+1) a b := by
  induction d generalizing a with
  | zero =>
    rw [Fintype.sum_unique,onVac,next]
    simp only [powers]
    rw [Finset.sum_eq_single b]
    · simp [path,List.ofFn_succ,following]
    · intro i _ hi; simp [hi]
    simp
  | succ d ih =>
    rw [sum_cons,onVac,next]
    apply Finset.sum_congr rfl
    intro i _
    simp only [path_cons,Fin.cons_zero,← map_sum,ih,onVac]

theorem trace_path (d : ℕ) :
    (∑ α : Fin (d+1) → I,
      (List.ofFn (fun j : Fin (d+1) => E (α j)
        (α ⟨(j.val+1) % (d+1),Nat.mod_lt _ (Nat.succ_pos d)⟩))).foldr (fun x acc => M x acc) w) =
       trState (fun i j => M (E i j)) w (d+1) := by
  have eq (α : Fin (d+1) → I) (j : Fin (d+1)) :
      α ⟨(j.val+1) % (d+1),Nat.mod_lt _ (Nat.succ_pos d)⟩ = following α (α 0) j := by
    unfold following
    split
    · rename_i h
      exact congrArg α (Fin.ext (Nat.mod_eq_of_lt h))
    · apply congrArg α
      apply Fin.ext
      simp only [show j.val + 1 = d+1 by omega,Nat.mod_self,Fin.val_zero]
  simp_rw [eq]
  change (∑ α : Fin (d+1) → I, path E M w α (α 0)) = _
  rw [sum_cons,trState]
  simp only [Fin.cons_zero,path_entry]

end CriticalPowers
end

noncomputable section
namespace Critical83
open CriticalPowers
open CriticalFields hiding map_sum
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (A : Curr n V) (w : V) (T : Module.End ℂ V) (D : SystemData (ops A) w T)

def word (l : List (ℕ × lieN n)) : V :=
  l.foldr (fun p acc => A (-(p.1:ℤ)) p.2 acc) w

def space (d k : ℕ) := Submodule.span ℂ {v : V | ∃ l : List (ℕ × lieN n),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧ l.length ≤ k ∧ v = word A w l}

theorem word_mem (l : List (ℕ × lieN n)) (h : ∀ p ∈ l, 1 ≤ p.1) :
    word A w l ∈ space A w (l.map Prod.fst).sum l.length :=
  Submodule.subset_span ⟨l,h,rfl,le_rfl,rfl⟩

theorem vac_space : w ∈ space A w 0 0 := word_mem A w [] (by simp)

theorem mono_space (d : ℕ) {k m : ℕ} (h : k ≤ m) :
    space A w d k ≤ space A w d m := by
  apply Submodule.span_mono
  rintro v ⟨l,hl,hd,hk,hv⟩
  exact ⟨l,hl,hd,hk.trans h,hv⟩

theorem push_space (d k : ℕ) (i : ℕ) (hi : 1 ≤ i) (x : lieN n)
    (v : V) (hv : v ∈ space A w d k) :
    A (-(i:ℤ)) x v ∈ space A w (i+d) (k+1) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,hl,hd,hk,rfl⟩ := h
    refine Submodule.subset_span ⟨(i,x)::l,?_,by simp [hd],by simp [hk],rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact hi
    exact hl _ hm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem push_one (d k : ℕ) (x : lieN n) (v : V) (h : v ∈ space A w d k) :
    A (-1) x v ∈ space A w (d+1) (k+1) := by
  rw [Nat.add_comm d]
  exact push_space A w d k 1 le_rfl x v h

include D in
theorem trans_word (l : List (ℕ × lieN n)) (h : ∀ p ∈ l, 1 ≤ p.1) :
    T (word A w l) ∈ space A w ((l.map Prod.fst).sum+1) l.length := by
  induction l with
  | nil =>
    change T w ∈ _
    rw [D.dt]
    exact Submodule.zero_mem _
  | cons p l ih =>
    obtain ⟨i,x⟩ := p
    have hi : 1 ≤ i := h _ List.mem_cons_self
    have hl : ∀ p ∈ l, 1 ≤ p.1 := fun _ hm => h _ (List.mem_cons_of_mem _ hm)
    have ht : T (A (-(i:ℤ)) x (word A w l)) =
        (-((-(i:ℤ)):ℂ)) • A (-(i:ℤ)-1) x (word A w l) +
        A (-(i:ℤ)) x (T (word A w l)) := D.trans _ _ _
    change T (A (-(i:ℤ)) x (word A w l)) ∈ _
    rw [ht,show -(i:ℤ)-1 = -((i+1:ℕ):ℤ) by omega]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      rw [show i + (l.map Prod.fst).sum + 1 = (i+1)+(l.map Prod.fst).sum by omega]
      exact push_space A w _ _ _ (by omega) x _ (word_mem A w l hl)
    rw [Nat.add_assoc]
    exact push_space A w _ _ _ hi x _ (ih hl)

include D in
theorem trans_space (d k : ℕ) (v : V) (hv : v ∈ space A w d k) :
    T v ∈ space A w (d+1) k := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,hl,rfl,hk,rfl⟩ := h
    exact mono_space A w _ hk (trans_word A w T D l hl)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

variable (hn : 2 ≤ n)
include D in
theorem powers_in (m : ℕ) (a b : Fin n) :
    onVac (Lax hn A T) w m a b ∈ space A w m m := by
  induction m generalizing a with
  | zero =>
    by_cases h : a = b
    · simpa [onVac,powers,h] using vac_space A w
    simp [onVac,powers,h]
  | succ m ih =>
    rw [step_vac]
    apply Submodule.sum_mem
    intro i _
    rw [lash]
    apply Submodule.add_mem
    · exact push_one A w _ _ _ _ (ih i)
    split
    · exact mono_space A w _ (Nat.le_succ _) (trans_space A w T D _ _ _ (ih _))
    exact Submodule.zero_mem _

include D in
theorem leading (m : ℕ) (a b : Fin n) :
    onVac (Lax hn A T) w (m+1) a b - onVac (unitMode hn A (-1)) w (m+1) a b ∈
      space A w (m+1) m := by
  induction m generalizing a with
  | zero =>
    rw [step_vac,step_vac,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    by_cases h : i = b <;> by_cases k : a = i <;>
      simp [onVac,powers,lash,D.dt,h,k]
  | succ m ih =>
    rw [step_vac,step_vac,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [lash,add_sub_right_comm,← map_sub]
    apply Submodule.add_mem
    · exact push_one A w _ _ _ _ (ih i)
    split
    · exact trans_space A w T D _ _ _ (powers_in A w T D hn _ _ _)
    exact Submodule.zero_mem _

include D in
theorem trace_bounds (m : ℕ) :
    trState (Lax hn A T) w (m+1) ∈ space A w (m+1) (m+1) ∧
    trState (Lax hn A T) w (m+1) - trState (unitMode hn A (-1)) w (m+1) ∈ space A w (m+1) m := by
  unfold trState
  rw [← Finset.sum_sub_distrib]
  exact ⟨Submodule.sum_mem _ (fun _ _ => powers_in A w T D hn _ _ _),
    Submodule.sum_mem _ (fun _ _ => leading A w T D hn _ _ _)⟩
end Critical83
end

noncomputable section
namespace Critical83

theorem generic_jets {Z V I : Type} [Ring Z] [Algebra ℂ Z] [AddCommGroup V] [Module ℂ V]
    (hcomm : ∀ a b : Z, a * b = b * a) (T : Module.End ℂ V) (e : Z → V)
    (inj : Function.Injective e) (hder : ∀ z, ∃ z', e z' = T (e z)) (S : I → Z) :
    ∃! Φ : MvPolynomial (I × ℕ) ℂ →ₐ[ℂ] Z,
      ∀ (i : I) (k : ℕ), e (Φ (MvPolynomial.X (i,k))) = (T ^ k) (e (S i)) := by
  let _ : CommRing Z := { (inferInstance : Ring Z) with mul_comm := hcomm }
  have jets (i : I) (k : ℕ) : ∃ z : Z, e z = (T ^ k) (e (S i)) := by
    induction k with
    | zero => exact ⟨S i,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨z',hz'⟩ := hder z
      exact ⟨z',by rw [hz',hz,pow_succ',mul_apply_eq_comp]⟩
  let j := fun p : I × ℕ => (jets p.1 p.2).choose
  let F : MvPolynomial (I × ℕ) ℂ →ₐ[ℂ] Z := MvPolynomial.aeval j
  have fe (i k) : e (F (MvPolynomial.X (i,k))) = (T ^ k) (e (S i)) := by
    rw [show F = MvPolynomial.aeval j from rfl,MvPolynomial.aeval_X]
    exact (jets i k).choose_spec
  refine ⟨F,fe,?_⟩
  intro G hG
  apply MvPolynomial.algHom_ext
  rintro ⟨i,k⟩
  exact inj ((hG i k).trans (fe i k).symm)
end Critical83
end

noncomputable section
namespace Critical83
open CriticalPowers
open CriticalFields hiding map_sum

set_option maxHeartbeats 6500000 in
theorem critical_generators :
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
let weightSub : ℕ → Submodule ℂ V := fun d =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let pbwFil : ℕ → Submodule ℂ V := fun m =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let E0 : Fin n → Fin n → g := fun a b =>
  ⟨Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)),
   by
     change Matrix.trace (Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
     simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
     by_cases h : a = b
     · subst h
       have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
       simp [Matrix.trace_single_eq_same, inv_mul_cancel₀ hn]
     · simp [h]⟩
let chevalley : ℕ → V := fun d =>
  Finset.sum Finset.univ (fun α : Fin d → Fin n =>
    (List.ofFn (fun j : Fin d => E0 (α j) (α ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (le_refl _))⟩))).foldr
      (fun x acc => mode (-1) x • acc) vac)
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V) (S : Fin (n - 1) → Z),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ f g₁ : Z, f * g₁ = g₁ * f) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) = (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) ∧
  (∀ i : Fin (n - 1), (S i).1 vac ∈ weightSub (i.1 + 2) ∧ (S i).1 vac ∈ pbwFil (i.1 + 2)) ∧
  (∃! Φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ →ₐ[ℂ] Z,
    ∀ (i : Fin (n - 1)) (k : ℕ), (Φ (MvPolynomial.X (i, k))).1 vac = (T ^ k) ((S i).1 vac)) ∧
  (∀ i : Fin (n - 1), (S i).1 vac - chevalley (i.1 + 2) ∈ pbwFil (i.1 + 1)) ∧
  (∃ (cZ : CommRing Z) (mZV : @Module Z V cZ.toSemiring _),
    (∀ (z : Z) (v : V), @HSMul.hSMul Z V V (@instHSMul Z V mZV.toSMul) z v = z.1 v)) ∧
  (∀ v ∈ Zset, ∃! f : Z, f.1 vac = v) ∧
  (∃ A : Curr n V, (∀ (i : ℤ) x v, A i x v = mode i x • v) ∧ affine A ∧ SystemData (ops A) vac T ∧
    ∀ i, (S i).1 vac = trState (Lax hn2 A T) vac (i.val+2)) := by
  classical
  intro n hn2 g FA ιF rel U πU mode Iplus V vac Zset weightSub pbwFil E0 chevalley
  obtain ⟨Z,T,hZ,hcomm,hcy,hT,hder,_,_,⟨A,act,H,D⟩,_⟩ := critical_commutative n hn2
  have heval (v : V) (h : v ∈ Zset) : ∃! f : Z, f.val vac = v := by
    obtain ⟨f,hf,hu⟩ := hcy v h
    exact ⟨⟨f,(hZ f).mpr (hf.symm ▸ h)⟩,hf,fun y hy => Subtype.ext (hu _ hy)⟩
  have sing (d : ℕ) : trState (Lax hn2 A T) vac d ∈ Zset := by
    intro r x
    rw [← act]
    exact sugawara hn2 A vac T H D d x r (by omega)
  let S (i : Fin (n-1)) := (heval _ (sing (i.val+2))).choose
  have ss (i : Fin (n-1)) : (S i).val vac = trState (Lax hn2 A T) vac (i.val+2) :=
    (heval _ (sing (i.val+2))).choose_spec.1
  have hword (l : List (ℕ × g)) : word A vac l =
      l.foldr (fun p acc => mode (-(p.1:ℤ)) p.2 • acc) vac := by
    simp only [word,act]
    rfl
  have deg (d k : ℕ) : space A vac d k ≤ weightSub d := by
    apply Submodule.span_mono
    rintro v ⟨l,h,hd,_,rfl⟩
    exact ⟨l,h,hd,hword l⟩
  have fil (d k : ℕ) : space A vac d k ≤ pbwFil k := by
    apply Submodule.span_mono
    rintro v ⟨l,h,_,hk,rfl⟩
    exact ⟨l,h,hk,hword l⟩
  have trace_eq (d : ℕ) :
      chevalley (d+1) = trState (unitMode hn2 A (-1)) vac (d+1) := by
    have e : E0 = E hn2 := funext fun a => funext fun b => Subtype.ext (evalE hn2 a b).symm
    have hm : (fun (x : g) (v : V) => mode (-1) x • v) = fun x v => A (-1) x v :=
      funext fun x => funext fun v => (act _ _ _).symm
    unfold chevalley
    rw [e,hm]
    exact trace_path (E hn2) (A (-1)) vac d
  let cZ : CommRing Z := { (inferInstance : Ring Z) with mul_comm := hcomm }
  refine ⟨Z,T,S,hZ,hcomm,hT,hder,?_,?_,?_,⟨cZ,Module.compHom V Z.val.toRingHom,fun _ _ => rfl⟩,
    heval,⟨A,act,H,D,ss⟩⟩
  · intro i
    rw [ss]
    have ht := (trace_bounds A vac T D hn2 (i.val+1)).1
    exact ⟨deg _ _ ht,fil _ _ ht⟩
  · apply generic_jets hcomm T (fun z : Z => z.val vac) _ hder S
    intro f g h
    exact (heval _ ((hZ g.val).mp g.property)).unique h rfl
  · intro i
    rw [ss,trace_eq (i.val+1)]
    exact fil _ _ (trace_bounds A vac T D hn2 (i.val+1)).2

end Critical83
end

/- Filtration arguments reducing the theorem to generation of symbols and a free basis. -/

noncomputable section
namespace CriticalSymbols
variable {W V : Type} [AddCommGroup W] [AddCommGroup V]

/-- Induction along a filtration.  The injectivity and generation conditions
    are checked one layer at a time. -/
theorem lift_bijective (f : W →+ V) (E : ℕ → Set W) (F : ℕ → Set V)
    (e0 : ∀ u ∈ E 0, u = 0) (f0 : ∀ v ∈ F 0, v = 0)
    (ex : ∀ u, ∃ k, u ∈ E k) (fx : ∀ v, ∃ k, v ∈ F k)
    (hz : ∀ k, (0:V) ∈ F k)
    (reflect : ∀ k u, u ∈ E (k+1) → f u ∈ F k → u ∈ E k)
    (generate : ∀ k v, v ∈ F (k+1) → ∃ u, v - f u ∈ F k) :
    Function.Bijective f := by
  constructor
  · have ker (u : W) (h : f u = 0) : u = 0 := by
      obtain ⟨k,hk⟩ := ex u
      induction k with
      | zero => exact e0 u hk
      | succ k ih => exact ih (reflect k _ hk (h.symm ▸ hz k))
    intro u v h
    exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,h,sub_self]))
  intro v
  obtain ⟨k,hk⟩ := fx v
  induction k generalizing v with
  | zero => exact ⟨0,(map_zero _).trans (f0 v hk).symm⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := generate k v hk
    obtain ⟨t,ht⟩ := ih _ hu
    exact ⟨t+u,by rw [map_add,ht,sub_add_cancel]⟩

variable {Z P : Type} [CommRing Z] [CommRing P] [Algebra ℂ P] [Algebra ℂ Z]
variable [Module Z V]

/-- Lifting invariant symbols only needs stability under subtraction of
    images of polynomials. -/
theorem lift_invariants (F : ℕ → Set V) (w : V) (φ : P →ₐ[ℂ] Z)
    (f0 : ∀ v ∈ F 0, v = 0) (fx : ∀ v, ∃ k, v ∈ F k)
    (generate : ∀ k (z : Z), z • w ∈ F (k+1) → ∃ p, z • w - φ p • w ∈ F k)
    (separates : Function.Injective (fun z : Z => z • w)) : Function.Surjective φ := by
  intro z
  obtain ⟨k,hk⟩ := fx (z • w)
  induction k generalizing z with
  | zero =>
    refine ⟨0,separates ?_⟩
    change φ 0 • w = z • w
    rw [map_zero,zero_smul,f0 _ hk]
  | succ k ih =>
    obtain ⟨p,hp⟩ := generate k z hk
    rw [← sub_smul] at hp
    obtain ⟨q,hq⟩ := ih _ hp
    exact ⟨q+p,by rw [map_add,hq,sub_add_cancel]⟩

/-- The same family that lifts a basis proves faithfulness of the
    polynomial action and flatness for the resulting central algebra. -/
theorem recover {I : Type} (i₀ : I) (φ : P →ₐ[ℂ] Z)
    (g : (I →₀ P) →+ V) (hg : ∀ p u, g (p • u) = φ p • g u)
    (bij : Function.Bijective g) (sur : Function.Surjective φ) :
    (∃ ψ : P ≃ₐ[ℂ] Z, ∀ p, ψ p = φ p) ∧ Module.Flat Z V := by
  have inj : Function.Injective φ := by
    intro p q h
    have he : p • Finsupp.single i₀ (1:P) = q • Finsupp.single i₀ (1:P) :=
      bij.1 (by rw [hg,hg,h])
    have t := DFunLike.congr_fun he i₀
    simpa using t
  let ψ := AlgEquiv.ofBijective φ ⟨inj,sur⟩
  let r : (I →₀ Z) ≃ₗ[ℂ] (I →₀ P) := Finsupp.mapRange.linearEquiv ψ.symm.toLinearEquiv
  let t : (I →₀ Z) →ₗ[Z] V := {
    toFun := fun u => g (r u)
    map_add' := by intros; rw [map_add,map_add]
    map_smul' := by
      intro z u
      have e : r (z • u) = ψ.symm z • r u := by
        ext i
        change ψ.symm (z * u i) = ψ.symm z * ψ.symm (u i)
        rw [map_mul]
      rw [e,hg,RingHom.id_apply]
      exact congrArg (fun x => x • g (r u)) (ψ.apply_symm_apply z) }
  have h : Function.Bijective t := bij.comp r.bijective
  exact ⟨⟨ψ,fun _ => rfl⟩,Module.Flat.of_linearEquiv (LinearEquiv.ofBijective t h).symm⟩

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83
open CriticalFields hiding map_sum

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

def filtration (A : Curr n V) (w : V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | m+1 => Submodule.span ℂ { v | ∃ l : List (ℕ × lieN n),
      (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧ v = word A w l }

variable (A : Curr n V) (w : V)

theorem filmono : Monotone (filtration A w) := by
  intro i j h
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      apply Submodule.span_mono
      rintro v ⟨l,hp,hk,rfl⟩
      exact ⟨l,hp,by omega,rfl⟩

theorem filpush (i : ℕ) (hi : 1 ≤ i) (x : lieN n) (k : ℕ) (v : V)
    (h : v ∈ filtration A w k) : A (-(i:ℤ)) x v ∈ filtration A w (k+1) := by
  cases k with
  | zero =>
    have e : v = 0 := h
    rw [e,map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    rw [filtration] at h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hp,hk,rfl⟩ := hv
      rw [filtration]
      refine Submodule.subset_span ⟨(i,x)::l,?_,by simp [hk],rfl⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|t
      · exact hi
      exact hp _ t
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ hs => rw [map_smul]; exact Submodule.smul_mem _ _ hs

theorem exhaustive (g : generates (ops A) w) : ∀ v : V, ∃ k, v ∈ filtration A w k := by
  apply g
  · refine ⟨1,?_⟩
    rw [filtration]
    exact Submodule.subset_span ⟨[],by simp,by simp,rfl⟩
  · exact ⟨0,Submodule.zero_mem _⟩
  · rintro u v ⟨k,hk⟩ ⟨j,hj⟩
    exact ⟨max k j,Submodule.add_mem _ (filmono A w (le_max_left k j) hk)
      (filmono A w (le_max_right k j) hj)⟩
  · rintro c v ⟨k,hk⟩
    exact ⟨k,Submodule.smul_mem _ _ hk⟩
  · rintro x v ⟨k,hk⟩
    exact ⟨k+1,filpush A w 1 le_rfl x k v hk⟩

theorem space_le (d k : ℕ) : space A w d k ≤ filtration A w (k+1) := by
  rw [filtration]
  apply Submodule.span_mono
  rintro v ⟨l,h,_,hl,rfl⟩
  exact ⟨l,h,hl,rfl⟩

theorem translation (T : Module.End ℂ V) (D : SystemData (ops A) w T)
    (k : ℕ) (v : V) (hv : v ∈ filtration A w k) : T v ∈ filtration A w k := by
  cases k with
  | zero => rw [show v = 0 from hv,map_zero]; exact Submodule.zero_mem _
  | succ k =>
    rw [filtration] at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨l,hp,hk,rfl⟩ := h
      exact filmono A w (Nat.succ_le_succ hk) (space_le A w _ _ (trans_word A w T D l hp))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ hs => rw [map_smul]; exact Submodule.smul_mem _ _ hs

theorem translated_symbol (hn : 2 ≤ n) (T : Module.End ℂ V) (D : SystemData (ops A) w T)
    (d k : ℕ) :
    (T ^ k) (CriticalPowers.trState (Lax hn A T) w (d+1)) -
      (T ^ k) (CriticalPowers.trState (unitMode hn A (-1)) w (d+1)) ∈ filtration A w (d+1) := by
  induction k with
  | zero =>
    simpa using space_le A w _ _ (trace_bounds A w T D hn d).2
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← map_sub]
    exact translation A w T D _ _ ih

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83
open CriticalFields hiding map_sum

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable {P : Type} [CommRing P] [Algebra ℂ P]
variable (A : Curr n V) (w : V) (B : P → V → V)

/-- An invariant symbol in each degree can be removed by a polynomial
    in the translated trace operators. -/
def invariants : Prop :=
  ∀ (k : ℕ) (v : V), v ∈ filtration A w (k+1) →
    (∀ x, A 0 x v ∈ filtration A w k) →
    (∀ x, A 1 x v ∈ filtration A w k) →
    ∃ p, v - B p w ∈ filtration A w k

/-- A family over the graded trace algebra, with lower-degree errors allowed
    in generation and detection of linear relations. -/
def symbols : Prop :=
  ∃ (I : Type) (_ : I) (f : (I →₀ P) →+ V) (E : ℕ → Set (I →₀ P)),
    (∀ p u, f (p • u) = B p (f u)) ∧
    (∀ u ∈ E 0, u = 0) ∧ (∀ u, ∃ k, u ∈ E k) ∧
    (∀ k u, u ∈ E (k+1) → f u ∈ filtration A w k → u ∈ E k) ∧
    (∀ k v, v ∈ filtration A w (k+1) → ∃ u, v - f u ∈ filtration A w k)

theorem of_symbols {Z : Type} [CommRing Z] [Algebra ℂ Z] [Module Z V]
    (φ : P →ₐ[ℂ] Z) (g : generates (ops A) w)
    (sep : Function.Injective (fun z : Z => z • w))
    (sing : ∀ z : Z, highest (ops A) (z • w))
    (hi : invariants A w (fun p v => φ p • v))
    (hs : symbols A w (fun p v => φ p • v)) :
    (∃ ψ : P ≃ₐ[ℂ] Z, ∀ p, ψ p = φ p) ∧ Module.Flat Z V := by
  let F : ℕ → Set V := fun i => filtration A w i
  have f0 : ∀ v ∈ F 0, v = 0 := fun _ h => h
  have hz : ∀ k, (0:V) ∈ F k := fun _ => Submodule.zero_mem _
  have ex : ∀ v, ∃ k, v ∈ F k := exhaustive A w g
  have sur : Function.Surjective φ := by
    apply lift_invariants F w φ f0 ex _ sep
    intro k z hk
    apply hi k _ hk
    · intro x
      rw [show A 0 x (z • w) = 0 from sing z x 0 le_rfl]; exact hz k
    intro x
    rw [show A 1 x (z • w) = 0 from sing z x 1 (by decide)]; exact hz k
  obtain ⟨I,i,f,E,hf,e0,ex',hr,hg⟩ := hs
  exact recover i φ f hf (lift_bijective f E F e0 f0 ex' ex hz hr hg) sur

theorem center_of_symbols {R : Type} [Ring R] [Algebra ℂ R] [Module R V]
    [IsScalarTower ℂ R V] [SMulCommClass R ℂ V]
    (Z : Subalgebra ℂ (Module.End R V))
    (hcomm : ∀ f g : Z, f*g = g*f)
    (φ : P →ₐ[ℂ] Z) (g : generates (ops A) w)
    (sep : Function.Injective (fun z : Z => z.val w))
    (sing : ∀ z : Z, highest (ops A) (z.val w))
    (hi : invariants A w (fun p v => (φ p).val v))
    (hs : symbols A w (fun p v => (φ p).val v)) :
    (∃ ψ : P ≃ₐ[ℂ] Z, ∀ p, ψ p = φ p) ∧
    (∃ (cZ : CommRing Z) (mZV : @Module Z V cZ.toSemiring _),
    (∀ (z : Z) (v : V), @HSMul.hSMul Z V V (@instHSMul Z V mZV.toSMul) z v = z.1 v) ∧
    @Module.Flat Z V cZ.toCommSemiring _ mZV) := by
  let cZ : CommRing Z := { (inferInstance : Ring Z) with mul_comm := hcomm }
  let mZV : Module Z V := Module.compHom V Z.val.toRingHom
  obtain ⟨iso,flat⟩ := of_symbols A w φ g sep sing hi hs
  exact ⟨iso,⟨cZ,mZV,fun _ _ => rfl,flat⟩⟩

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83
open CriticalFields hiding map_sum

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (A : Curr n V) (w : V)
variable (H : affine A) (hw : highest (ops A) w)

theorem word_fil (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) :
    word A w l ∈ filtration A w (l.length + 1) := space_le A w _ _ (word_mem A w l hp)

include H hw in
theorem bounded (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) (i : ℤ) (hi : 0 ≤ i) (x : lieN n) :
    A i x (word A w l) ∈ filtration A w (l.length + 1) := by
  induction l generalizing i x with
  | nil =>
    change A i x w ∈ _
    rw [show A i x w = 0 from hw _ _ hi]
    exact Submodule.zero_mem _
  | cons p l ih =>
    obtain ⟨r,y⟩ := p
    have hr : 1 ≤ r := hp _ List.mem_cons_self
    have hl : ∀ p ∈ l, 1 ≤ p.1 := fun _ hm => hp _ (List.mem_cons_of_mem _ hm)
    change A i x (A (-(r:ℤ)) y (word A w l)) ∈ filtration A w (l.length+1+1)
    rw [H.eqn A]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact filpush A w r hr y _ _ (ih hl _ hi _)
      by_cases h : 0 ≤ i + -(r:ℤ)
      · exact filmono A w (Nat.le_succ _) (ih hl _ h _)
      rw [show i + -(r:ℤ) = -(((r:ℤ)-i).toNat:ℤ) by omega]
      exact filpush A w _ (by omega) _ _ _ (word_fil A w _ hl)
    exact Submodule.smul_mem _ _ (filmono A w (Nat.le_succ _) (word_fil A w _ hl))

include H hw in
theorem pos_stable (k : ℕ) (v : V) (h : v ∈ filtration A w k)
    (i : ℤ) (hi : 0 ≤ i) (x : lieN n) : A i x v ∈ filtration A w k := by
  cases k with
  | zero => rw [show v = 0 from h,map_zero]; exact Submodule.zero_mem _
  | succ k =>
    rw [filtration] at h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hp,hk,rfl⟩ := hv
      exact filmono A w (Nat.succ_le_succ hk) (bounded A w H hw l hp i hi x)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ hs => rw [map_smul]; exact Submodule.smul_mem _ _ hs

/-- Replace one negative mode by the shifted bracket whenever it stays negative. -/
def jet (i : ℕ) (x : lieN n) : List (ℕ × lieN n) → V
  | [] => 0
  | (r,y)::l => A (-(r:ℤ)) y (jet i x l) +
      if i < r then A (-((r-i:ℕ):ℤ)) ⁅x,y⁆ (word A w l) else 0

include H hw in
theorem jet_symbol (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) (i : ℕ) (x : lieN n) :
    A i x (word A w l) - jet A w i x l ∈ filtration A w l.length := by
  induction l with
  | nil =>
    change A i x w - 0 ∈ _
    rw [show A (i:ℤ) x w = 0 from hw _ _ (by omega),sub_zero]
    exact Submodule.zero_mem _
  | cons p l ih =>
    obtain ⟨r,y⟩ := p
    have hr : 1 ≤ r := hp _ List.mem_cons_self
    have hl : ∀ p ∈ l, 1 ≤ p.1 := fun _ hm => hp _ (List.mem_cons_of_mem _ hm)
    change A (i:ℤ) x (A (-(r:ℤ)) y (word A w l)) - jet A w i x ((r,y)::l) ∈
      filtration A w (l.length+1)
    rw [jet,H.eqn A,add_sub_right_comm,add_sub_add_comm,← map_sub]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact filpush A w r hr y _ _ (ih hl)
      split
      · rename_i h
        rw [show (i:ℤ)+ -(r:ℤ) = -((r-i:ℕ):ℤ) by omega,sub_self]
        exact Submodule.zero_mem _
      rw [sub_zero]
      exact bounded A w H hw _ hl _ (by omega) _
    exact Submodule.smul_mem _ _ (word_fil A w l hl)

include H in
theorem permute_symbol (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (x y : lieN n)
    (k : ℕ) (v : V) (h : v ∈ filtration A w k) :
    A (-(r:ℤ)) x (A (-(s:ℤ)) y v) - A (-(s:ℤ)) y (A (-(r:ℤ)) x v) ∈
      filtration A w (k+1) := by
  rw [H.eqn A,ite_eq_right (by omega : -(r:ℤ)+ -(s:ℤ) ≠ 0),
    zero_smul,add_zero,add_sub_cancel_left,show -(r:ℤ)+ -(s:ℤ) = -((r+s:ℕ):ℤ) by omega]
  exact filpush A w _ (by omega) _ _ _ h

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83
open CriticalFields hiding map_sum

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (hn : 2 ≤ n) (A : Curr n V) (w : V)
variable (H : affine A) (hw : highest (ops A) w)

theorem constants (v : V) (hv : v ∈ filtration A w 1) : ∃ c : ℂ, v = c • w := by
  rw [filtration] at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,_,hl,rfl⟩ := h
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨1,(one_smul ℂ w).symm⟩
  | zero => exact ⟨0,(zero_smul ℂ w).symm⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨c,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨c+b,(add_smul c b w).symm⟩
  | smul d _ _ hc =>
    obtain ⟨c,rfl⟩ := hc
    exact ⟨d*c,(smul_smul d c w)⟩

def cas : Module.End ℂ V := ∑ a, ∑ b, A 0 (E hn b a) * A 0 (E hn a b)

include hw in
theorem cas_vac : cas hn A w = 0 := by
  have h (x : lieN n) : A 0 x w = 0 := hw x _ le_rfl
  simp only [cas,LinearMap.sum_apply,mul_apply_eq_comp,h,map_zero,Finset.sum_const_zero]

include H hw in
theorem cas_single (r : ℕ) (hr : 1 ≤ r) (x : lieN n) :
    cas hn A (A (-(r:ℤ)) x w) = ((n:ℂ)+(n:ℂ)) • A (-(r:ℤ)) x w := by
  have t (x y : lieN n) :
      A 0 y (A (-(r:ℤ)) x w) = -(A (-(r:ℤ)) ⁅x,y⁆ w) := by
    rw [H.eqn A,show A 0 y w = 0 from hw _ _ le_rfl,map_zero,zero_add,zero_add,
      ite_eq_right (by omega : -(r:ℤ) ≠ 0),zero_smul,add_zero,← lie_skew y x, map_neg,
      LinearMap.neg_apply]
  have e : A (-(r:ℤ)) (∑ a, ∑ b, ⁅⁅x,E hn a b⁆,E hn b a⁆) w =
      ((n:ℂ)+(n:ℂ)) • A (-(r:ℤ)) x w := by
    rw [adjoint_norm hn,map_smul,LinearMap.smul_apply]
  rw [← e]
  simp only [cas,LinearMap.sum_apply,mul_apply_eq_comp,t,map_neg,neg_neg,map_sum]

include H hw in
theorem cas_fil (v : V) (hv : v ∈ filtration A w 2) :
    ((n:ℂ)+(n:ℂ)) • v - cas hn A v ∈ filtration A w 1 := by
  rw [filtration] at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨l,hp,hk,rfl⟩ := h
    cases l with
    | nil =>
      change ((n:ℂ)+(n:ℂ)) • w - cas hn A w ∈ _
      rw [cas_vac hn A w hw,sub_zero]
      exact Submodule.smul_mem _ _ (space_le A w _ _ (vac_space A w))
    | cons p l =>
      have e : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hk; omega)
      subst l
      change ((n:ℂ)+(n:ℂ)) • A (-(p.1:ℤ)) p.2 w - cas hn A (A (-(p.1:ℤ)) p.2 w) ∈ _
      rw [cas_single hn A w H hw _ (hp _ List.mem_cons_self),sub_self]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hu hv =>
    rw [smul_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul,smul_comm _ c,← smul_sub]
    exact Submodule.smul_mem _ _ hu

include hn H hw in
theorem no_linear (v : V) (hv : v ∈ filtration A w 2)
    (h : ∀ x, A 0 x v ∈ filtration A w 1) : v ∈ filtration A w 1 := by
  have h0 (x y : lieN n) : A 0 x (A 0 y v) = 0 := by
    obtain ⟨c,ec⟩ := constants A w _ (h y)
    rw [ec,map_smul,show A 0 x w = 0 from hw _ _ le_rfl,smul_zero]
  have hc : cas hn A v = 0 := by
    simp only [cas,LinearMap.sum_apply,mul_apply_eq_comp,h0,Finset.sum_const_zero]
  have h' := cas_fil hn A w H hw v hv
  rw [hc,sub_zero] at h'
  have c : (n:ℂ)+(n:ℂ) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hx := (filtration A w 1).smul_mem ((n:ℂ)+(n:ℂ))⁻¹ h'
  rwa [inv_smul_smul₀ c] at hx

def high_invariants {P : Type} (B : P → V → V) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (v : V), v ∈ filtration A w (k+1) →
    (∀ x, A 0 x v ∈ filtration A w k) →
    (∀ x, A 1 x v ∈ filtration A w k) →
    ∃ p, v - B p w ∈ filtration A w k

include hn H hw in
theorem extend {R P : Type} [Ring R] [Algebra ℂ R] [Module R V] [IsScalarTower ℂ R V]
    [SMulCommClass R ℂ V] [CommRing P] [Algebra ℂ P] (φ : P →ₐ[ℂ] Module.End R V)
    (high : high_invariants A w (fun p v => φ p v)) :
    invariants A w (fun p v => φ p v) := by
  intro k v hv h0 h1
  by_cases h : 2 ≤ k
  · exact high k h v hv h0 h1
  have hv' : v ∈ filtration A w 1 := by
    cases k with
    | zero => exact hv
    | succ m =>
      have e : m = 0 := by omega
      subst m
      exact no_linear hn A w H hw v hv h0
  obtain ⟨c,rfl⟩ := constants A w _ hv'
  refine ⟨algebraMap ℂ P c,?_⟩
  dsimp only
  rw [AlgHom.commutes]
  change c • w - c • w ∈ _
  rw [sub_self]
  exact Submodule.zero_mem _

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83 CriticalPowers
open CriticalFields hiding map_sum

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
variable (A : Curr n V) (w : V)

theorem act_word (k : ℕ) (v : V) (h : v ∈ filtration A w k)
    (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) :
    word A v l ∈ filtration A w (k + l.length) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact filpush A w p.1 (hp _ List.mem_cons_self) p.2 _ _
      (ih (fun _ hm => hp _ (List.mem_cons_of_mem _ hm)))

theorem commute_word (F : Module.End ℂ V) (hc : ∀ x, preserves (ops A x) F)
    (l : List (ℕ × lieN n)) : F (word A w l) = word A (F w) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change F (ops A p.2 (-(p.1:ℤ)) (word A w l)) = _
    rw [hc _ _ _,ih]
    rfl

theorem degree_end (F : Module.End ℂ V) (hc : ∀ x, preserves (ops A x) F)
    (d : ℕ) (hd : F w ∈ filtration A w (d+1)) (k : ℕ) (u : V) (hu : u ∈ filtration A w k) :
    F u ∈ filtration A w (d+k) := by
  cases k with
  | zero => rw [show u = 0 from hu,map_zero]; exact Submodule.zero_mem _
  | succ k =>
    rw [filtration] at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hp,hk,rfl⟩ := hv
      rw [commute_word A w F hc]
      exact filmono A w (by omega : d+1+l.length ≤ d+(k+1)) (act_word A w _ _ hd l hp)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ hs => rw [map_smul]; exact Submodule.smul_mem _ _ hs

theorem main_term (F : Module.End ℂ V) (hc : ∀ x, preserves (ops A x) F)
    (d : ℕ) (v : V) (hd : F w - v ∈ filtration A w d)
    (l : List (ℕ × lieN n)) (hp : ∀ p ∈ l, 1 ≤ p.1) :
    F (word A w l) - word A v l ∈ filtration A w (d + l.length) := by
  have e : word A (F w - v) l = word A (F w) l - word A v l := by
    clear hp
    induction l with
    | nil => rfl
    | cons p l ih =>
      change A (-(p.1:ℤ)) p.2 (word A (F w - v) l) = _
      rw [ih,map_sub]
      rfl
  rw [commute_word A w F hc,← e]
  exact act_word A w d _ hd l hp

theorem jet_product (hn : 2 ≤ n) (T : Module.End ℂ V) (D : SystemData (ops A) w T)
    (F : Module.End ℂ V) (hc : ∀ x, preserves (ops A x) F) (d k : ℕ)
    (hd : F w = (T ^ k) (trState (Lax hn A T) w (d+1))) :
    (∀ (j : ℕ) (u : V), u ∈ filtration A w j → F u ∈ filtration A w (d+1+j)) ∧
    ∀ l : List (ℕ × lieN n), (∀ p ∈ l, 1 ≤ p.1) →
      F (word A w l) - word A ((T ^ k) (trState (unitMode hn A (-1)) w (d+1))) l ∈
        filtration A w (d+1+l.length) := by
  constructor
  · apply degree_end A w F hc
    rw [hd]
    clear hd
    induction k with
    | zero => simpa using space_le A w _ _ (trace_bounds A w T D hn d).1
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact translation A w T D _ _ ih
  apply main_term A w F hc
  rw [hd]
  exact translated_symbol A w hn T D d k

end CriticalSymbols
end

noncomputable section
namespace CriticalSymbols
open Critical83 CriticalPowers
open CriticalFields hiding map_sum

theorem scale_one {W : Type} [AddCommGroup W] [Module ℂ W]
    (x y : W) (F : Submodule ℂ W) (h : x - y ∈ F) :
    ∃ c : ℂ, c ≠ 0 ∧ x - c • y ∈ F := by
  exact ⟨1,one_ne_zero,by rw [one_smul]; exact h⟩

def remaining : Prop :=
∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
∀ (A : Curr n V) (T : Module.End ℂ V),
  (∀ i x v, A i x v = mode i x • v) →
  affine A → SystemData (ops A) vac T →
  ∀ φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ →ₐ[ℂ] Module.End U V,
    (∀ (i : Fin (n-1)) (k : ℕ),
      φ (MvPolynomial.X (i,k)) vac = (T ^ k) (trState (Lax hn2 A T) vac (i.val+2))) →
    high_invariants A vac (fun p v => φ p v) ∧ symbols A vac (fun p v => φ p v)

set_option maxHeartbeats 7200000 in
theorem from_graded (cert : remaining) : (∀ (n : ℕ) (hn2 : 2 ≤ n),
let g := LieAlgebra.SpecialLinear.sl (Fin n) ℂ
let FA := FreeAlgebra ℂ (ℤ × g)
let ιF : ℤ × g → FA := FreeAlgebra.ι ℂ
let rel : FA → FA → Prop := fun a b =>
  (∃ (r s : ℤ) (x y : g),
    a = ιF (r, x) * ιF (s, y) - ιF (s, y) * ιF (r, x) ∧
    b = ιF (r + s, ⁅x, y⁆) + (if r + s = 0 then (-(n : ℂ) * Matrix.trace (x.1 * y.1) * (r : ℂ)) else 0) • (1 : FA)) ∨
  (∃ (r : ℤ) (x y : g), a = ιF (r, x + y) ∧ b = ιF (r, x) + ιF (r, y)) ∨
  (∃ (r : ℤ) (c : ℂ) (x : g), a = ιF (r, c • x) ∧ b = c • ιF (r, x))
let U := RingQuot rel
let πU : FA →ₐ[ℂ] U := RingQuot.mkAlgHom ℂ rel
let mode : ℤ → g → U := fun r x => πU (ιF (r, x))
let Iplus : Submodule U U := Submodule.span U { u : U | ∃ (r : ℕ) (x : g), u = mode (r : ℤ) x }
let V := U ⧸ Iplus
let vac : V := Submodule.Quotient.mk (1 : U)
let Zset : Set V := { v : V | ∀ (r : ℕ) (x : g), mode (r : ℤ) x • v = 0 }
let weightSub : ℕ → Submodule ℂ V := fun d =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ (l.map Prod.fst).sum = d ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let pbwFil : ℕ → Submodule ℂ V := fun m =>
  Submodule.span ℂ { v : V | ∃ (l : List (ℕ × g)),
    (∀ p ∈ l, 1 ≤ p.1) ∧ l.length ≤ m ∧
    v = l.foldr (fun p acc => mode (-(p.1 : ℤ)) p.2 • acc) vac }
let E0 : Fin n → Fin n → g := fun a b =>
  ⟨Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ)),
   by
     change Matrix.trace (Matrix.single a b (1 : ℂ) - ((if a = b then ((n : ℂ)⁻¹) else 0) • (1 : Matrix (Fin n) (Fin n) ℂ))) = 0
     simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
     by_cases h : a = b
     · subst h
       have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
       simp [Matrix.trace_single_eq_same, inv_mul_cancel₀ hn]
     · simp [h]⟩
let chevalley : ℕ → V := fun d =>
  Finset.sum Finset.univ (fun α : Fin d → Fin n =>
    (List.ofFn (fun j : Fin d => E0 (α j) (α ⟨(j.1 + 1) % d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.2) (le_refl _))⟩))).foldr
      (fun x acc => mode (-1) x • acc) vac)
∃ (Z : Subalgebra ℂ (Module.End U V)) (T : Module.End ℂ V) (S : Fin (n - 1) → Z),
  (∀ f : Module.End U V, f ∈ Z ↔ f vac ∈ Zset) ∧
  (∀ f g₁ : Z, f * g₁ = g₁ * f) ∧
  (T vac = 0 ∧ ∀ (r : ℤ) (x : g) (v : V), T (mode r x • v) = (-(r : ℂ)) • (mode (r - 1) x • v) + mode r x • (T v)) ∧
  (∀ f : Z, ∃ Tf : Z, Tf.1 vac = T (f.1 vac)) ∧
  (∀ i : Fin (n - 1), (S i).1 vac ∈ weightSub (i.1 + 2) ∧ (S i).1 vac ∈ pbwFil (i.1 + 2)) ∧
  (∃ (Φ : MvPolynomial (Fin (n - 1) × ℕ) ℂ ≃ₐ[ℂ] Z),
    ∀ (i : Fin (n - 1)) (k : ℕ), (Φ (MvPolynomial.X (i, k))).1 vac = (T ^ k) ((S i).1 vac)) ∧
  (∀ i : Fin (n - 1), ∃ c : ℂ, c ≠ 0 ∧ (S i).1 vac - c • chevalley (i.1 + 2) ∈ pbwFil (i.1 + 1)) ∧
  (∃ (cZ : CommRing Z) (mZV : @Module Z V cZ.toSemiring _),
    (∀ (z : Z) (v : V), @HSMul.hSMul Z V V (@instHSMul Z V mZV.toSMul) z v = z.1 v) ∧
    @Module.Flat Z V cZ.toCommSemiring _ mZV)) := by
  classical
  intro n hn2 g FA ιF rel U πU mode Iplus V vac Zset weightSub pbwFil E0 chevalley
  obtain ⟨Z,T,S,hZ,comm,ht,hd,hw,⟨φ,hφ,_⟩,hs,_,heval,⟨A,act,H,D,eq⟩⟩ :=
    critical_generators n hn2
  have sep : Function.Injective (fun z : Z => z.val vac) := by
    intro f z hz
    exact (heval _ ((hZ z.val).mp z.property)).unique hz rfl
  have sing (z : Z) : highest (ops A) (z.val vac) := by
    intro x i hi
    change A i x (z.val vac) = 0
    rw [act,← map_smul]
    have hz : mode i x • vac = 0 := (act _ _ _).symm.trans (D.vac _ _ hi)
    rw [hz,map_zero]
  have he (i : Fin (n-1)) (k : ℕ) :
      (Z.val.comp φ) (MvPolynomial.X (i,k)) vac =
        (T ^ k) (trState (Lax hn2 A T) vac (i.val+2)) := by
    rw [← eq,← hφ]
    rfl
  obtain ⟨hi,hl⟩ := cert n hn2 A T act H D (Z.val.comp φ) he
  have hlow := extend hn2 A vac H D.vac (Z.val.comp φ) hi
  obtain ⟨⟨ψ,hψ⟩,flat⟩ := center_of_symbols A vac Z comm φ D.span sep sing hlow hl
  refine ⟨Z,T,S,hZ,comm,ht,hd,hw,⟨ψ,?_⟩,?_,flat⟩
  · intro i k
    rw [hψ]
    exact hφ i k
  · intro i
    exact scale_one ((S i).val vac) (chevalley (i.val+2)) (pbwFil (i.val+1)) (hs i)

end CriticalSymbols
end
