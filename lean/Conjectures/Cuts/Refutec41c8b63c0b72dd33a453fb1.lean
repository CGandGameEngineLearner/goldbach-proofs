import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/- A counterexample from the rank-one unitary group. A common polynomial
   denominator bounds the order of a pole at zero uniformly in the group
   argument. The diagonal elements below violate that bound. -/
noncomputable section
namespace UL
variable {K : Type} [Field K]
abbrev Gtwo (K : Type) [Field K] := Matrix.GeneralLinearGroup (Fin 2) K
abbrev integral (U : Subgroup (Gtwo K)) (O : Subring K) : Subgroup U :=
  ((Matrix.GeneralLinearGroup.map O.subtype).range).comap U.subtype
abbrev ek (U : Subgroup (Gtwo K)) (g : U) (i j : Fin 2) : K := g.val.val i j
abbrev unip (U : Subgroup (Gtwo K)) (g : U) : Prop :=
  ek U g 0 0 = 1 ∧ ek U g 1 0 = 0 ∧ ek U g 1 1 = 1
def smallN (U : Subgroup (Gtwo K)) : Subgroup U :=
  let P : Subgroup U := Subgroup.closure {g : U | ∀ i : Fin 2, 0 < i.val → ek U g i 0 = 0}
  Subgroup.closure {g : U | g ∈ P ∧ (∀ i : Fin 2, ek U g i i = 1) ∧
    (∀ i j : Fin 0, i ≠ j → ek U g ⟨i.1+1,by omega⟩ ⟨j.1+1,by omega⟩ = 0)}
end UL
end
noncomputable section
namespace UL
variable {K : Type} [Field K] {U : Subgroup (Gtwo K)}
def lower (U : Subgroup (Gtwo K)) (O : Subring K) (z : U) (a : Kˣ) : Prop :=
  ∃ h ∈ integral U O, ∀ j, ek U h 1 j = (a:K) * ek U z 1 j

theorem bottom (v w : U) (i j : Fin 2) :
    ek U (v*w) i j = ek U v i 0 * ek U w 0 j + ek U v i 1 * ek U w 1 j := by
  change (v.val.val * w.val.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem rightShift (O : Subring K) (z h : U) (hk : h ∈ integral U O) (a : Kˣ) :
    lower U O z a → lower U O (z*h) a := by
  rintro ⟨b,hb,eq⟩
  refine ⟨b*h,(integral U O).mul_mem hb hk,fun j => ?_⟩
  rw [bottom, bottom, eq, eq]
  ring

theorem ratio (O : Subring K) (z : U) (a b : Kˣ)
    (ha : lower U O z a) (hb : lower U O z b) : ((a*b⁻¹ : Kˣ) : K) ∈ O := by
  obtain ⟨r,hr,er⟩ := ha
  obtain ⟨s,hs,es⟩ := hb
  have h : ek U (r*s⁻¹) 1 1 ∈ O := by
    have h' := (integral U O).mul_mem hr ((integral U O).inv_mem hs)
    obtain ⟨g,hg⟩ := h'
    change (Matrix.GeneralLinearGroup.map O.subtype) g = (r*s⁻¹).val at hg
    unfold ek
    rw [← hg, Matrix.GeneralLinearGroup.map_apply]
    exact (g.val 1 1).property
  have e : ek U (s*s⁻¹) 1 1 = 1 := by
    rw [mul_inv_cancel]
    exact Matrix.one_apply_eq _
  rw [bottom, es, es] at e
  rw [bottom, er, er] at h
  convert h using 1
  rw [Units.val_mul, Units.val_inv_eq_inv_val]
  calc
    _ = (a:K)* (b:K)⁻¹ * ((b:K) * ek U z 1 0 * ek U s⁻¹ 0 1 +
        (b:K) * ek U z 1 1 * ek U s⁻¹ 1 1) := by rw [e, mul_one]
    _ = _ := by field_simp

variable (O : Subring K) (D : Kˣ → ℝ)
open Classical in
def loc (U : Subgroup (Gtwo K)) (z : ℂ) (g : U) : ℂ :=
  if h : ∃ a, lower U O g a then (D (Classical.choose h) : ℂ) ^ (z + 1/2) else 0

variable (hp : ∀ a, 0 < D a) (hm : ∀ a b, D (a*b) = D a * D b)
    (hi : ∀ a : Kˣ, (a:K) ∈ O → ((a⁻¹ : Kˣ):K) ∈ O → D a = 1)

include hm hi in
theorem value {a : Kˣ} (g : U) (s : ℂ) (h : lower U O g a) :
    loc O D U s g = (D a : ℂ) ^ (s + 1/2) := by
  have hex : ∃ b, lower U O g b := ⟨a,h⟩
  let b := Classical.choose hex
  have hb : lower U O g b := Classical.choose_spec hex
  have hr : D (b*a⁻¹) = 1 := hi _ (ratio O g b a hb h) (by
    rw [mul_inv_rev,inv_inv]; exact ratio O g a b h hb)
  have e : D b = D a := by
    calc
      D b = D (b*a⁻¹*a) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [hm, hr, one_mul]
  rw [loc, dite_eq_left hex]
  change (D b : ℂ) ^ _ = _
  rw [e]

include hm hi in
theorem invariant (g b : U) (s : ℂ) (h : b ∈ integral U O) :
    loc O D U s (g*b) = loc O D U s g := by
  by_cases h1 : ∃ a, lower U O g a
  · obtain ⟨a,ha⟩ := h1
    rw [value O D hm hi _ _ (rightShift O g b h a ha), value O D hm hi _ _ ha]
  have h2 : ¬ ∃ a, lower U O (g*b) a := by
    rintro ⟨a,ha⟩
    apply h1
    exact ⟨a, by simpa only [mul_inv_cancel_right] using (rightShift O (g*b) b⁻¹ ((integral U O).inv_mem h) a ha)⟩
  rw [loc, loc, dite_eq_right h2, dite_eq_right h1]

include hm hi in
theorem fixed (g : U) (s : ℂ) (h : g ∈ integral U O) : loc O D U s g = 1 := by
  have h1 : lower U O g 1 := ⟨g,h,fun i => by simp⟩
  rw [value O D hm hi _ _ h1, hi 1 (by simp) (by simp)]
  simp

include hp in
theorem sign (g : U) (s : ℂ) :
    loc O D U s g = 0 ∨ ∃ t : ℝ, 0 < t ∧ loc O D U s g = (t:ℂ) ^ (s+1/2) := by
  unfold loc
  split
  · exact Or.inr ⟨_,hp _,rfl⟩
  · exact Or.inl rfl

include hp hm hi in
theorem scale (g z : U) (s : ℂ) (a : Kˣ)
    (h : ∀ i, ek U g 1 i = (a:K)⁻¹ * ek U z 1 i) :
    loc O D U s g = (D a:ℂ) ^ (s+1/2) * loc O D U s z := by
  by_cases h1 : ∃ t, lower U O z t
  · obtain ⟨t,ht⟩ := h1
    have hg : lower U O g (a*t) := by
      obtain ⟨b,hb,eb⟩ := ht
      refine ⟨b,hb,fun i => ?_⟩
      rw [eb,h,Units.val_mul]
      field_simp
    rw [value O D hm hi _ _ hg, value O D hm hi _ _ ht, hm, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hp _).le (hp _).le]
  have h2 : ¬ ∃ t, lower U O g t := by
    rintro ⟨t,b,hb,eb⟩
    apply h1
    refine ⟨t*a⁻¹,b,hb,fun i => ?_⟩
    rw [eb,h,Units.val_mul,Units.val_inv_eq_inv_val, mul_assoc]
  rw [loc, loc, dite_eq_right h2, dite_eq_right h1, mul_zero]
end UL
end
noncomputable section
namespace UL
variable {K : Type} [Field K] {U : Subgroup (Gtwo K)}
def anti (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of (fun i j => if i.val+j.val=1 then 1 else 0)
theorem anti_sq (K : Type) [CommRing K] : anti K * anti K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,anti]

theorem swap_mem (O : Subring K) (w : U) (hw : w.val.val = anti K) : w ∈ integral U O := by
  let r : Matrix.GeneralLinearGroup (Fin 2) O := ⟨anti O, anti O, anti_sq O, anti_sq O⟩
  refine ⟨r, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  change O.subtype (anti O i j) = w.val.val i j
  rw [hw]
  simp [anti, apply_ite O.subtype]

theorem swap_entry (w g : U) (hw : w.val.val = anti K) (a : Kˣ)
    (hg : g.val.val = !![(a:K),0;0,(a:K)⁻¹]) (i : Fin 2) :
    ek U (w*g) 1 i = ((a⁻¹:Kˣ):K)⁻¹ * ek U w 1 i := by
  rw [bottom]
  unfold ek
  rw [hw,hg, Units.val_inv_eq_inv_val,inv_inv]
  fin_cases i <;> simp [anti]

theorem toScale (m u g : U) (a : K)
    (hm : ek U m 1 0 = 0) (hm' : ek U m 1 1 = a⁻¹)
    (h : unip U u) (i : Fin 2) :
    ek U (m*u*g) 1 i = a⁻¹ * ek U g 1 i := by
  rw [mul_assoc,bottom,hm,hm',zero_mul,zero_add,bottom,h.2.1,h.2.2]
  simp

theorem rep {G : Type} [Group G] (M : Subgroup G) :
    (Quotient.out (QuotientGroup.mk (1:G) : G ⧸ M)) ∈ M := by
  have t := Quotient.out_eq (QuotientGroup.mk (1:G) : G ⧸ M)
  have h := QuotientGroup.eq.mp t.symm
  simpa using h
end UL
end
noncomputable section
namespace UL
variable {K : Type} [Field K] {U : Subgroup (Gtwo K)}
theorem at_origin (O : Subring K) (D : Kˣ → ℝ)
    (hp : ∀ a, 0 < D a) (hm : ∀ a b, D (a*b) = D a * D b)
    (hi : ∀ a : Kˣ, (a:K) ∈ O → ((a⁻¹ : Kˣ):K) ∈ O → D a = 1)
    (w g : U) (hw : w.val.val = anti K) (a : Kˣ)
    (hg : g.val.val = !![(a:K),0;0,(a:K)⁻¹]) (s : ℂ)
    (N Kf : Subgroup U) (hKf : Kf ≤ integral U O) :
    let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
    loc O D U s (w * (Quotient.out (QuotientGroup.mk (1:N) : N ⧸ Ng)).val * g) =
      (D (a⁻¹) : ℂ) ^ (s+1/2) := by
  intro Ng
  let u := Quotient.out (QuotientGroup.mk (1:N) : N ⧸ Ng)
  have hu : u ∈ Ng := rep Ng
  obtain ⟨b,hb,eq⟩ := hu
  change g * b * g⁻¹ = u.val at eq
  change loc O D U s (w * u.val * g) = _
  have hx : w * u.val * g = w * g * b := by rw [← eq]; group
  rw [hx, invariant O D hm hi _ _ _ (hKf hb), scale O D hp hm hi _ _ _ _ (swap_entry w g hw a hg),
    fixed O D hm hi _ _ (swap_mem O w hw),mul_one]
end UL
end

noncomputable section
namespace UL

theorem upper {K : Type} [Field K] (U : Subgroup (Gtwo K))
    (g : U) (h : g ∈ smallN U) : unip U g := by
  let B : Subgroup U :=
    { carrier := {a | a.val.val 1 0 = 0}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change a.val.val 1 0 = 0 at ha
        change b.val.val 1 0 = 0 at hb
        change (a.val.val * b.val.val) 1 0 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
      inv_mem' := by
        intro a ha
        change a.val.val 1 0 = 0 at ha
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) a.val.val_inv
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) a.val.val_inv
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha] at h10 h11
        change (a.val⁻¹).val 1 0 = 0
        rw [Matrix.GeneralLinearGroup.coe_inv]
        exact h10.resolve_left (by
          intro hz
          rw [hz, zero_mul] at h11
          exact zero_ne_one h11) }
  have hP : Subgroup.closure {a : U | ∀ i : Fin 2, 0 < i.val → ek U a i 0 = 0} ≤ B := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact ha 1 (by decide)
  let N : Subgroup U :=
    { carrier := {a | a.val.val 0 0 = 1 ∧ a.val.val 1 0 = 0 ∧ a.val.val 1 1 = 1}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ((a.val.val * b.val.val) 0 0 = 1) ∧
          ((a.val.val * b.val.val) 1 0 = 0) ∧ ((a.val.val * b.val.val) 1 1 = 1)
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2,
          hb.1, hb.2.1, hb.2.2]
      inv_mem' := by
        intro a ha
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) a.val.val_inv
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) a.val.val_inv
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) a.val.val_inv
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2] at h10 h00 h11
        change (a.val⁻¹).val 0 0 = 1 ∧ (a.val⁻¹).val 1 0 = 0 ∧ (a.val⁻¹).val 1 1 = 1
        simp only [Matrix.GeneralLinearGroup.coe_inv]
        exact ⟨by simpa [h10] using h00, h10, h11⟩ }
  have hn : smallN U ≤ N := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact ⟨ha.2.1 0, hP ha.1, ha.2.1 1⟩
  exact hn h

theorem swapDiag {F K : Type} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (x : Kˣ) (hx : σ (x:K) = x) :
    let J : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun i j => if i.val + j.val = 1 then 1 else 0
    let U : Subgroup (Gtwo K) :=
      Subgroup.closure {g | (g.val.map σ).transpose * J * g.val = J}
    ∃ w g : U, w.val.val = J ∧ g.val.val = !![(x:K),0;0,(x:K)⁻¹] := by
  let J : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j => if i.val + j.val = 1 then 1 else 0
  let D : Matrix (Fin 2) (Fin 2) K := !![(x:K),0;0,(x:K)⁻¹]
  let D' : Matrix (Fin 2) (Fin 2) K := !![(x:K)⁻¹,0;0,(x:K)]
  have hJJ : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hDD : D * D' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  have hDD' : D' * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, D', Matrix.mul_apply, Fin.sum_univ_two]
  let w : Gtwo K := ⟨J, J, hJJ, hJJ⟩
  let d : Gtwo K := ⟨D, D', hDD, hDD'⟩
  have hw : (w.val.map σ).transpose * J * w.val = J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (d.val.map σ).transpose * J * d.val = J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, D, J, Matrix.mul_apply, Fin.sum_univ_two, hx]
  exact ⟨⟨w, Subgroup.subset_closure hw⟩, ⟨d, Subgroup.subset_closure hd⟩, rfl, rfl⟩

end UL
end

noncomputable section
namespace UL
variable {K : Type} [Field K]

private def ulcU {R : Type} [CommRing R] (y : R) : Matrix.GeneralLinearGroup (Fin 2) R :=
  Units.mk !![1,y;0,1] !![1,-y;0,1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp )
    (by ext i j; fin_cases i <;> fin_cases j <;> simp )

private def ulcD (x : Kˣ) : Gtwo K :=
  Units.mk !![(x:K),0;0,(x:K)⁻¹] !![(x:K)⁻¹,0;0,(x:K)]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Units.ne_zero])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Units.ne_zero])

private theorem ulc_eq (U : Subgroup (Gtwo K)) (z : U) (hz : unip U z) :
    z.val = ulcU (ek U z 0 1) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [unip,ek,ulcU]

private theorem ulc_entry (O : Subring K) (z : Gtwo K)
    (hz : z ∈ (Matrix.GeneralLinearGroup.map O.subtype).range) (i j : Fin 2) : z.val i j ∈ O := by
  obtain ⟨h,hh⟩ := hz
  have he : ((h.val i j : O) : K) = z.val i j := congrArg (fun z : Gtwo K => z.val i j) hh
  rw [← he]
  exact (h.val i j).property

private theorem ulc_mem (O : Subring K) (y : K) :
    ulcU y ∈ (Matrix.GeneralLinearGroup.map O.subtype).range ↔ y ∈ O := by
  constructor
  · intro h
    exact ulc_entry O (ulcU y) h 0 1
  · intro hy
    refine ⟨ulcU (⟨y,hy⟩ : O),?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ulcU,Matrix.GeneralLinearGroup.map]

private theorem ulc_int_iff (U : Subgroup (Gtwo K)) (O : Subring K) (z : U) (hz : unip U z) :
    z ∈ integral U O ↔ ek U z 0 1 ∈ O := by
  change z.val ∈ (Matrix.GeneralLinearGroup.map O.subtype).range ↔ _
  rw [ulc_eq U z hz]
  exact ulc_mem O _

private theorem ulc_conjugate (x : Kˣ) (y : K) :
    (ulcD x)⁻¹ * ulcU y * ulcD x = ulcU (((x:K)⁻¹)^2*y) := by
  apply Units.ext
  change (!![(x:K)⁻¹,0;0,(x:K)] * !![1,y;0,1]) * !![(x:K),0;0,(x:K)⁻¹] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ulcU,Units.ne_zero,pow_two]; ring

private theorem ulc_difference (y z : K) : (ulcU y)⁻¹ * ulcU z = ulcU (z-y) := by
  apply Units.ext
  change !![1,-y;0,1] * !![1,z;0,1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ulcU]; ring

private theorem ulc_conj_iff (U : Subgroup (Gtwo K)) (O : Subring K) (x : Kˣ) (g z : U)
    (hg : g.val = ulcD x) (hz : unip U z) :
    g⁻¹*z*g ∈ integral U O ↔ ((x:K)⁻¹)^2*ek U z 0 1 ∈ O := by
  change g.val⁻¹*z.val*g.val ∈ (Matrix.GeneralLinearGroup.map O.subtype).range ↔ _
  rw [hg,ulc_eq U z hz,ulc_conjugate]
  exact ulc_mem O _

 theorem congruence {K : Type} [Field K] (U : Subgroup (Gtwo K)) (N : Subgroup U) (O : Subring K)
    (hn : ∀ g : U, g ∈ N → unip U g) (x : Kˣ) (hx : (x:K) ∈ O) (g : U)
    (hg : g.val.val = !![(x:K),0;0,(x:K)⁻¹])
    (hf : ∃ B : Finset K, ∀ y ∈ O, ∃ b ∈ B, ∃ c ∈ O, y-b = (x:K)^2*c) :
    let K0 := integral U O
    (∀ z : N, g⁻¹*z.val*g ∈ K0 → z.val ∈ K0) ∧
    (∃ A : Type, ∃ _ : Finite A, ∃ l : ↥(K0.comap N.subtype) → A,
      ∀ a b, l a = l b → g⁻¹*(a.val.val⁻¹*b.val.val)*g ∈ K0) := by
  classical
  dsimp only
  have hg' : g.val = ulcD x := Units.ext hg
  constructor
  · intro z hz
    have hc := (ulc_conj_iff U O x g z.val hg' (hn z.val z.property)).mp hz
    apply (ulc_int_iff U O z.val (hn z.val z.property)).mpr
    have hh := O.mul_mem (O.pow_mem hx 2) hc
    have he : (x:K)^2*(((x:K)⁻¹)^2*ek U z.val 0 1) = ek U z.val 0 1 := by
      field_simp
    rwa [he] at hh
  · obtain ⟨B,hB⟩ := hf
    let X := ↥((integral U O).comap N.subtype)
    have hres (z : X) : ∃ b : ↥B, ∃ c ∈ O, ek U z.val.val 0 1-b.val = (x:K)^2*c := by
      have hz : ek U z.val.val 0 1 ∈ O :=
        (ulc_int_iff U O z.val.val (hn _ z.val.property)).mp z.property
      obtain ⟨b,hb,c,hc,he⟩ := hB _ hz
      exact ⟨⟨b,hb⟩,c,hc,he⟩
    let l : X → ↥B := fun z => Classical.choose (hres z)
    have hl (z : X) : ∃ c ∈ O, ek U z.val.val 0 1-(l z).val = (x:K)^2*c :=
      Classical.choose_spec (hres z)
    refine ⟨↥B,inferInstance,l,?_⟩
    intro a b hab
    obtain ⟨ca,hca,ha⟩ := hl a
    obtain ⟨cb,hcb,hb⟩ := hl b
    have hlabel : (l a).val = (l b).val := congrArg Subtype.val hab
    rw [hlabel] at ha
    have hd : ek U b.val.val 0 1-ek U a.val.val 0 1 = (x:K)^2*(cb-ca) := by
      calc
        _ = (ek U b.val.val 0 1-(l b).val)-(ek U a.val.val 0 1-(l b).val) := by ring
        _ = (x:K)^2*cb-(x:K)^2*ca := by rw [hb,ha]
        _ = _ := by ring
    let z : N := a.val⁻¹*b.val
    have hze : ek U z.val 0 1 = ek U b.val.val 0 1-ek U a.val.val 0 1 := by
      have he : z.val.val = ulcU (ek U b.val.val 0 1-ek U a.val.val 0 1) := by
        change a.val.val.val⁻¹*b.val.val.val = _
        rw [ulc_eq U a.val.val (hn _ a.val.property),ulc_eq U b.val.val (hn _ b.val.property),ulc_difference]
      exact congrArg (fun q : Gtwo K => q.val 0 1) he
    apply (ulc_conj_iff U O x g z.val hg' (hn _ z.property)).mpr
    rw [hze,hd]
    have he : ((x:K)⁻¹)^2*((x:K)^2*(cb-ca)) = cb-ca := by field_simp
    rw [he]
    exact O.sub_mem hcb hca

end UL
end

namespace UL

theorem term {I : Type} (f : I → ℂ) (i : I) (d v t : ℝ)
    (hd : 0 < d) (hv : 0 < v)
    (hi : f i = (d : ℂ) ^ ((t : ℂ) + 1 / 2))
    (h : ∀ j, f j = 0 ∨ ∃ a : ℝ, 0 < a ∧
      f j = (a : ℂ) ^ ((t : ℂ) + 1 / 2))
    (hs : Summable fun j => (v : ℂ) * f j) :
    v * d ^ (t + 1 / 2) ≤ ‖∑' j, (v : ℂ) * f j‖ := by
  have hp (a : ℝ) (ha : 0 ≤ a) :
      (a : ℂ) ^ ((t : ℂ) + 1 / 2) = ((a ^ (t + 1 / 2) : ℝ) : ℂ) := by
    have he : (((t + 1 / 2 : ℝ) : ℂ)) = (t : ℂ) + 1 / 2 := by norm_num
    rw [← he, ← Complex.ofReal_cpow ha]
  have hn (j : I) : 0 ≤ ((v : ℂ) * f j).re := by
    rcases h j with hj | ⟨a, ha, hj⟩
    · simp [hj]
    · rw [hj, hp a ha.le, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg hv.le (Real.rpow_nonneg ha.le _)
  have hi' : ((v : ℂ) * f i).re = v * d ^ (t + 1 / 2) := by
    rw [hi, hp d hd.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hr : Summable (fun j => ((v : ℂ) * f j).re) :=
    Complex.reCLM.summable hs
  have ht : (∑' j, (v : ℂ) * f j).re = ∑' j, ((v : ℂ) * f j).re :=
    Complex.reCLM.map_tsum hs
  calc
    v * d ^ (t + 1 / 2) = ((v : ℂ) * f i).re := hi'.symm
    _ ≤ ∑' j, ((v : ℂ) * f j).re := hr.le_tsum i (fun j _ => hn j)
    _ = (∑' j, (v : ℂ) * f j).re := ht.symm
    _ ≤ ‖∑' j, (v : ℂ) * f j‖ := Complex.re_le_norm _

end UL

namespace UL

private theorem finite_color {G A : Type} [Group G] [Finite A]
    (K : Subgroup G) (l : G → A)
    (hl : ∀ x y, l x = l y → x⁻¹ * y ∈ K) : Finite (G ⧸ K) := by
  classical
  apply Finite.of_injective (fun q : G ⧸ K => l (Quotient.out q))
  intro q r h
  have heq : ((Quotient.out q : G) : G ⧸ K) = (Quotient.out r : G) :=
    QuotientGroup.eq.mpr (hl _ _ h)
  simpa only [QuotientGroup.out_eq'] using heq

theorem vol_pos {U : Type} [Group U] (N K0 Kf : Subgroup U)
    (h : Kf ≤ K0) (hf : (Kf.subgroupOf K0).FiniteIndex) (g : U)
    (hsmall : ∀ x : N, g⁻¹ * x.val * g ∈ K0 → x.val ∈ K0)
    (hrel : ∃ A : Type, ∃ _ : Finite A, ∃ l : ↥(K0.comap N.subtype) → A,
      ∀ x y, l x = l y → g⁻¹ * (x.val.val⁻¹ * y.val.val) * g ∈ K0) :
    let N0 := K0.comap N.subtype
    let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
    0 < (Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℝ) /
      (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℝ) := by
  classical
  let N0 : Subgroup N := K0.comap N.subtype
  let c : N →* U := (MulAut.conj g⁻¹).toMonoidHom.comp N.subtype
  let M : Subgroup N := K0.comap c
  let Ng : Subgroup N := Kf.comap c
  have hc (x : N) : c x = g⁻¹ * x.val * g := by simp [c]
  have hNg : Ng ≤ N0 := by
    intro x hx
    exact hsmall x (by rw [← hc]; exact h hx)
  have hNgEq : (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype = Ng := by
    ext x
    change x.val ∈ Kf.map (MulAut.conj g).toMonoidHom ↔ c x ∈ Kf
    constructor
    · rintro ⟨y, hy, heq⟩
      rw [hc, ← heq]
      simpa [MulAut.conj_apply, mul_assoc] using hy
    · intro hx
      refine ⟨c x, hx, ?_⟩
      rw [hc]
      simp [MulAut.conj_apply, mul_assoc]
  have hMfin : M.IsFiniteRelIndex N0 := by
    obtain ⟨A, hA, l, hl⟩ := hrel
    let : Finite A := hA
    have hq : Finite (N0 ⧸ M.subgroupOf N0) := finite_color (M.subgroupOf N0) l (by
      intro x y heq
      change c (x.val⁻¹ * y.val) ∈ K0
      rw [hc]
      exact hl x y heq)
    let : Finite (N0 ⧸ M.subgroupOf N0) := hq
    exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
      Subgroup.finiteIndex_of_finite_quotient
  let f : M →* K0 :=
    { toFun := fun x => ⟨c x.val, x.property⟩
      map_one' := Subtype.ext c.map_one
      map_mul' := fun x y => Subtype.ext (c.map_mul x.val y.val) }
  have heq : (Kf.subgroupOf K0).comap f = Ng.subgroupOf M := by ext x; rfl
  let : (Kf.subgroupOf K0).FiniteIndex := hf
  have hNfin : Ng.IsFiniteRelIndex M := by
    apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
    rw [← heq]
    infer_instance
  have hdenfin : (Ng.subgroupOf N0).FiniteIndex :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mp (hNfin.trans hMfin)
  let : (Ng.subgroupOf N0).FiniteIndex := hdenfin
  have hden : 0 < Nat.card (N0 ⧸ Ng.subgroupOf N0) := Nat.card_pos
  have htop : N0.subgroupOf Ng = ⊤ := Subgroup.subgroupOf_eq_top.mpr hNg
  have hnum : 0 < Nat.card (Ng ⧸ N0.subgroupOf Ng) := by
    rw [htop]
    exact Nat.card_pos
  change 0 < (Nat.card (((Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype) ⧸
      N0.subgroupOf ((Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype)) : ℝ) /
    (Nat.card (N0 ⧸ ((Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype).subgroupOf N0) : ℝ)
  rw [hNgEq]
  exact div_pos (Nat.cast_pos.mpr hnum) (Nat.cast_pos.mpr hden)

end UL

open Filter Topology
namespace UL

theorem growth (q : ℕ) (hq : 1 < q) (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (P : Polynomial ℂ) (v : ℝ) (hv : 0 < v)
    (h : ∀ᶠ t : ℝ in Filter.atTop,
      Polynomial.eval ((q : ℂ) ^ (-(t : ℂ))) Q ≠ 0 →
      v * ((q : ℝ) ^ (2 * (Q.natDegree + 1) : ℕ)) ^ (t + 1/2) ≤
      ‖Polynomial.eval ((q : ℂ) ^ (-(t : ℂ))) P /
        Polynomial.eval ((q : ℂ) ^ (-(t : ℂ))) Q‖) : False := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  let m := Q.rootMultiplicity 0
  let N := 2 * (Q.natDegree + 1)
  obtain ⟨R, hfac, hndvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  have hfac' : Q = Polynomial.X^m * R := by
    simpa only [Polynomial.C_0, sub_zero] using hfac
  have hR0 : R.eval 0 ≠ 0 := by
    simpa only [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero] using hndvd
  have hR : R ≠ 0 := by intro hR; simp [hR] at hR0
  have hdeg : Q.natDegree = m + R.natDegree := by
    rw [hfac', Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hR,
      Polynomial.natDegree_X_pow]
  have hm : m ≤ Q.natDegree := by omega
  have hNm : m < N := by dsimp [N]; omega
  let x : ℝ → ℝ := fun t => (q : ℝ)^(-t)
  let z : ℝ → ℂ := fun t => (x t : ℂ)
  have hx (t : ℝ) : 0 < x t := Real.rpow_pos_of_pos hq0 _
  have harg (t : ℝ) : (q : ℂ)^(-(t : ℂ)) = z t := by
    simpa only [Complex.ofReal_natCast, Complex.ofReal_neg] using
      (Complex.ofReal_cpow (Nat.cast_nonneg q) (-t)).symm
  have hxlim : Tendsto x atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one (q : ℝ) hqr).comp tendsto_neg_atTop_atBot
  have hzlim : Tendsto z atTop (𝓝 0) := by
    simpa only [z, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hxlim
  have hRlim : Tendsto (fun t => R.eval (z t)) atTop (𝓝 (R.eval 0)) :=
    (R.continuous.tendsto 0).comp hzlim
  have hRne : ∀ᶠ t : ℝ in atTop, R.eval (z t) ≠ 0 :=
    hRlim.eventually (eventually_ne_nhds hR0)
  have heval (t : ℝ) : Q.eval (z t) = (z t)^m * R.eval (z t) := by
    rw [hfac', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hQne : ∀ᶠ t : ℝ in atTop, Q.eval (z t) ≠ 0 := by
    filter_upwards [hRne] with t ht
    rw [heval]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hx t).ne')) ht
  let E : ℝ → ℝ := fun t => (x t)^N * ‖P.eval (z t) / Q.eval (z t)‖
  have hElim : Tendsto E atTop (𝓝 0) := by
    have hp : Tendsto (fun t => (x t)^(N-m)) atTop (𝓝 0) := by
      simpa only [zero_pow (by omega : N-m ≠ 0)] using hxlim.pow (N-m)
    have hr : Tendsto (fun t => ‖P.eval (z t) / R.eval (z t)‖) atTop
        (𝓝 ‖P.eval 0 / R.eval 0‖) :=
      (((P.continuous.tendsto 0).comp hzlim).div hRlim hR0).norm
    have hh := hp.mul hr
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [hRne] with t ht
    dsimp [E]
    rw [norm_div, norm_div, heval, norm_mul, norm_pow]
    have hznorm : ‖z t‖ = x t := by simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hx t)]
    rw [hznorm]
    have hpow : (x t)^N = (x t)^(N-m) * (x t)^m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ N)]
    rw [hpow]
    field_simp [(hx t).ne', norm_ne_zero_iff.mpr ht]
  have hbalance (t : ℝ) : ((q : ℝ)^N)^(t+1/2) * (x t)^N =
      (q : ℝ)^((N : ℝ)/2) := by
    dsimp [x]
    rw [← Real.rpow_natCast_mul hq0.le, ← Real.rpow_mul_natCast hq0.le,
      ← Real.rpow_add hq0]
    congr 1
    ring
  have hlower : ∀ᶠ t : ℝ in atTop, v ≤ E t := by
    filter_upwards [h, hQne] with t ht hqt
    rw [harg] at ht
    have hi := ht hqt
    have hb : 1 ≤ (q : ℝ)^((N : ℝ)/2) :=
      Real.one_le_rpow hqr.le (by positivity)
    calc
      v ≤ v * (q : ℝ)^((N : ℝ)/2) := le_mul_of_one_le_right hv.le hb
      _ = (x t)^N * (v * ((q : ℝ)^N)^(t+1/2)) := by rw [← hbalance]; ring
      _ ≤ E t := mul_le_mul_of_nonneg_left hi (pow_nonneg (hx t).le N)
  have hsmall : ∀ᶠ t : ℝ in atTop, E t < v := hElim.eventually (gt_mem_nhds hv)
  obtain ⟨t, ht, hlt⟩ := (hlower.and hsmall).exists
  exact (not_lt_of_ge ht) hlt

end UL

noncomputable section

namespace UL

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev F := LaurentSeries (ZMod 3)

private def t : F := HahnSeries.single 1 1

private theorem t_ne_zero : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

private theorem t_not_square : ¬ IsSquare t := by
  rintro ⟨x, hx⟩
  have hsq : x ^ 2 = t := by simpa [sq] using hx.symm
  have ho := congrArg HahnSeries.order hsq
  rw [HahnSeries.order_pow] at ho
  change (2 : ℕ) • x.order = (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).order at ho
  rw [HahnSeries.order_single one_ne_zero] at ho
  simp only [nsmul_eq_mul] at ho
  omega

private theorem two_ne_zero : (2 : F) ≠ 0 := by
  have h : (HahnSeries.single (0 : ℤ) (2 : ZMod 3) : F) ≠ 0 :=
    HahnSeries.single_ne_zero (by decide)
  simpa only [HahnSeries.single_zero_ofNat] using h

theorem quadExists : ∃ (K : Type) (_ : Field K)
    (_ : Algebra (LaurentSeries (ZMod 3)) K)
    (_ : Module.Finite (LaurentSeries (ZMod 3)) K),
    Module.finrank (LaurentSeries (ZMod 3)) K = 2 ∧
      Algebra.IsSeparable (LaurentSeries (ZMod 3)) K ∧
      ∃ σ : K ≃ₐ[LaurentSeries (ZMod 3)] K, σ ≠ AlgEquiv.refl := by
  have : Fact (¬ IsSquare t) := ⟨t_not_square⟩
  let K := QuadraticAlgebra F t 0
  have hw : IsSeparable F (QuadraticAlgebra.omega : K) := by
    have hp : (Polynomial.X ^ 2 - Polynomial.C t).Separable :=
      Polynomial.separable_X_pow_sub_C t two_ne_zero t_ne_zero
    apply hp.of_dvd
    apply minpoly.dvd F
    apply QuadraticAlgebra.ext <;> simp [pow_two]
  have hs : Algebra.IsSeparable F K := by
    constructor
    intro x
    rw [← QuadraticAlgebra.re_smul_add_im_smul x]
    simpa only [Algebra.smul_def, mul_one] using
      Field.isSeparable_add
        (isSeparable_algebraMap (F := F) (K := K) x.re)
        (Field.isSeparable_mul (isSeparable_algebraMap (F := F) (K := K) x.im) hw)
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    QuadraticAlgebra.finrank_eq_two t 0, hs, QuadraticAlgebra.starAlgEquiv, ?_⟩
  intro h
  have hi := congrArg (fun e : K ≃ₐ[F] K => (e QuadraticAlgebra.omega).im) h
  change (-1 : F) = 1 at hi
  apply two_ne_zero
  calc
    (2 : F) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hi]
    _ = 0 := neg_add_cancel 1

end UL
end

noncomputable section
namespace UL

def nm (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) : ℝ :=
  (Fintype.card k : ℝ) ^ (-(WithTop.untop
    (HahnSeries.orderTop (Algebra.norm (LaurentSeries k) (a : K)))
    (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))

variable (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]

private theorem nm_eq (a : Kˣ) : nm k a = (Fintype.card k : ℝ) ^
    (- (HahnSeries.order (Algebra.norm (LaurentSeries k) (a : K)))) := by
  unfold nm
  congr 2
  exact (WithTop.untop_eq_iff _).mpr
    (HahnSeries.order_eq_orderTop_of_ne_zero (Algebra.norm_ne_zero_iff.mpr a.ne_zero)).symm

theorem nm_pos (a : Kˣ) : 0 < nm k a := by
  rw [nm_eq]
  exact zpow_pos (by exact_mod_cast Fintype.card_pos) _

theorem nm_mul (a b : Kˣ) : nm k (a*b) = nm k a * nm k b := by
  rw [nm_eq, nm_eq, nm_eq]
  simp only [Units.val_mul, map_mul]
  rw [HahnSeries.order_mul (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
    (Algebra.norm_ne_zero_iff.mpr b.ne_zero), neg_add, zpow_add₀]
  exact_mod_cast Fintype.card_ne_zero

theorem nm_sigma (σ : K ≃ₐ[LaurentSeries k] K) (a : Kˣ) :
    nm k (Units.map σ.toRingHom.toMonoidHom a) = nm k a := by
  rw [nm_eq, nm_eq]
  change (Fintype.card k : ℝ) ^ (-HahnSeries.order (Algebra.norm (LaurentSeries k) (σ (a : K)))) = _
  rw [Algebra.norm_eq_of_algEquiv σ]

theorem nm_inv_t (hdeg : Module.finrank (LaurentSeries k) K = 2) (m : ℕ)
    (a : Kˣ) (ha : a.val = algebraMap (LaurentSeries k) K
      (HahnSeries.single (-(m:ℤ)) (1:k))) :
    nm k a = (Fintype.card k : ℝ)^(2*m) := by
  rw [nm_eq, ha, Algebra.norm_algebraMap, hdeg, HahnSeries.order_pow,
    HahnSeries.order_single one_ne_zero]
  norm_num only [nsmul_eq_mul, Int.reduceNeg, Int.reduceMul]
  rw [show -((2:ℤ) * -(m:ℤ)) = ((2*m:ℕ):ℤ) by push_cast; ring, zpow_natCast]



omit [Fintype k] in
private theorem base_integers : Valuation.Integers
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ)))
    (LaurentSeries.powerSeries_as_subring k) where
  hom_inj := Subtype.coe_injective
  map_le_one x := by
    obtain ⟨f, _, hf⟩ := x.property
    apply (LaurentSeries.val_le_one_iff_eq_coe k _).mpr
    exact ⟨f, hf⟩
  exists_of_le_one := by
    intro x hx
    obtain ⟨f, hf⟩ := (LaurentSeries.val_le_one_iff_eq_coe k x).mp hx
    exact ⟨⟨x, ⟨f, trivial, hf⟩⟩, rfl⟩

omit [Fintype k] [Module.Finite (LaurentSeries k) K] in
private theorem order_norm_nonneg (x : K)
    (hx : x ∈ (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring) :
    0 ≤ HahnSeries.order (Algebra.norm (LaurentSeries k) x) := by
  have hi : IsIntegral (LaurentSeries.powerSeries_as_subring k) x := hx
  have hn := Algebra.isIntegral_norm (LaurentSeries k) hi
  have hv := (base_integers k).isIntegral_iff_v_le_one.mp hn
  by_cases hz : Algebra.norm (LaurentSeries k) x = 0
  · simp [hz]
  have hc := (LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero k
    (show (1 : WithZero (Multiplicative ℤ)) ≠ 0 from one_ne_zero)).mp hv
  by_contra hneg
  have hh := hc (HahnSeries.order (Algebra.norm (LaurentSeries k) x)) (by
    simpa using (lt_of_not_ge hneg))
  exact hz (HahnSeries.coeff_order_eq_zero.mp hh)

theorem nm_integral_unit (a : Kˣ)
    (ha : a.val ∈ (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring)
    (hai : (a⁻¹).val ∈ (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring) :
    nm k a = 1 := by
  have h₁ := order_norm_nonneg k K a.val ha
  have h₂ := order_norm_nonneg k K (a⁻¹).val hai
  have he : HahnSeries.order (Algebra.norm (LaurentSeries k) a.val) +
      HahnSeries.order (Algebra.norm (LaurentSeries k) (a⁻¹).val) = 0 := by
    rw [← HahnSeries.order_mul (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
      (Algebra.norm_ne_zero_iff.mpr (a⁻¹).ne_zero), ← map_mul]
    simp
  have hz : HahnSeries.order (Algebra.norm (LaurentSeries k) a.val) = 0 := by omega
  rw [nm_eq, hz, neg_zero, zpow_zero]
end UL
end

noncomputable section
namespace UL

theorem param (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] (σ : K ≃ₐ[LaurentSeries k] K) (m : ℕ) :
    ∃ a : Kˣ,
      (a : K) ∈ (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring ∧
      σ (a : K) = a ∧
      ((a⁻¹ : Kˣ) : K) = algebraMap (LaurentSeries k) K
        (HahnSeries.single (-(m : ℤ)) (1 : k)) ∧
      (a : K)^2 = algebraMap (LaurentSeries k) K
        (HahnSeries.single ((↑(2*m) : ℤ)) (1 : k)) := by
  let s : LaurentSeries k := HahnSeries.single (m : ℤ) 1
  let si : LaurentSeries k := HahnSeries.single (-(m : ℤ)) 1
  have hsi : s * si = 1 := by
    simp only [s, si, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one]
  have his : si * s = 1 := by rw [mul_comm, hsi]
  let a : Kˣ := {
    val := algebraMap (LaurentSeries k) K s
    inv := algebraMap (LaurentSeries k) K si
    val_inv := by rw [← map_mul, hsi, map_one]
    inv_val := by rw [← map_mul, his, map_one] }
  refine ⟨a, ?_, ?_, rfl, ?_⟩
  · have hs : s ∈ LaurentSeries.powerSeries_as_subring k := by
      exact ⟨PowerSeries.X^m, trivial, HahnSeries.ofPowerSeries_X_pow m⟩
    let t : LaurentSeries.powerSeries_as_subring k := ⟨s, hs⟩
    exact (isIntegral_algebraMap (R := LaurentSeries.powerSeries_as_subring k)
      (A := K) (x := t))
  · exact σ.commutes s
  · change (algebraMap (LaurentSeries k) K s)^2 = _
    rw [← map_pow]
    congr 1
    simp only [s, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    congr 1
end UL
end

noncomputable section
namespace UL

private theorem powerSeries_finiteQuotients (k : Type) [Field k] [Fintype k] :
    Ring.HasFiniteQuotients (PowerSeries k) := by
  have : Finite (IsLocalRing.ResidueField (PowerSeries k)) :=
    Finite.of_equiv k (PowerSeries.residueFieldOfPowerSeries (k := k)).symm.toEquiv
  constructor
  intro I hI
  obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI
    (PowerSeries.irreducible_X (R := k))
  rw [← Ideal.span_singleton_pow, ← PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

private theorem finiteQuotients_equiv {R S : Type} [CommRing R] [CommRing S]
    [Ring.HasFiniteQuotients R] (e : R ≃+* S) : Ring.HasFiniteQuotients S := by
  constructor
  intro I hI
  let J := I.comap e.toRingHom
  have hmap : I = J.map e.toRingHom := by
    simpa [J] using (Ideal.map_comap_of_surjective e.toRingHom e.surjective I).symm
  have hJ : J ≠ ⊥ := by
    intro h
    apply hI
    simpa [h] using hmap
  have : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  exact Finite.of_equiv (R ⧸ J) (Ideal.quotientEquiv J I e hmap).toEquiv

theorem finiteMod (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K] (m : ℕ) :
    let F := LaurentSeries k
    let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
    let O_K : Subring K := (integralClosure O_F K).toSubring
    ∃ B : Finset K, ∀ y ∈ O_K, ∃ b ∈ B, ∃ c ∈ O_K,
      y - b = algebraMap F K (HahnSeries.single (m : ℤ) (1 : k)) * c := by
  classical
  let F := LaurentSeries k
  let A : Subring F := LaurentSeries.powerSeries_as_subring k
  let e : PowerSeries k ≃+* A := LaurentSeries.powerSeriesEquivSubring k
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv (PowerSeries k) e
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing A F := IsFractionRing.of_ringEquiv_left e.symm (by
    intro a
    rw [Algebra.algebraMap_ofSubring, Subring.subtype_apply,
      LaurentSeries.coe_algebraMap]
    exact (congrArg Subtype.val (e.apply_symm_apply a)).symm.trans
      (LaurentSeries.powerSeriesEquivSubring_coe_apply (K := k) (e.symm a)))
  have : Ring.HasFiniteQuotients (PowerSeries k) := powerSeries_finiteQuotients k
  have : Ring.HasFiniteQuotients A := finiteQuotients_equiv e
  let C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A F K C
  have : Ring.HasFiniteQuotients C := Ring.HasFiniteQuotients.of_module_finite A C
  let t : A := e (PowerSeries.X ^ m)
  let x : C := algebraMap A C t
  have ht : t ≠ 0 := by
    simpa only [t, map_zero] using e.injective.ne (pow_ne_zero m PowerSeries.X_ne_zero)
  have hx : x ≠ 0 := by
    intro h
    have h' : algebraMap A K t = 0 := by
      rw [IsScalarTower.algebraMap_apply A C K]
      change algebraMap C K x = 0
      rw [h, map_zero]
    have ht' : (t : F) = 0 := (algebraMap F K).injective (by
      simpa only [map_zero, IsScalarTower.algebraMap_apply A F K,
        Algebra.algebraMap_ofSubring, Subring.subtype_apply] using h')
    exact ht (Subtype.ext ht')
  let I : Ideal C := Ideal.span {x}
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hx
  have : Finite (C ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let : Fintype (C ⧸ I) := Fintype.ofFinite _
  let r : C ⧸ I → C := fun q => Classical.choose (Ideal.Quotient.mk_surjective q)
  have hr (q : C ⧸ I) : Ideal.Quotient.mk I (r q) = q :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective q)
  refine ⟨Finset.univ.image (fun q : C ⧸ I => (r q : K)), ?_⟩
  intro y hy
  let yc : C := ⟨y, hy⟩
  let q : C ⧸ I := Ideal.Quotient.mk I yc
  refine ⟨(r q : K), Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
  have hm : yc - r q ∈ I := Ideal.Quotient.eq.mp (hr q).symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨(c : K), c.property, ?_⟩
  have htval : (t : F) = HahnSeries.single (m : ℤ) (1 : k) := by
    change HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ m) = _
    exact HahnSeries.ofPowerSeries_X_pow m
  have hxval : (x : K) = algebraMap F K (HahnSeries.single (m : ℤ) (1 : k)) := by
    change algebraMap A K t = _
    rw [IsScalarTower.algebraMap_apply A F K, Algebra.algebraMap_ofSubring]
    exact congrArg (algebraMap F K) htval
  have hcoe := congrArg (fun z : C => (z : K)) hc
  simpa only [Subalgebra.coe_sub, Subalgebra.coe_mul, hxval] using hcoe

end UL
end

namespace UL

theorem trivialRep (K : Type) [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 0) K)) (G0 : Subgroup G) :
    let τ : G →* (ℂ ≃ₗ[ℂ] ℂ) := 1
    (∀ v : ℂ, ∃ L : Subgroup G, L ≤ G0 ∧ (L.subgroupOf G0).FiniteIndex ∧
      ∀ h ∈ L, τ h v = v) ∧
    (∀ L : Subgroup G, L ≤ G0 → (L.subgroupOf G0).FiniteIndex →
      Module.Finite ℂ
        (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) :
          Submodule ℂ ℂ))) ∧
    (Nontrivial ℂ ∧ ∀ W : Submodule ℂ ℂ,
      (∀ h : G, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∃ B : ℂ →ₗ[ℂ] (ℂ →ₗ⋆[ℂ] ℂ),
      (∀ v : ℂ, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
      (∀ h : G, ∀ v w : ℂ, B (τ h v) (τ h w) = B v w)) ∧
    (∀ (v : ℂ) (φ : ℂ →ₗ[ℂ] ℂ),
      Set.Finite {c : G ⧸ G0 | φ (τ (Quotient.out c) v) ≠ 0}) := by
  classical
  have : Subsingleton G := inferInstance
  have : Finite G := inferInstance
  dsimp only
  refine ⟨?_, ?_, ⟨inferInstance, ?_⟩, ?_, ?_⟩
  · intro v
    refine ⟨G0, le_rfl, inferInstance, ?_⟩
    intro h hh
    rfl
  · intro L hL hidx
    infer_instance
  · intro W hW
    exact eq_bot_or_eq_top W
  · refine ⟨(innerₛₗ ℂ).flip, ?_, ?_⟩
    · intro v hv
      change 0 < (inner ℂ v v).re ∧ (inner ℂ v v).im = 0
      exact ⟨(re_inner_self_pos (𝕜 := ℂ)).mpr hv, inner_self_im (𝕜 := ℂ) v⟩
    · intro h v w
      rfl
  · intro v φ
    exact Set.toFinite _

end UL

open Filter
namespace UL
theorem force (I : Type) (i : I) (q : ℕ) (hq : 1 < q) (Q : Polynomial ℂ)
    (hQ : Q ≠ 0) (P : Polynomial ℂ) (v : ℝ) (hv : 0 < v) (d : ℝ)
    (M : ℂ → ℂ) (f : ℂ → I → ℂ) (D : ℝ) (hD : 0 < D)
    (hd : D = (q:ℝ)^(2*(Q.natDegree+1))) (ht : ∀ s : ℂ, f s i = (D:ℂ) ^ (s+1/2))
    (hn : ∀ s j, f s j = 0 ∨ ∃ a : ℝ, 0 < a ∧ f s j = (a:ℂ) ^ (s+1/2))
    (hs : ∀ s : ℂ, d < s.re →
      Summable (fun j => (v:ℂ)*f s j) ∧ M s = ∑' j, (v:ℂ)*f s j)
    (hr : ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      M s = Polynomial.eval ((q : ℂ) ^ (-s)) P / Polynomial.eval ((q : ℂ) ^ (-s)) Q) : False := by
  apply growth q hq Q hQ P v hv
  filter_upwards [eventually_gt_atTop d] with t h
  intro he
  obtain ⟨h1,h2⟩ := hs t (by simpa using h)
  rw [← hr _ he,h2, ← hd]
  exact term _ i D v t hD hv (ht t) (hn t) h1

theorem obstruction (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    let O := (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring
    let J := anti K
    let U : Subgroup (Gtwo K) :=
      Subgroup.closure {g | (g.val.map σ).transpose * J * g.val = J}
    let K0 := integral U O
    let N := smallN U
    let N0 := K0.comap N.subtype
    let q := Fintype.card k
    ∀ w : U, w.val.val = J → ∀ (Kf : Subgroup U), Kf ≤ K0 →
    (Kf.subgroupOf K0).FiniteIndex → ∀ (d : ℝ) (M : ℂ → U → ℂ),
    (∀ s : ℂ, d < s.re → ∀ g : U,
      let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
      let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) /
        (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
      let f := fun u : N ⧸ Ng => vol * loc O (nm k) U s (w * (Quotient.out u).val * g)
      Summable f ∧ M s g = ∑' u, f u) →
    (∀ g : U, ∃ P : Polynomial ℂ, ∀ s : ℂ,
      Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      M s g = Polynomial.eval ((q : ℂ) ^ (-s)) P / Polynomial.eval ((q : ℂ) ^ (-s)) Q) →
    False := by
  classical
  intro O J U K0 N N0 q w hw Kf hK hf d M hs hr
  let m := Q.natDegree + 1
  obtain ⟨a,ha,hσ,hi,hsq⟩ := param k K σ m
  obtain ⟨_,gg,_,hgg⟩ := swapDiag σ a hσ
  let g : U := gg
  have hg : g.val.val = !![(a:K),0;0,(a:K)⁻¹] := hgg
  have hf' := finiteMod k K (2*m)
  have aux : ∃ B : Finset K, ∀ z ∈ O, ∃ b ∈ B, ∃ c ∈ O, z-b = (a:K)^2 * c := by
    rw [hsq]; exact hf'
  obtain ⟨h1,h2⟩ := congruence U N O (upper U) a ha g hg aux
  let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
  let v : ℝ := (Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℝ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℝ)
  have hv : 0 < v := vol_pos N K0 Kf hK hf g h1 h2
  obtain ⟨P,hP⟩ := hr g
  let f := fun s (u : N ⧸ Ng) => loc O (nm k) U s (w * (Quotient.out u).val * g)
  refine force (N ⧸ Ng) (QuotientGroup.mk (1:N)) q Fintype.one_lt_card Q hQ P v hv d
    (fun s => M s g) f (nm k a⁻¹) (nm_pos k K _) (nm_inv_t k K hdeg m _ hi) ?_ ?_ ?_ hP
  · intro s
    exact at_origin O (nm k) (nm_pos k K) (nm_mul k K) (nm_integral_unit k K) w g hw a hg s N Kf hK
  · intro s u
    exact sign O (nm k) (nm_pos k K) _ _
  · intro s h
    have hv' : (v:ℂ) = (Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) /
        (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ) := by simp [v]
    rw [hv']; exact hs s h g
end UL

open UL
theorem Conjectures.Cuts.Refutec41c8b63c0b72dd33a453fb1 : ¬ (∀ (k : Type) [Field k] [Fintype k] (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  (∀ v : V, ∃ L : Subgroup Un, L ≤ Un0 ∧ (L.subgroupOf Un0).FiniteIndex ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, L ≤ Un0 → (L.subgroupOf Un0).FiniteIndex →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, Kf ≤ K0 ∧ (Kf.subgroupOf K0).FiniteIndex ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ,
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ,
      ∃ Pfg : Polynomial ℂ,
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)) (Pγ Qγ : Polynomial ℂ),
  Q ≠ 0 ∧ Pγ ≠ 0 ∧ Qγ ≠ 0 ∧
  IsIntertwiner χ Q M ∧
  IsIntertwiner χdual Q Mdual ∧
  (∀ f : ℂ → U → V, FlatSec χ f →
    ∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
      Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ (-s)) Qγ ≠ 0 →
      ∀ f' : ℂ → U → V, FlatSec χdual f' → (∀ h ∈ K0, f' (-s) h = M f s h) →
        ∀ g : U, Mdual f' (-s) g =
          (Polynomial.eval ((q : ℂ) ^ (-s)) Pγ / Polynomial.eval ((q : ℂ) ^ (-s)) Qγ) • f s g)) := by
  classical
  intro hall
  obtain ⟨K, iK, alg, mf, hdeg, sep, σ, hσ⟩ := UL.quadExists
  let k := ZMod 3
  let O := (integralClosure (LaurentSeries.powerSeries_as_subring k) K).toSubring
  let J := anti K
  let U : Subgroup (Gtwo K) :=
    Subgroup.closure {g | (g.val.map σ).transpose * J * g.val = J}
  let K0 := integral U O
  let Jn : Matrix (Fin 0) (Fin 0) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = 0 then 1 else 0)
  let Un : Subgroup (Matrix.GeneralLinearGroup (Fin 0) K) :=
    Subgroup.closure {g | (g.val.map σ).transpose * Jn * g.val = Jn}
  let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap Un.subtype
  obtain ⟨w,_,hw,_⟩ := swapDiag σ 1 (by simp)
  have hw0 : ∀ i j : Fin 2, w.val.val i j =
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (0 < i.val ∧ i.val < 1 ∧ i = j) then 1 else 0 := by
    intro i j
    rw [hw]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨t1,t2,t3,t4,t5⟩ := trivialRep K Un Un0
  obtain ⟨Q,M,_,_,_,hQ,_,_,hI,_,_⟩ := hall k K hdeg σ hσ 0 1
    (by simp) (by exact ⟨1,le_rfl,fun _ _ => rfl⟩) ℂ 1 t1 t2 t3 t4 t5 w hw0
  let f := loc O (nm k) U
  have hp := nm_pos k K
  have hm := nm_mul k K
  have hi := nm_integral_unit k K
  obtain ⟨⟨Kf,hf,hfin,_,d,hM⟩,hR⟩ := hI f (by
    refine ⟨⟨K0,le_rfl,?_,fun s g b hb => invariant O (nm k) hm hi g b s hb⟩,?_,?_⟩
    · change (K0.subgroupOf K0).FiniteIndex
      rw [Subgroup.subgroupOf_self]; infer_instance
    · intro s m a h hlev u hu g
      let v := Units.map σ.toRingHom.toMonoidHom a
      have eq : ∀ j, ek U (m*u*g) 1 j = (v:K)⁻¹ * ek U g 1 j :=
        toScale m u g (σ (a:K)) (hlev.2.2.2 1 0 (by simp)) hlev.2.1 (upper U u hu)
      have ht := scale O (nm k) hp hm hi (m*u*g) g s v eq
      rw [show nm k v = nm k a from nm_sigma k K σ a] at ht
      change loc O (nm k) U s (m*u*g) =
        ((1:ℂ) * (nm k a:ℂ) ^ (s + (((0+1:ℕ):ℂ)/2))) • loc O (nm k) U s g
      simp only [zero_add, Nat.cast_one, one_mul, smul_eq_mul]
      exact ht
    · intro s t b hb
      exact (fixed O (nm k) hm hi b s hb).trans (fixed O (nm k) hm hi b t hb).symm)
  refine obstruction k K hdeg σ Q hQ w hw Kf hf hfin d (M f) ?_ ?_
  · intro s hs g
    exact hM s hs g (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  · intro g
    obtain ⟨P,hp',_⟩ := hR g (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    exact ⟨P,hp'⟩
