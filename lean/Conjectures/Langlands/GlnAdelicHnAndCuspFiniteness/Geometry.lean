import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-!
# Adelic degree and the canonical filtration

The product formula makes a sum of local determinant valuations independent
of the rational basis. The determinant of an exact sequence compares the
degrees of two subspaces with those of their sum and intersection. The last
section explains which bounds on representatives give finite support.
-/

/-! ## Canonical filtrations of bounded supermodular degrees -/

/- Supermodular version of the chain argument from the verified
   Conjectures.Liuxiv.HnFiltrationUnique. -/
namespace AdelicHN


theorem supermodular_chain : (∀ (L : Type) [Lattice L] [BoundedOrder L] [IsModularLattice L]
  (r : L → ℕ) (d : L → ℤ),
  StrictMono r → (∀ x y, r (x ⊓ y) + r (x ⊔ y) = r x + r y) →
  (∀ x y, d (x ⊓ y) + d (x ⊔ y) ≥ d x + d y) →
  BddAbove (Set.range d) →
  let μ := fun x y => ((d y : ℚ) - d x) / ((r y : ℚ) - r x)
  let ss := fun x y => x < y ∧ ∀ z, x < z → z ≤ y → μ x z ≤ μ x y
  ∃! l : List L, (⊥ :: l).getLast? = some ⊤ ∧ (⊥ :: l).IsChain ss ∧
    ((⊥ :: l).zipWith μ l).IsChain (· > ·)) := by
  classical
  intro L _ _ _ r d hr hrm hdm hb μ ss
  have pos {x y : L} (h : x < y) : 0 < (r y : ℚ) - r x :=
    sub_pos.mpr (by exact_mod_cast hr h)
  let φ (q : ℚ) (x : L) := (d x : ℚ) - q * r x
  have mle {x y : L} (h : x < y) (q : ℚ) : μ x y ≤ q ↔ φ q y ≤ φ q x := by
    unfold μ φ
    rw [div_le_iff₀ (pos h), mul_sub]
    constructor <;> intro h' <;> linarith only [h']
  have mlt {x y : L} (h : x < y) (q : ℚ) : μ x y < q ↔ φ q y < φ q x := by
    unfold μ φ
    rw [div_lt_iff₀ (pos h), mul_sub]
    constructor <;> intro h' <;> linarith only [h']
  have meq {x y : L} (h : x < y) : φ (μ x y) y = φ (μ x y) x :=
    le_antisymm ((mle h _).mp le_rfl) (le_of_not_gt (fun a => lt_irrefl _ ((mlt h _).mpr a)))
  have val (q : ℚ) (y z : L) :
      φ q (y ⊓ z) + φ q (y ⊔ z) ≥ φ q y + φ q z := by
    have hr' : (r (y ⊓ z) : ℚ) + r (y ⊔ z) = (r y : ℚ) + r z := by exact_mod_cast hrm y z
    have hd' : (d (y ⊓ z) : ℚ) + d (y ⊔ z) ≥ (d y : ℚ) + d z := by exact_mod_cast hdm y z
    have he := congrArg (q * ·) hr'
    simp only [mul_add] at he
    unfold φ
    linarith only [he, hd']
  have pick (x : L) (hx : x ≠ ⊤) :
      ∃ y, ss x y ∧ ∀ z, y < z → μ y z < μ x y := by
    obtain ⟨b, hb⟩ := hb
    have reps (n : ℕ) (hn : ∃ y, x < y ∧ r y = n) :
        ∃ y, x < y ∧ r y = n ∧ ∀ z, x < z → r z = n → d z ≤ d y := by
      obtain ⟨a, ha, ha'⟩ := hn
      obtain ⟨_, ⟨y, hy, hy', rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
        (P := fun i => ∃ y, x < y ∧ r y = n ∧ d y = i)
        ⟨b, by rintro _ ⟨y, _, _, rfl⟩; exact hb ⟨y, rfl⟩⟩
        ⟨d a, a, ha, ha', rfl⟩
      exact ⟨y, hy, hy', fun z hz hz' => hm _ ⟨z, hz, hz', rfl⟩⟩
    choose! f hf using reps
    let A := ((Finset.range (r ⊤ + 1)).image f).filter (fun y => x < y)
    have dom (z : L) (hz : x < z) :
        f (r z) ∈ A ∧ r (f (r z)) = r z ∧ μ x z ≤ μ x (f (r z)) := by
      obtain ⟨h1, h2, h3⟩ := hf (r z) ⟨z, hz, rfl⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r z,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hr.monotone le_top)), rfl⟩, h1⟩, h2, ?_⟩
      unfold μ
      rw [h2]
      exact div_le_div_of_nonneg_right
        (sub_le_sub (by exact_mod_cast h3 z hz rfl) le_rfl) (pos hz).le
    obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image A (μ x)
      ⟨_, (dom ⊤ (lt_top_iff_ne_top.mpr hx)).1⟩
    obtain ⟨y, hy, hy'⟩ := Finset.exists_max_image (A.filter (fun y => μ x a ≤ μ x y)) r
      ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
    obtain ⟨hym, hya⟩ := Finset.mem_filter.mp hy
    have hxy := (Finset.mem_filter.mp hym).2
    have maxμ (z : L) (hz : x < z) : μ x z ≤ μ x y :=
      (dom z hz).2.2.trans ((ha' _ (dom z hz).1).trans hya)
    refine ⟨y, ⟨hxy, fun z hz _ => maxμ z hz⟩, ?_⟩
    intro z hz
    have hzx : μ x z < μ x y := by
      by_contra! h
      have hh := hy' _ (Finset.mem_filter.mpr ⟨(dom z (hxy.trans hz)).1,
        hya.trans (h.trans (dom z (hxy.trans hz)).2.2)⟩)
      rw [(dom z (hxy.trans hz)).2.1] at hh
      exact (hr hz).not_ge hh
    rw [mlt hz, meq hxy]
    exact (mlt (hxy.trans hz) _).mp hzx
  let good (x : L) (l : List L) := (x :: l).getLast? = some ⊤ ∧ (x :: l).IsChain ss ∧
    ((x :: l).zipWith μ l).IsChain (· > ·)
  have head {x y : L} {l : List L} (h : good x (y :: l)) : ss x y :=
    (List.isChain_cons_cons.mp h.2.1).1
  have tail {x y : L} {l : List L} (h : good x (y :: l)) : good y l :=
    ⟨h.1, (List.isChain_cons_cons.mp h.2.1).2, List.IsChain.tail h.2.2⟩
  have best (x y : L) (l : List L) (h : good x (y :: l)) :
      ∀ z, x < z → μ x y ≤ μ x z → z ≤ y := by
    induction l generalizing x y with
    | nil =>
      have hy : y = ⊤ := by simpa using h.1
      exact fun z _ _ => hy ▸ le_top
    | cons w l ih =>
      have hw := tail h
      have hxy := (head h).1
      have hyw := (head hw).1
      have hμ : μ y w < μ x y := (List.isChain_cons_cons.mp h.2.2).1
      intro z hxz hz
      by_contra hn
      have hsup : y < y ⊔ z := lt_of_le_not_ge le_sup_left (fun a => hn (le_sup_right.trans a))
      have hlt : μ y (y ⊔ z) ≤ μ y w := by
        by_contra! ha
        exact ha.not_ge ((head hw).2 _ hsup (ih y w hw _ hsup ha.le))
      have hv := (mlt hsup _).mp (hlt.trans_lt hμ)
      have hvi : φ (μ x y) (y ⊓ z) ≤ φ (μ x y) x := by
        rcases (le_inf hxy.le hxz.le).eq_or_lt with he | hi
        · rw [← he]
        · exact (mle hi _).mp ((head h).2 _ hi inf_le_left)
      have hvz : φ (μ x y) x ≤ φ (μ x y) z :=
        le_of_not_gt fun hh => hz.not_gt ((mlt hxz _).mpr hh)
      linarith only [hv, hvi, hvz, val (μ x y) y z]
  have compare {x y z : L} {l t : List L} (h : good x (y :: l)) (k : good x (z :: t)) :
      z ≤ y := by
    rcases le_total (μ x y) (μ x z) with a | a
    · exact best _ _ _ h z (head k).1 a
    · have hyz := best _ _ _ k y (head h).1 a
      exact best _ _ _ h z (head k).1 ((head k).2 y (head h).1 hyz)
  have build (n : ℕ) (x : L) (hn : r ⊤ - r x ≤ n) : ∃! l, good x l := by
    induction n generalizing x with
    | zero =>
      have hx : x = ⊤ := by
        by_contra h
        have := hr (lt_top_iff_ne_top.mpr h)
        omega
      subst x
      refine ⟨[], by simp [good], ?_⟩
      rintro (_ | ⟨y, l⟩) h
      · rfl
      · exact ((head h).1.not_ge le_top).elim
    | succ n ih =>
      by_cases hx : x = ⊤
      · subst x
        exact ih ⊤ (by simp)
      obtain ⟨y, hxy, hdrop⟩ := pick x hx
      obtain ⟨l, hl, huniq⟩ := ih y (by have := hr hxy.1; omega)
      have hgood : good x (y :: l) := by
        refine ⟨hl.1, List.isChain_cons_cons.mpr ⟨hxy, hl.2.1⟩, ?_⟩
        cases l with
        | nil => exact List.IsChain.singleton _
        | cons w t => exact List.isChain_cons_cons.mpr ⟨hdrop _ (head hl).1, hl.2.2⟩
      refine ⟨_, hgood, ?_⟩
      rintro (_ | ⟨z, t⟩) ht
      · exact (hx (by simpa using ht.1)).elim
      · have hz : z = y := le_antisymm (compare hgood ht) (compare ht hgood)
        subst z
        rw [huniq t (tail ht)]
  exact build _ ⊥ le_rfl

section Flags
variable {F : Type} [Field F] {n : ℕ}
abbrev Space (F : Type) [Field F] (n : ℕ) := Submodule F (Fin n → F)

theorem filtration (d : Space F n → ℤ)
    (h : ∀ x y, d (x ⊓ y) + d (x ⊔ y) ≥ d x + d y)
    (hb : BddAbove (Set.range d)) :
    ∃! (flag : List (Submodule F (Fin n → F))),
      flag.head? = some ⊥ ∧ flag.getLast? = some ⊤ ∧
      (∀ i : ℕ, ∀ h : i + 1 < flag.length, flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h) < flag[i + 1]'h) ∧
      (∀ i : ℕ, ∀ h1 : i + 1 < flag.length, ∀ h2 : i + 2 < flag.length,
        let U := flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h1)
        let V := flag[i + 1]'h1
        let W := flag[i + 2]'h2
        ((d V - d U : ℚ) / ((Module.finrank F V - Module.finrank F U : ℕ) : ℚ)) >
        ((d W - d V : ℚ) / ((Module.finrank F W - Module.finrank F V : ℕ) : ℚ))) ∧
      (∀ i : ℕ, ∀ h1 : i + 1 < flag.length,
        let U := flag[i]'(Nat.lt_trans (Nat.lt_succ_self i) h1)
        let V := flag[i + 1]'h1
        ∀ X : Submodule F (Fin n → F), U < X → X ≤ V →
          ((d X - d U : ℚ) / ((Module.finrank F X - Module.finrank F U : ℕ) : ℚ)) ≤
          ((d V - d U : ℚ) / ((Module.finrank F V - Module.finrank F U : ℕ) : ℚ))) := by
  let r (x : Space F n) := Module.finrank F x
  let μ (x y : Space F n) := ((d y : ℚ) - d x) / ((r y : ℚ) - r x)
  let m (x y : Space F n) := ((d y : ℚ) - d x) / ((r y - r x : ℕ) : ℚ)
  let ss (x y : Space F n) := x < y ∧ ∀ z, x < z → z ≤ y → μ x z ≤ μ x y
  have he {x y : Space F n} (hxy : x < y) : m x y = μ x y := by
    unfold m μ
    rw [Nat.cast_sub (Submodule.finrank_lt_finrank_of_lt hxy).le]
  have hh := supermodular_chain (Space F n) r d Submodule.finrank_strictMono
    (fun x y => (add_comm _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq x y)) h hb
  obtain ⟨l,⟨hend,hstep,hslope⟩,uniq⟩ := hh
  let flag : List (Space F n) := ⊥ :: l
  have step (i) (hi : i+1 < flag.length) : ss flag[i] flag[i+1] :=
    List.isChain_iff_getElem.mp hstep i hi
  have zip (u : List (Space F n)) (i : ℕ)
      (hi : i < ((⊥ :: u).zipWith μ u).length) :
      ((⊥ :: u).zipWith μ u)[i] = μ
        ((⊥ :: u)[i]'(by simp only [List.length_zipWith,List.length_cons] at hi ⊢; omega))
        ((⊥ :: u)[i+1]'(by simp only [List.length_zipWith,List.length_cons] at hi ⊢; omega)) := by
    rw [List.getElem_zipWith,List.getElem_cons_succ]
  refine ⟨flag, ⟨rfl,hend,fun i hi => (step i hi).1,?_,?_⟩,?_⟩
  · intro i h1 h2
    have h3 : i+1 < ((⊥ :: l).zipWith μ l).length := by
      simp only [List.length_zipWith,List.length_cons]
      simp only [flag,List.length_cons] at h2
      omega
    have h4 := List.isChain_iff_getElem.mp hslope i h3
    change m flag[i] flag[i+1] > m flag[i+1] flag[i+2]
    rw [he (step i h1).1,he (step (i+1) h2).1]
    change ((⊥ :: l).zipWith μ l)[i] > ((⊥ :: l).zipWith μ l)[i+1] at h4
    rw [zip, zip] at h4
    exact h4
  · intro i h1 U V X hX hXV
    change m flag[i] X ≤ m flag[i] flag[i+1]
    rw [he hX,he (step i h1).1]
    exact (step i h1).2 _ hX hXV
  · rintro (_ | ⟨x,u⟩) ⟨hhead,hlast,hinc,hsl,hss⟩
    · simp at hhead
    obtain rfl : x = ⊥ := by simpa using hhead
    suffices u = l from congrArg (List.cons ⊥) this
    apply uniq
    refine ⟨hlast, List.isChain_iff_getElem.mpr ?_,List.isChain_iff_getElem.mpr ?_⟩
    · intro i hi
      refine ⟨hinc i hi,?_⟩
      intro X hX hXV
      have h' := hss i hi X hX hXV
      change m _ _ ≤ m _ _ at h'
      rw [he hX,he (hinc i hi)] at h'
      exact h'
    · intro i hi
      have h2 : i+2 < (⊥ :: u).length := by
        simp only [List.length_zipWith,List.length_cons] at hi ⊢
        omega
      have h1 := Nat.lt_trans (Nat.lt_succ_self _) h2
      have h' := hsl i h1 h2
      change m (⊥ :: u)[i] (⊥ :: u)[i+1] > m (⊥ :: u)[i+1] (⊥ :: u)[i+2] at h'
      rw [he (hinc i h1),he (hinc (i+1) h2)] at h'
      change ((⊥ :: u).zipWith μ u)[i] > ((⊥ :: u).zipWith μ u)[i+1]
      rw [zip,zip]
      exact h'
end Flags
end AdelicHN

/-! ## Finite-dimensionality from common support -/

namespace AdelicHN
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

theorem cuspSpan
    (G_F K : Subgroup (GeneralLinearGroup (Fin n) R))
    (scalarGL : Rˣ →* GeneralLinearGroup (Fin n) R) (ω : Rˣ →* ℂˣ) :
    let G := GeneralLinearGroup (Fin n) R
    let Z_A := scalarGL.range
    let isCusp : (G → ℂ) → Prop := fun f =>
      (∀ γ ∈ G_F, ∀ g : G, f (γ * g) = f g) ∧
      (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
      (∀ z : Rˣ, ∀ g : G, f (scalarGL z * g) = (ω z : ℂ) * f g) ∧
      (∀ r : ℕ, 1 ≤ r → r < n →
        let N_r : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, i ≠ j → ¬ (i.1 < r ∧ r ≤ j.1) → u.val i j = 0) }
        let N_rF : Subgroup N_r := G_F.comap N_r.subtype
        ∀ g : G,
          let H_g : Subgroup N_r := N_rF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N_r.subtype)
          ∀ S : Finset (N_r ⧸ H_g), (∀ x : N_r ⧸ H_g, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
    (∃ B_fin : Finset G, ∀ f : G → ℂ, isCusp f → ∀ g : G, f g ≠ 0 → ∃ γ ∈ G_F, ∃ z ∈ Z_A, ∃ b ∈ B_fin, ∃ h ∈ K, g = γ * z * b * h) →
    (∃ m : ℕ, ∃ basis : Fin m → (G → ℂ), (∀ i, isCusp (basis i)) ∧
      ∀ f : G → ℂ, isCusp f → ∃ c : Fin m → ℂ, ∀ g : G, f g = Finset.sum Finset.univ (fun i => c i * basis i g)) := by
  classical
  intro G Z_A isCusp covered
  obtain ⟨S,hS⟩ := covered
  let C : Submodule ℂ (G → ℂ) :=
    { add_mem' := by
        intro f g hf hg
        change isCusp f at hf
        change isCusp g at hg
        refine ⟨fun a ha x => ?_, fun a ha x => ?_, fun a x => ?_, ?_⟩
        · exact congrArg₂ (· + ·) (hf.1 a ha x) (hg.1 a ha x)
        · exact congrArg₂ (· + ·) (hf.2.1 a ha x) (hg.2.1 a ha x)
        · simp only [Pi.add_apply]
          rw [hf.2.2.1 a x, hg.2.2.1 a x, mul_add]
        · intro r hr hr' N NF x H T hT
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          rw [hf.2.2.2 r hr hr' x T hT,
            hg.2.2.2 r hr hr' x T hT, add_zero]
      carrier := {f | isCusp f}
      zero_mem' := by
        refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
        · intros
          simp
        · intros
          simp
      smul_mem' := by
        intro c f hf
        change isCusp f at hf
        refine ⟨fun a ha x => ?_, fun a ha x => ?_, fun a x => ?_, ?_⟩
        · exact congrArg (c * ·) (hf.1 a ha x)
        · exact congrArg (c * ·) (hf.2.1 a ha x)
        · simp only [Pi.smul_apply, smul_eq_mul]
          rw [hf.2.2.1 a x, mul_left_comm c]
        · intro r hr hr' N NF x H T hT
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [hf.2.2.2 r hr hr' x T hT,
            mul_zero] }
  let res : C →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f x => f.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective res := by
    apply (injective_iff_map_eq_zero res).mpr
    intro f hf
    apply Subtype.ext
    funext x
    change f.val x = 0
    by_contra hx
    have cf : isCusp f.val := f.property
    obtain ⟨γ,hγ,_,⟨z,rfl⟩,b,hb,h,hh,rfl⟩ := hS _ cf x hx
    have hz : f.val b = 0 := congrFun hf ⟨b,hb⟩
    apply hx
    rw [cf.2.1 _ hh,mul_assoc,cf.1 _ hγ,cf.2.2.1,hz,mul_zero]
  let _ : FiniteDimensional ℂ C := FiniteDimensional.of_injective res inj
  let β := Module.finBasis ℂ C
  refine ⟨_,fun i => (β i).val,fun i => (β i).property,?_⟩
  intro f hf
  let x : C := ⟨f,hf⟩
  refine ⟨fun i => β.repr x i,fun g => ?_⟩
  have e := congrArg (fun y : C => C.subtype y g) (β.sum_repr x).symm
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  exact e

end AdelicHN

/-! ## Integral local bases from maximal minors -/

namespace AdelicHN
open Matrix
open scoped Matrix WithZero
variable {K : Type} [Field K] {n d : ℕ}

theorem minorExpansion (L : Matrix (Fin d) (Fin n) K) (A : Matrix (Fin n) (Fin d) K) :
    (L * A).det = ∑ r : Fin d → Fin n, (∏ i, L i (r i)) * (A.submatrix r id).det := by
  let D := (detRowAlternating : (Fin d → K) [⋀^Fin d]→ₗ[K] K).toMultilinearMap
  have h : (L * A : Matrix _ _ K) = Matrix.of fun i => ∑ j, L i j • A j := by
    ext i k
    simp only [Matrix.mul_apply, of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h]
  change D (fun i => ∑ j, L i j • A j) = _
  rw [D.map_sum (α := fun _ => Fin n) (fun i j => L i j • A j)]
  apply Finset.sum_congr rfl
  intro r _
  exact D.map_smul_univ _ (A.submatrix r id)

theorem minorNonzero (A : Matrix (Fin n) (Fin d) K) (L : Matrix (Fin d) (Fin n) K)
    (h : L * A = 1) : ∃ r : Fin d → Fin n, (A.submatrix r id).det ≠ 0 := by
  by_contra! bad
  have z := minorExpansion L A
  simp [h,bad] at z

theorem pivotDet (A : Matrix (Fin n) (Fin d) K) (r : Fin d → Fin n)
    (B : Matrix (Fin d) (Fin d) K) (hb : B * A.submatrix r id = 1)
    (i : Fin n) (j : Fin d) :
    (A.submatrix (Function.update r j i) id).det = (A * B) i j * (A.submatrix r id).det := by
  let M := A.submatrix r id
  have he : A.submatrix (Function.update r j i) id =
      M.updateRow j (∑ k, (A * B) i k • M k) := by
    ext x y
    by_cases hx : x = j
    · subst x
      have e : A * B * M = A := by rw [Matrix.mul_assoc,hb,Matrix.mul_one]
      have ee := congrArg (fun P : Matrix (Fin n) (Fin d) K => P i y) e
      simp only [Matrix.submatrix_apply, Function.update_self, id_eq, Matrix.updateRow_self,
        Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
      exact ee.symm
    · rw [Matrix.updateRow_ne hx]
      simp [M,hx]
  rw [he,det_updateRow_sum]
  rfl


variable (v : Valuation K ℤᵐ⁰)

def adapted (A : Matrix (Fin n) (Fin d) K) (B : GL (Fin d) K) : Prop :=
  ∀ y : Fin d → K, (∀ i, (A *ᵥ (B.val *ᵥ y)) i ∈ v.valuationSubring) ↔
    ∀ j, y j ∈ v.valuationSubring

lemma integralVec {A : Matrix (Fin n) (Fin d) K} (h : ∀ i j, A i j ∈ v.valuationSubring)
    {u : Fin d → K} (hu : ∀ j, u j ∈ v.valuationSubring) (i : Fin n) :
    (A *ᵥ u) i ∈ v.valuationSubring :=
  by
    change (∑ j, A i j * u j) ∈ v.valuationSubring.toSubring
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (h i j) (hu j)

lemma integralDet {A : Matrix (Fin d) (Fin d) K} (h : ∀ i j, A i j ∈ v.valuationSubring) :
    v A.det ≤ 1 := by
  let T : Matrix (Fin d) (Fin d) v.valuationSubring := Matrix.of fun i j => ⟨A i j,h i j⟩
  rw [← v.mem_valuationSubring_iff]
  have e : (T.det : K) = A.det := v.valuationSubring.toSubring.subtype.map_det T
  rw [← e]
  exact T.det.property

theorem adaptedExists (A : Matrix (Fin n) (Fin d) K) (L : Matrix (Fin d) (Fin n) K)
    (h : L * A = 1) : ∃ B : GL (Fin d) K, adapted v A B := by
  classical
  obtain ⟨s,hs⟩ := minorNonzero A L h
  have : Nonempty (Fin d → Fin n) := ⟨s⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin d → Fin n => v (A.submatrix r id).det) Finset.univ_nonempty
  have pos : 0 < v (A.submatrix r id).det :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hs)) (hr s (Finset.mem_univ _))
  let M := GeneralLinearGroup.mkOfDetNeZero (A.submatrix r id)
    (v.ne_zero_iff.mp pos.ne')
  refine ⟨M⁻¹,fun y => ⟨?_,?_⟩⟩
  · intro hy j
    have hj := hy (r j)
    change (M.val *ᵥ (M.inv *ᵥ y)) j ∈ v.valuationSubring at hj
    rwa [mulVec_mulVec, M.val_inv, one_mulVec] at hj
  · intro hy
    rw [mulVec_mulVec]
    refine integralVec v (fun i j => ?_) hy
    rw [v.mem_valuationSubring_iff,← mul_le_mul_iff_left₀ pos,one_mul]
    have e := hr (Function.update r j i) (Finset.mem_univ _)
    rw [pivotDet A r M.inv M.inv_val i j,map_mul] at e
    exact e

lemma adapted_le {A : Matrix (Fin n) (Fin d) K} {B C : GL (Fin d) K}
    (hb : adapted v A B) (hc : adapted v A C) :
    v B.val.det ≤ v C.val.det := by
  have he : ∀ i j, (C.inv * B.val) i j ∈ v.valuationSubring := by
    intro i j
    let y : Fin d → K := Pi.single j 1
    have hy : ∀ k, y k ∈ v.valuationSubring := by
      intro k
      by_cases h : k = j <;> simp [y,h]
    have hi := (hc ((C.inv * B.val) *ᵥ y)).mp (by
      rw [mulVec_mulVec y C.val,← Matrix.mul_assoc,C.val_inv,Matrix.one_mul]
      exact (hb y).mpr hy) i
    simpa [y, Matrix.mulVec_single_one] using hi
  have hh := integralDet v he
  calc
    v B.val.det = v (C.val * (C.inv * B.val)).det := by
      rw [← Matrix.mul_assoc, C.val_inv,Matrix.one_mul]
    _ ≤ v C.val.det := by
      rw [det_mul,map_mul]
      exact mul_le_of_le_one_right zero_le hh

theorem adapted_eq {A : Matrix (Fin n) (Fin d) K} {B C : GL (Fin d) K}
    (hb : adapted v A B) (hc : adapted v A C) :
    v B.val.det = v C.val.det :=
  le_antisymm (adapted_le v hb hc) (adapted_le v hc hb)

end AdelicHN

/-! ## Local bases in the original coordinates -/

namespace AdelicHN
open Matrix Module
open scoped Matrix WithZero
noncomputable section
variable {F K : Type} [Field F] [Field K] {n d : ℕ} {W : Space F n}
variable (b : Basis (Fin d) F W) (f : F →+* K)

def cols : Matrix (Fin n) (Fin d) F := Matrix.of fun i j => (b j).val i

def retract : Matrix (Fin d) (Fin n) F :=
  LinearMap.toMatrix (Pi.basisFun F (Fin n)) b
    (W.subtype.exists_leftInverse_of_injective W.ker_subtype).choose

theorem retract_cols : retract b * cols b = 1 := by
  have he : cols b = LinearMap.toMatrix b (Pi.basisFun F (Fin n)) W.subtype := by
    ext i j
    simp [cols,LinearMap.toMatrix_apply]
  unfold retract
  rw [he,← LinearMap.toMatrix_comp,
    (W.subtype.exists_leftInverse_of_injective W.ker_subtype).choose_spec,LinearMap.toMatrix_id]

variable (g : GL (Fin n) K)

def chart := g.inv * (cols b).map f

theorem leftChart : ((retract b).map f * g.val) * chart b f g = 1 := by
  unfold chart
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ g.val, g.val_inv,Matrix.mul_one,
    ← Matrix.map_mul, retract_cols,Matrix.map_one _ (map_zero f) (map_one f)]

variable (v : Valuation K ℤᵐ⁰)

def localFrame (B : GL (Fin d) K) : Prop :=
  ∀ y : Fin d → K,
    (∃ u : Fin n → v.valuationSubring,
      Matrix.mulVec g.val (fun i => (u i : K)) =
        fun i => Finset.sum Finset.univ (fun j : Fin d => (Matrix.mulVec B.val y j) * f ((b j).1 i))) ↔
    (∀ j : Fin d, y j ∈ v.valuationSubring)

lemma localFrame_iff (B : GL (Fin d) K) :
    localFrame b f g v B ↔ adapted v (chart b f g) B := by
  unfold localFrame adapted
  apply forall_congr'
  intro y
  apply iff_congr _ Iff.rfl
  have E : (fun i => ∑ j : Fin d, (B.val *ᵥ y) j * f ((b j).1 i)) =
      (cols b).map f *ᵥ (B.val *ᵥ y) := by
    funext i
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [E]
  constructor
  · rintro ⟨u,hu⟩
    unfold chart
    rw [← mulVec_mulVec,← hu, mulVec_mulVec _ g.inv g.val,g.inv_val,one_mulVec]
    exact fun i => (u i).property
  · intro hy
    refine ⟨fun i => ⟨_,hy i⟩,?_⟩
    change g.val *ᵥ (chart b f g *ᵥ (B.val *ᵥ y)) = _
    unfold chart
    rw [mulVec_mulVec,← Matrix.mul_assoc,g.val_inv,Matrix.one_mul]

theorem frameExists : ∃ B : GL (Fin d) K, ∃ c : ℤ, localFrame b f g v B ∧
    v B.val.det = WithZero.exp (-c) := by
  obtain ⟨B,hB⟩ := adaptedExists v _ _ (leftChart b f g)
  have hn : v B.val.det ≠ 0 := v.ne_zero_iff.mpr (GeneralLinearGroup.det B).ne_zero
  refine ⟨B, -(v B.val.det).log,(localFrame_iff b f g v B).mpr hB,?_⟩
  rw [neg_neg,WithZero.exp_log hn]

theorem frameUnique {B C : GL (Fin d) K} {c c' : ℤ}
    (hb : localFrame b f g v B) (hc : localFrame b f g v C)
    (eb : v B.val.det = WithZero.exp (-c)) (ec : v C.val.det = WithZero.exp (-c')) :
    c = c' := by
  have h := adapted_eq v ((localFrame_iff b f g v B).mp hb) ((localFrame_iff b f g v C).mp hc)
  rw [eb,ec,WithZero.exp_inj] at h
  exact neg_injective h

end
end AdelicHN

/-! ## Uniqueness of degree -/

namespace AdelicHN
open Matrix Module IsDedekindDomain
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  {n d : ℕ}

abbrev Adele (R S F : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] :=
  FiniteAdeleRing R F × (∀ w : HeightOneSpectrum S, w.adicCompletion F)

def placeFin (v : HeightOneSpectrum R) : Adele R S F →+* v.adicCompletion F where
  toFun a := a.1 v
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def placeInf (w : HeightOneSpectrum S) : Adele R S F →+* w.adicCompletion F where
  toFun a := a.2 w
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (resDegFin : HeightOneSpectrum R → ℕ) (resDegInf : HeightOneSpectrum S → ℕ)

def DegreeSpec (degOf : GL (Fin n) (Adele R S F) → Space F n → ℤ) : Prop :=
  let A := Adele R S F
  let G := GL (Fin n) A
  let FinP := HeightOneSpectrum R
  let InfP := HeightOneSpectrum S
  (∀ (g : G) (W : Submodule F (Fin n → F)) (d : ℕ) (b : Module.Basis (Fin d) F W),
    ∀ (Bfin : ∀ v : FinP, Matrix.GeneralLinearGroup (Fin d) (v.adicCompletion F))
      (Binf : ∀ w : InfP, Matrix.GeneralLinearGroup (Fin d) (w.adicCompletion F))
      (cfin : FinP → ℤ) (cinf : InfP → ℤ),
      (∀ v : FinP, ∀ y : Fin d → v.adicCompletion F,
        (∃ u : Fin n → v.adicCompletionIntegers F,
          Matrix.mulVec (g.val.map (fun a : A => a.1 v)) (fun i => (u i : v.adicCompletion F)) =
            fun i => Finset.sum Finset.univ (fun j : Fin d => (Matrix.mulVec (Bfin v).val y j) * algebraMap F (v.adicCompletion F) ((b j).1 i))) ↔
        (∀ j : Fin d, y j ∈ v.adicCompletionIntegers F)) →
      (∀ w : InfP, ∀ y : Fin d → w.adicCompletion F,
        (∃ u : Fin n → w.adicCompletionIntegers F,
          Matrix.mulVec (g.val.map (fun a : A => a.2 w)) (fun i => (u i : w.adicCompletion F)) =
            fun i => Finset.sum Finset.univ (fun j : Fin d => (Matrix.mulVec (Binf w).val y j) * algebraMap F (w.adicCompletion F) ((b j).1 i))) ↔
        (∀ j : Fin d, y j ∈ w.adicCompletionIntegers F)) →
      (∀ v : FinP, Valued.v (Matrix.det (Bfin v).val) = WithZero.exp (-(cfin v))) →
      (∀ w : InfP, Valued.v (Matrix.det (Binf w).val) = WithZero.exp (-(cinf w))) →
      degOf g W = -(∑' v : FinP, (resDegFin v : ℤ) * cfin v) - (∑' w : InfP, (resDegInf w : ℤ) * cinf w))

theorem degreeUnique {D E : GL (Fin n) (Adele R S F) → Space F n → ℤ}
    (hD : DegreeSpec resDegFin resDegInf D) (hE : DegreeSpec resDegFin resDegInf E) :
    E = D := by
  classical
  funext g W
  let b := Module.finBasis F W
  choose Bfin cfin hf ef using fun v : HeightOneSpectrum R =>
    frameExists b (algebraMap F (v.adicCompletion F)) (GeneralLinearGroup.map (placeFin v) g) Valued.v
  choose Binf cinf hi ei using fun w : HeightOneSpectrum S =>
    frameExists b (algebraMap F (w.adicCompletion F)) (GeneralLinearGroup.map (placeInf w) g) Valued.v
  exact (hE g W _ b Bfin Binf cfin cinf hf hi ef ei).trans
    (hD g W _ b Bfin Binf cfin cinf hf hi ef ei).symm

end
end AdelicHN

/-! ## Change of basis and finite support -/

namespace AdelicHN
open Matrix Module IsDedekindDomain
open scoped Matrix WithZero
noncomputable section
variable {F K : Type} [Field F] [Field K] {n d : ℕ} {W : Space F n}
variable (b b' : Basis (Fin d) F W) (f : F →+* K) (g : GL (Fin n) K) (v : Valuation K ℤᵐ⁰)

def changeBasis : GL (Fin d) F :=
  ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩

lemma change_cols : cols b * (changeBasis b b').val = cols b' := by
  ext i j
  have he := congrArg (fun x : W => W.subtype x i) (b.sum_toMatrix_smul_self b' j)
  simp only [map_sum, map_smul, Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans he

def cost := (frameExists b f g v).choose_spec.choose

theorem cost_spec : ∃ B : GL (Fin d) K, localFrame b f g v B ∧
    v B.val.det = WithZero.exp (-(cost b f g v)) :=
  ⟨_,(frameExists b f g v).choose_spec.choose_spec⟩

lemma cost_eq (B : GL (Fin d) K) (hb : adapted v (chart b f g) B) :
    cost b f g v = -(v B.val.det).log := by
  obtain ⟨C,hc,e⟩ := cost_spec b f g v
  rw [← adapted_eq v ((localFrame_iff b f g v C).mp hc) hb,e,WithZero.log_exp,neg_neg]

lemma cost_change : cost b' f g v = cost b f g v + (v (f (changeBasis b b').val.det)).log := by
  obtain ⟨B,hb,eb⟩ := cost_spec b f g v
  let T := GeneralLinearGroup.map f (changeBasis b b')
  have he : chart b' f g = chart b f g * T.val := by
    unfold chart
    rw [← change_cols b b',Matrix.map_mul,Matrix.mul_assoc]
    rfl
  have ht : adapted v (chart b' f g) (T⁻¹ * B) := by
    have h : chart b' f g * (T⁻¹ * B).val = chart b f g * B.val := by
      rw [he]
      change chart b f g * T.val * (T.inv * B.val) = _
      rw [Matrix.mul_assoc,← Matrix.mul_assoc T.val,T.val_inv,Matrix.one_mul]
    intro y
    rw [mulVec_mulVec,h,← mulVec_mulVec]
    exact (localFrame_iff b f g v B).mp hb y
  have hn (U : GL (Fin d) K) : v U.val.det ≠ 0 := v.ne_zero_iff.mpr (GeneralLinearGroup.det U).ne_zero
  have hh : T.val.det = f (changeBasis b b').val.det := (f.map_det _).symm
  rw [cost_eq b' f g v _ ht,cost_eq b f g v B ((localFrame_iff b f g v B).mp hb), ← hh]
  have hinv : v T.inv.det = (v T.val.det)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← det_mul,T.inv_val,det_one,map_one]
  change -(v (T.inv * B.val).det).log = _
  rw [det_mul,map_mul,WithZero.log_mul (show v T.inv.det ≠ 0 from hn T⁻¹) (hn B),hinv,WithZero.log_inv]
  omega

lemma cost_good (hi : ∀ i j, chart b f g i j ∈ v.valuationSubring)
    (hr : ∀ i j, ((retract b).map f * g.val) i j ∈ v.valuationSubring) :
    cost b f g v = 0 := by
  have hz : adapted v (chart b f g) 1 := by
    intro y
    change (∀ i, (chart b f g *ᵥ ((1 : Matrix (Fin d) (Fin d) K) *ᵥ y)) i ∈ _) ↔ _
    rw [one_mulVec]
    refine ⟨fun hy => ?_,fun hy => integralVec v hi hy⟩
    have he := integralVec v hr hy
    rwa [mulVec_mulVec,leftChart,one_mulVec] at he
  rw [cost_eq b f g v _ hz]
  change -(v (1 : Matrix (Fin d) (Fin d) K).det).log = 0
  rw [det_one,map_one,WithZero.log_one,neg_zero]

open Filter
variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def atFin (a : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum R) :=
  cost b (algebraMap F (p.adicCompletion F)) (GeneralLinearGroup.map (placeFin p) a) Valued.v

def atInf (a : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum S) :=
  cost b (algebraMap F (p.adicCompletion F)) (GeneralLinearGroup.map (placeInf p) a) Valued.v

lemma cofiniteMatrix {m : ℕ} (A : Matrix (Fin m) (Fin d) (FiniteAdeleRing R F)) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite, ∀ i j, A i j p ∈ p.adicCompletionIntegers F :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (A i j).cofinite_mem_adicCompletionIntegers

def diag (R S : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] : F →+* Adele R S F :=
  RingHom.prod (FiniteAdeleRing.algebraMap R F)
    (RingHom.pi (fun p : HeightOneSpectrum S => (algebraMap F (p.adicCompletion F))))

theorem cost_finite (a : GL (Fin n) (Adele R S F)) : (Function.support (atFin b a)).Finite := by
  let φ := diag (F := F) R S
  let A := a.inv * (cols b).map φ
  let L := (retract b).map φ * a.val
  change ∀ᶠ p in cofinite, atFin b a p = 0
  filter_upwards [cofiniteMatrix (A.map Prod.fst),cofiniteMatrix (L.map Prod.fst)] with p ha hl
  apply cost_good
  · have hh : A.map (placeFin p) = chart b (algebraMap F (p.adicCompletion F))
        (GeneralLinearGroup.map (placeFin p) a) := by
      unfold A chart
      rw [Matrix.map_mul]
      rfl
    rw [← hh]
    exact ha
  · have hh : L.map (placeFin p) = (retract b).map (algebraMap F (p.adicCompletion F)) *
        (GeneralLinearGroup.map (placeFin p) a).val := by
      unfold L
      rw [Matrix.map_mul]
      rfl
    rw [← hh]
    exact hl

end
end AdelicHN

/-! ## The places at infinity -/

namespace AdelicHN
open IsDedekindDomain

theorem finitePlacesOverLocalRing {V S : Type} [CommRing V] [IsLocalRing V] [CommRing S]
    [IsDedekindDomain S] (f : V →+* S) (hf : f.IsIntegral)
    (x : V) (hx : x ∈ IsLocalRing.maximalIdeal V) (hfx : f x ≠ 0) :
    Finite (HeightOneSpectrum S) := by
  have hI : Ideal.span ({f x} : Set S) ≠ 0 := by
    simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using hfx
  apply Set.finite_univ_iff.mp
  apply (Ideal.finite_factors hI).subset
  intro p _
  have hp := IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf p.asIdeal)
  rw [← hp] at hx
  exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))

theorem infFinite {k F : Type} [Field k] [Field F] [Algebra (RatFunc k) F]
    [DecidableEq (RatFunc k)] (S : Subring F) [IsDedekindDomain S]
    (hS : ∀ x : F, x ∈ S ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) :
    Finite (HeightOneSpectrum S) := by
  let v := RatFunc.inftyValuation k
  let V := v.valuationSubring
  let f : V →+* S := (algebraMap V F).codRestrict S
    (fun a => (hS _).mpr isIntegral_algebraMap)
  have hf : f.IsIntegral := by
    let _ := f.toAlgebra
    have : IsScalarTower V S F := IsScalarTower.of_algebraMap_eq' rfl
    intro y
    exact IsIntegral.tower_bot (R := V) (B := F) Subtype.val_injective ((hS y).mp y.property)
  have h : v (1 / RatFunc.X) < 1 := by
    rw [RatFunc.inftyValuation.X_inv,WithZero.exp_lt_one_iff]
    decide
  let x : V := ⟨1 / RatFunc.X,h.le⟩
  apply finitePlacesOverLocalRing f hf x ((v.mem_maximalIdeal_iff).mpr h)
  change f x ≠ 0
  intro e
  have e' : algebraMap (RatFunc k) F (1 / RatFunc.X) = 0 := congrArg Subtype.val e
  simp [RatFunc.X_ne_zero] at e'


end AdelicHN

/-! ## Degrees from the product formula -/

namespace AdelicHN
open Matrix Module IsDedekindDomain
open scoped Matrix WithZero
noncomputable section
variable {F : Type} [Field F] {n d : ℕ} {W : Space F n}
variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
variable (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ)

def princ (x : F) (p : HeightOneSpectrum R) :=
  (Valued.v (algebraMap F (p.adicCompletion F) x)).log

def total (x : F) := ∑' p : HeightOneSpectrum R, (q p : ℤ) * princ x p

def ProductFormula (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F]
    [IsFractionRing S F] : Prop := ∀ x : F, x ≠ 0 → total q x + total t x = 0

def amount (b : Basis (Fin d) F W) (g : GL (Fin n) (Adele R S F)) :=
  -(∑' p, (q p : ℤ) * atFin b g p) - (∑' p, (t p : ℤ) * atInf b g p)

def degree (g : GL (Fin n) (Adele R S F)) (W : Space F n) :=
  amount q t (Module.finBasis F W) g

lemma finitePrinc (x : F) (hx : x ≠ 0) :
    Function.HasFiniteSupport (princ (R := R) x) := by
  change ∀ᶠ p : HeightOneSpectrum R in Filter.cofinite, princ x p = 0
  filter_upwards [(FiniteAdeleRing.algebraMap R F x).cofinite_mem_adicCompletionIntegers,
    (FiniteAdeleRing.algebraMap R F x⁻¹).cofinite_mem_adicCompletionIntegers] with p h1 h2
  let f := algebraMap F (p.adicCompletion F)
  change Valued.v (f x) ≤ 1 at h1
  change Valued.v (f x⁻¹) ≤ 1 at h2
  have h3 : 1 ≤ Valued.v (f x) := by
    calc
      1 = Valued.v (f x) * Valued.v (f x⁻¹) := by
        rw [← map_mul,← map_mul,mul_inv_cancel₀ hx,map_one,map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le h2
  unfold princ
  rw [le_antisymm h1 h3,WithZero.log_one]

lemma changeSum {ι : Type} (w : ι → ℕ) (a b c : ι → ℤ)
    (ha : Function.HasFiniteSupport a) (hc : Function.HasFiniteSupport c)
    (h : ∀ p, b p = a p + c p) :
    (∑' p, (w p : ℤ) * b p) = (∑' p, (w p : ℤ) * a p) + (∑' p, (w p : ℤ) * c p) := by
  simp only [h,mul_add]
  exact (summable_of_hasFiniteSupport (ha.mul_right (fun p => (w p : ℤ)))).tsum_add
    (summable_of_hasFiniteSupport (hc.mul_right (fun p => (w p : ℤ))))

variable [Finite (HeightOneSpectrum S)]
lemma amount_independent (hp : ProductFormula q t F)
    (b b' : Basis (Fin d) F W) (g : GL (Fin n) (Adele R S F)) :
    amount q t b g = amount q t b' g := by
  let x := (changeBasis b b').val.det
  have hx : x ≠ 0 := (GeneralLinearGroup.det (changeBasis b b')).ne_zero
  have he := hp x hx
  unfold total at he
  unfold amount
  rw [changeSum q (atFin b g) (atFin b' g) (princ x) (cost_finite _ _) (finitePrinc x hx)
      (fun p => cost_change b b' _ _ _),
    changeSum t (atInf b g) (atInf b' g) (princ x) (Set.toFinite _) (finitePrinc x hx)
      (fun p => cost_change b b' _ _ _)]
  omega

set_option maxHeartbeats 800000 in
theorem degree_spec (hp : ProductFormula q t F) :
    DegreeSpec q t (degree (n := n) (F := F) q t) := by
  intro g W d b Bfin Binf cfin cinf hf hi ef ei
  have hf' : cfin = atFin b g := by
    funext p
    obtain ⟨B,hB,e⟩ := cost_spec b (algebraMap F (p.adicCompletion F))
      (GeneralLinearGroup.map (placeFin p) g) Valued.v
    exact frameUnique b (algebraMap F (p.adicCompletion F)) (GeneralLinearGroup.map (placeFin p) g)
      Valued.v (B := Bfin p) (C := B) (hf p) hB (ef p) e
  have hi' : cinf = atInf b g := by
    funext p
    obtain ⟨B,hB,e⟩ := cost_spec b (algebraMap F (p.adicCompletion F))
      (GeneralLinearGroup.map (placeInf p) g) Valued.v
    exact frameUnique b (algebraMap F (p.adicCompletion F)) (GeneralLinearGroup.map (placeInf p) g)
      Valued.v (B := Binf p) (C := B) (hi p) hB (ei p) e
  rw [hf', hi']
  have hd : d = finrank F W := by simpa using (finrank_eq_card_basis b).symm
  subst d
  exact amount_independent q t hp _ _ _

theorem degree_unique_exists (hp : ProductFormula q t F) :
    ∃! D : GL (Fin n) (Adele R S F) → Space F n → ℤ, DegreeSpec q t D :=
  ⟨degree q t, degree_spec q t hp, fun _ h => degreeUnique q t (degree_spec q t hp) h⟩

end
end AdelicHN

/-! ## Computing the weighted sum by the field norm -/

namespace AdelicHN
open IsDedekindDomain Module
open scoped WithZero nonZeroDivisors
noncomputable section

variable {R S F : Type} [CommRing S] [IsDedekindDomain S] [Field F] [Algebra S F] [IsFractionRing S F]

def weight (q : ℕ) (v : HeightOneSpectrum S) := Nat.log q (Nat.card (S ⧸ v.asIdeal))

lemma total_mul (w : HeightOneSpectrum S → ℕ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    total w (x*y) = total w x + total w y := by
  apply changeSum w _ _ _ (finitePrinc x hx) (finitePrinc y hy)
  intro p
  unfold princ
  rw [map_mul,map_mul,WithZero.log_mul]
  · exact Valued.v.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap F (p.adicCompletion F)).injective).mpr hx)
  · exact Valued.v.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap F (p.adicCompletion F)).injective).mpr hy)

theorem intTotal (F : Type) [Field F] [Algebra S F] [IsFractionRing S F]
    {q : ℕ} (hq : 1 < q) [Infinite S]
    (hpow : ∀ I : Ideal S, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q ^ m)
    {x : S} (hx : x ≠ 0) :
    total (weight (S := S) q) (algebraMap S F x) =
      -(Nat.log q (Ideal.absNorm (Ideal.span ({x} : Set S))) : ℤ) := by
  classical
  let I : Ideal S := Ideal.span {x}
  have hI : I ≠ 0 := by simpa [I] using hx
  let m := fun p : HeightOneSpectrum S => (Associates.mk p.asIdeal).count (Associates.mk I).factors
  let s := (Filter.eventually_cofinite.mp (Associates.finite_factors hI)).toFinset
  have out (p : HeightOneSpectrum S) (hp : p ∉ s) : m p = 0 := by
    simpa [s,m] using hp
  have hprod : (∏ p ∈ s, p.asIdeal ^ m p) = I := by
    have H := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := s) (by
      intro p hp
      by_contra h
      apply hp
      change p.asIdeal ^ m p = 1
      rw [out p h,pow_zero])] at H
    exact H
  have card (p : HeightOneSpectrum S) : p.asIdeal.absNorm = q ^ weight q p := by
    obtain ⟨a,ha⟩ := hpow p.asIdeal p.ne_bot
    unfold weight
    rw [← Ideal.absNorm_eq_natCard,ha,Nat.log_pow hq]
  have hm : I.absNorm = q ^ (∑ p ∈ s, weight q p * m p) := by
    rw [← hprod,map_prod,Finset.prod_congr rfl (g := fun p => q ^ (weight q p * m p))
      (fun p _ => by rw [map_pow,card,pow_mul]), Finset.prod_pow_eq_pow_sum]
  have ev (p : HeightOneSpectrum S) :
      princ (algebraMap S F x) p = -(m p : ℤ) := by
    change (Valued.v ((algebraMap S F x : F) : p.adicCompletion F)).log = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe, HeightOneSpectrum.valuation_of_algebraMap,
      p.intValuation_if_neg hx,WithZero.log_exp]
  change (∑' p : HeightOneSpectrum S, (weight q p : ℤ) * princ (algebraMap S F x) p) =
    -(Nat.log q I.absNorm : ℤ)
  rw [tsum_eq_sum (s := s) (by
    intro p hp
    rw [ev,out p hp]
    simp),hm,Nat.log_pow hq,Nat.cast_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [ev,mul_neg,Nat.cast_mul]

variable [CommRing R] [IsDedekindDomain R] [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]
  [Infinite R] [Infinite S]

theorem normCard (R : Type) [CommRing R] [IsDedekindDomain R] [Infinite R]
    [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]
    (I : Ideal S)
    (hsep : let _ := FractionRing.liftAlgebra R (FractionRing S)
            Algebra.IsSeparable (FractionRing R) (FractionRing S)) :
    (Ideal.relNorm R I).absNorm = I.absNorm := by
  classical
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing S) := hsep
  by_cases hI : I = ⊥
  · simp [hI]
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI,finprod_def,
    dite_eq_left (Ideal.hasFiniteMulSupport hI),map_prod,map_prod,map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  let P := p.asIdeal.under R
  have : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal p.asIdeal
  rw [HeightOneSpectrum.maxPowDividing,map_pow,map_pow,map_pow,
    Ideal.relNorm_eq_pow_of_isMaximal p.asIdeal P,map_pow,Ideal.absNorm_pow_inertiaDeg P p.asIdeal]


end
noncomputable section
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [IsPrincipalIdealRing R]
  [Infinite R] [Field K] [Field F]
  [Algebra R K] [IsFractionRing R K]
  [Algebra K F] [Algebra R F] [IsScalarTower R K F]
  [FiniteDimensional K F] [Algebra.IsSeparable K F]


set_option maxHeartbeats 800000 in
theorem residuePowers (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S F]
    [IsFractionRing S F] [IsScalarTower R S F] [IsIntegralClosure S R F]
    {q : ℕ} (phi : K → ℤ)
    (hbase : ∀ r : R, r ≠ 0 → ∃ m : ℕ, (Ideal.span ({r} : Set R)).absNorm = q ^ m ∧
      phi (algebraMap R K r) = m)
    (I : Ideal S) (hI : I ≠ ⊥) : ∃ m : ℕ, I.absNorm = q ^ m := by
  classical
  have inj : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have injS : Function.Injective (algebraMap R S) := by
    rw [IsScalarTower.algebraMap_eq R S F] at inj
    exact Function.Injective.of_comp inj
  have : Infinite S := Infinite.of_injective _ injS
  have : IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr injS
  have : IsNoetherian R S := IsIntegralClosure.isNoetherian R K F S
  have : Module.Finite R S := IsNoetherian.finite R S
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  have hsep : Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
    apply Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv R K).symm.toRingEquiv
      (FractionRing.algEquiv S F).symm.toRingEquiv
    apply RingHom.ext
    intro a
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv R K).symm
      (FractionRing.algEquiv S F).symm a
  let J := Ideal.relNorm R I
  let r := Submodule.IsPrincipal.generator J
  have he : J = Ideal.span ({r} : Set R) := (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hr0 : r ≠ 0 := by
    intro h
    apply hI
    apply (Ideal.relNorm_eq_bot_iff (R := R)).mp
    change J = ⊥
    rw [he,Ideal.span_singleton_eq_bot.mpr h]
  obtain ⟨m,h1,_⟩ := hbase r hr0
  exact ⟨m, (normCard R I hsep).symm.trans (congrArg Ideal.absNorm he |>.trans h1)⟩

set_option maxHeartbeats 800000 in
theorem total_formula (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S F]
    [IsFractionRing S F] [IsScalarTower R S F] [IsIntegralClosure S R F]
    {q : ℕ} (hq : 1 < q) (phi : K → ℤ)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → phi (x*y) = phi x + phi y)
    (hbase : ∀ r : R, r ≠ 0 → ∃ m : ℕ, (Ideal.span ({r} : Set R)).absNorm = q ^ m ∧
      phi (algebraMap R K r) = m)
    {z : F} (hz : z ≠ 0) :
    total (weight (S := S) q) z = -phi (Algebra.norm K z) := by
  classical
  have inj : Function.Injective (algebraMap R F) := by
    rw [IsScalarTower.algebraMap_eq R K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have injS : Function.Injective (algebraMap R S) := by
    rw [IsScalarTower.algebraMap_eq R S F] at inj
    exact Function.Injective.of_comp inj
  have : Infinite S := Infinite.of_injective _ injS
  have : IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr injS
  have : IsNoetherian R S := IsIntegralClosure.isNoetherian R K F S
  have : Module.Finite R S := IsNoetherian.finite R S
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  have hsep : Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
    apply Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv R K).symm.toRingEquiv
      (FractionRing.algEquiv S F).symm.toRingEquiv
    apply RingHom.ext
    intro a
    exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv R K).symm
      (FractionRing.algEquiv S F).symm a
  have hpow := residuePowers (F := F) S phi hbase
  have integral (x : S) (hx : x ≠ 0) :
      total (weight (S := S) q) (algebraMap S F x) = -phi (Algebra.norm K (algebraMap S F x)) := by
    have hx' : algebraMap S F x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hx
    have hn : Algebra.intNorm R S x ≠ 0 := by
      intro h
      apply (Algebra.norm_ne_zero_iff.mpr hx' : Algebra.norm K (algebraMap S F x) ≠ 0)
      rw [← Algebra.algebraMap_intNorm (A := R) (L := F),h,map_zero]
    obtain ⟨m,hc,hv⟩ := hbase _ hn
    rw [intTotal F hq hpow hx, ← normCard R _ hsep, Ideal.relNorm_singleton,hc,Nat.log_pow hq,
        ← Algebra.algebraMap_intNorm (A := R),hv]
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective S z
  have hy' := nonZeroDivisors.ne_zero hy
  have hyF : algebraMap S F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hy'
  have hx : x ≠ 0 := by
    rintro rfl
    exact hz (by simpa using he.symm)
  have he' := (div_eq_iff hyF).mp he
  have e := integral x hx
  rw [he',total_mul _ hz hyF,integral y hy',map_mul,hm _ _ (Algebra.norm_ne_zero_iff.mpr hz)
    (Algebra.norm_ne_zero_iff.mpr hyF)] at e
  omega

end
end AdelicHN

/-! ## The product formula over a rational function field -/

namespace AdelicHN
open IsDedekindDomain Module
open scoped Polynomial WithZero nonZeroDivisors
noncomputable section

variable (k : Type) [Field k]

theorem polynomialPower [Fintype k] (x : k[X]) (hx : x ≠ 0) :
    ∃ m : ℕ, (Ideal.span ({x} : Set k[X])).absNorm = Fintype.card k ^ m ∧
      (algebraMap k[X] (RatFunc k) x).intDegree = m := by
  refine ⟨x.natDegree,?_, RatFunc.intDegree_polynomial⟩
  have h : FiniteDimensional k (k[X] ⧸ Ideal.span ({x} : Set k[X])) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hx).basis
  rw [Ideal.absNorm_eq_natCard,Module.natCard_eq_pow_finrank (K := k),
    Nat.card_eq_fintype_card,finrank_quotient_span_eq_natDegree]

variable [DecidableEq (RatFunc k)]
open WithZero
-- The value of X gives a generator. See also NyllGeometry, Places.Rational.Infinity.
lemma valueGroup_nontrivial :
    Nontrivial (MonoidWithZeroHom.valueGroup (.ofClass (RatFunc.inftyValuation k))) := by
  rw [Subgroup.nontrivial_iff_exists_ne_one]
  refine ⟨Units.mk0 (RatFunc.inftyValuation k RatFunc.X)
    (by rw [RatFunc.inftyValuation.X]; exact exp_ne_zero), ?_, ?_⟩
  · exact MonoidWithZeroHom.mem_valueGroup _ ⟨RatFunc.X, rfl⟩
  · rw [ne_eq, Units.ext_iff, Units.val_mk0, Units.val_one,RatFunc.inftyValuation.X, exp_eq_one]
    exact one_ne_zero

abbrev VR := (RatFunc.inftyValuation k).valuationSubring

lemma discrete_infty : IsDiscreteValuationRing (VR k) := by
  have := valueGroup_nontrivial k
  exact Valuation.valuationSubring_isDiscreteValuationRing _

def uniform : VR k := ⟨1 / RatFunc.X, by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X_inv, WithZero.exp_le_one_iff]
  decide⟩

lemma infinite_infty : Infinite (VR k) := by
  apply Infinite.of_injective (fun n : ℕ => (uniform k)^n)
  intro a b h
  have ht := congrArg (fun z : VR k => RatFunc.inftyValuation k (z : RatFunc k)) h
  change RatFunc.inftyValuation k ((1 / RatFunc.X)^a) = RatFunc.inftyValuation k ((1 / RatFunc.X)^b) at ht
  rw [map_pow,map_pow,RatFunc.inftyValuation.X_inv, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at ht
  simpa using ht


open Polynomial

lemma part_small (x : RatFunc k) :
    RatFunc.inftyValuation k (x - algebraMap k[X] (RatFunc k) (x.num /ₘ x.denom)) < 1 := by
  let f := algebraMap k[X] (RatFunc k)
  let a := x.num %ₘ x.denom
  have hd : f x.denom ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr x.denom_ne_zero
  have he : x - f (x.num /ₘ x.denom) = f a / f x.denom := by
    rw [show f a = f x.num - f x.denom * f (x.num /ₘ x.denom) by
      rw [← map_mul,← map_sub,← Polynomial.modByMonic_eq_sub_mul_div],sub_div,
      mul_div_cancel_left₀ _ hd,show f x.num / f x.denom = x from x.num_div_denom]
  rw [he]
  by_cases ha : a = 0
  · simp [ha]
  have hm : x.denom ≠ 1 := fun h => ha (by simp [a,h,modByMonic_one])
  have hh := Polynomial.natDegree_modByMonic_lt x.num x.monic_denom hm
  have ha' : f a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr ha
  rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_ne_zero k (div_ne_zero ha' hd),
    exp_lt_one_iff,RatFunc.intDegree_div ha' hd,RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial,sub_neg]
  exact_mod_cast hh

lemma residue_small (x : VR k) : ∃ c : k, RatFunc.inftyValuation k ((x : RatFunc k) - RatFunc.C c) < 1 := by
  let a := (x : RatFunc k)
  have hm : a.intDegree ≤ 0 := by
    by_cases h : a = 0
    · simp [h]
    have he : RatFunc.inftyValuation k a ≤ 1 := x.property
    rwa [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_ne_zero k h,exp_le_one_iff] at he
  have hd : (a.num /ₘ a.denom).natDegree = 0 := by
    rw [natDegree_divByMonic a.num a.monic_denom]
    unfold RatFunc.intDegree at hm
    omega
  have h := part_small k a
  rw [eq_C_of_natDegree_eq_zero hd,RatFunc.algebraMap_C] at h
  exact ⟨_,h⟩

lemma max_uniform : (IsLocalRing.maximalIdeal (VR k)) = Ideal.span ({uniform k} : Set (VR k)) := by
  ext y
  rw [Ideal.mem_span_singleton, (Valuation.valuationSubring.integers (RatFunc.inftyValuation k)).dvd_iff_le,
      Valuation.mem_maximalIdeal_iff]
  change RatFunc.inftyValuation k (y : RatFunc k) < 1 ↔
    RatFunc.inftyValuation k (y : RatFunc k) ≤ RatFunc.inftyValuation k (1 / RatFunc.X)
  rw [RatFunc.inftyValuation.X_inv]
  by_cases hy : (y : RatFunc k) = 0
  · simp [hy]
  rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_ne_zero k hy,
    exp_lt_one_iff,exp_le_exp]
  omega

lemma residue_card [Fintype k] :
    Nat.card (VR k ⧸ IsLocalRing.maximalIdeal (VR k)) = Fintype.card k := by
  let f : k →+* VR k := RatFunc.C.codRestrict (VR k).toSubring (fun c => by
    change RatFunc.inftyValuation k (RatFunc.C c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    rw [RatFunc.inftyValuation.C k hc])
  let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal (VR k))
  have sur : Function.Surjective (π.comp f) := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c,hc⟩ := residue_small k x
    refine ⟨c,Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
    exact (RatFunc.inftyValuation k).mem_maximalIdeal_iff.mpr hc
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(π.comp f).injective,sur⟩).symm

end
end AdelicHN
namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero Polynomial
noncomputable section

variable (k : Type) [Field k] [Fintype k] [DecidableEq (RatFunc k)]

omit [Fintype k] in
lemma uniformPow (m : ℕ) :
    RatFunc.inftyValuation k ((uniform k : RatFunc k)^m) = exp (-(m : ℤ)) := by
  change RatFunc.inftyValuation k ((1 / RatFunc.X)^m) = _
  rw [map_pow,RatFunc.inftyValuation.X_inv,← exp_nsmul]
  simp

theorem infinityPower (x : VR k) (hx : x ≠ 0) :
    ∃ m : ℕ, Nat.card (VR k ⧸ Ideal.span ({x} : Set (VR k))) = Fintype.card k ^ m ∧
      -(x : RatFunc k).intDegree = m := by
  have : Infinite (VR k) := infinite_infty k
  have : IsDiscreteValuationRing (VR k) := discrete_infty k
  have h0 : (x : RatFunc k) ≠ 0 := fun h => hx (Subtype.ext h)
  have hv : RatFunc.inftyValuation k x = WithZero.exp (x : RatFunc k).intDegree :=
    RatFunc.inftyValuation_of_ne_zero k h0
  have hn : (x : RatFunc k).intDegree ≤ 0 := exp_le_one_iff.mp (hv ▸ (show RatFunc.inftyValuation k x ≤ 1 from x.property))
  let m := (-(x : RatFunc k).intDegree).toNat
  have hm : -(x : RatFunc k).intDegree = (m : ℤ) := by unfold m; omega
  have he : (Ideal.span ({x} : Set (VR k))) = (IsLocalRing.maximalIdeal (VR k)) ^ m := by
    rw [max_uniform, Ideal.span_singleton_pow]
    ext y
    have hval : RatFunc.inftyValuation k (x : RatFunc k) =
        RatFunc.inftyValuation k ((uniform k : RatFunc k)^m) := by
      rw [uniformPow,hv,← hm,neg_neg]
    have hd := Valuation.valuationSubring.integers (RatFunc.inftyValuation k)
    rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,hd.dvd_iff_le,hd.dvd_iff_le]
    change RatFunc.inftyValuation k (y : RatFunc k) ≤ RatFunc.inftyValuation k (x : RatFunc k) ↔
      RatFunc.inftyValuation k (y : RatFunc k) ≤ RatFunc.inftyValuation k ((uniform k : RatFunc k)^m)
    rw [hval]
  refine ⟨m,?_,hm⟩
  rw [← Ideal.absNorm_eq_natCard,he,map_pow,Ideal.absNorm_eq_natCard,residue_card]

variable (F : Type) [Field F] [Algebra k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (S : Subring F) [IsDedekindDomain S] [IsFractionRing S F]
  (hS : ∀ x : F, x ∈ S ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x)


omit [DecidableEq (RatFunc k)] in
theorem finite_total {z : F} (hz : z ≠ 0) :
    total (weight (S := FunctionField.ringOfIntegers k F) (Fintype.card k)) z =
    -(Algebra.norm (RatFunc k) z).intDegree := by
  exact total_formula (R := k[X]) (K := RatFunc k) (FunctionField.ringOfIntegers k F)
    (Fintype.one_lt_card (α := k)) RatFunc.intDegree
    (fun _ _ hx hy => RatFunc.intDegree_mul hx hy) (polynomialPower k) hz

set_option maxHeartbeats 450000 in
omit [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] in
include hS in
theorem infinite_total {z : F} (hz : z ≠ 0) :
    total (weight (S := S) (Fintype.card k)) z =
    -(-(Algebra.norm (RatFunc k) z).intDegree) := by
  have hq := Fintype.one_lt_card (α := k)
  have : IsDiscreteValuationRing (VR k) := discrete_infty k
  have : Infinite (VR k) := infinite_infty k
  let f : VR k →+* S := (algebraMap (VR k) F).codRestrict S
    (fun a => (hS _).mpr isIntegral_algebraMap)
  let _ := f.toAlgebra
  have : IsScalarTower (VR k) S F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure S (VR k) F := by
    refine ⟨Subtype.val_injective,fun {x} => ?_⟩
    rw [← hS]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  exact total_formula (R := VR k) (K := RatFunc k) S hq (fun a => -a.intDegree)
    (fun x y hx hy => by rw [RatFunc.intDegree_mul hx hy, neg_add])
    (fun x hx => by
      obtain ⟨m,he,hm⟩ := infinityPower k x hx
      exact ⟨m,(Ideal.absNorm_eq_natCard _).trans he,hm⟩) hz

include hS in
theorem principal_zero :
    ProductFormula (weight (S := FunctionField.ringOfIntegers k F) (Fintype.card k))
      (weight (S := S) (Fintype.card k)) F := by
  intro z hz
  exact (congrArg₂ (· + ·) (finite_total k F hz) (infinite_total k F S hS hz)).trans
    (add_neg_cancel _)

include hS in
theorem uniqueDegree (n : ℕ) :
    ∃! D : GL (Fin n) (Adele (FunctionField.ringOfIntegers k F) S F) → Space F n → ℤ,
      DegreeSpec (weight (S := FunctionField.ringOfIntegers k F) (Fintype.card k))
        (weight (S := S) (Fintype.card k)) D := by
  have := infFinite S hS
  exact degree_unique_exists _ _ (principal_zero k F S hS)

end
end AdelicHN

/-! ## Boundedness and supermodularity -/

namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {F K : Type} [Field F] [Field K] {n d : ℕ} {W : Space F n}
variable (b : Basis (Fin d) F W) (f : F →+* K) (g : GL (Fin n) K) (v : Valuation K ℤᵐ⁰)

lemma entryBound : ∃ c : K, 1 ≤ v c ∧ (∀ i j, v (g.val i j) ≤ v c) ∧
    ((∀ i j, v (g.val i j) ≤ 1) → v c = 1) := by
  classical
  let S := insert (1 : K) (Finset.univ.image (fun ij : Fin n × Fin n => g.val ij.1 ij.2))
  obtain ⟨c,hc,hm⟩ := Finset.exists_max_image S v (Finset.insert_nonempty _ _)
  have h1 : 1 ≤ v c := by simpa using hm 1 (Finset.mem_insert_self _ _)
  refine ⟨c,h1,fun i j => hm _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_univ _,rfl⟩)),fun h => le_antisymm ?_ h1⟩
  rcases Finset.mem_insert.mp hc with rfl|h'
  · exact (map_one v).le
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h'
    exact h i j

def height := (v (entryBound g v).choose).log

lemma height_zero (h : ∀ i j, v (g.val i j) ≤ 1) : height g v = 0 := by
  unfold height
  rw [(entryBound g v).choose_spec.2.2 h,log_one]

lemma integralChart {B : GL (Fin d) K} (hB : adapted v (chart b f g) B) :
    ∀ i j, (chart b f g * B.val) i j ∈ v.valuationSubring := by
  intro i j
  have h := (hB (Pi.single j 1)).mpr (by
    intro a
    by_cases h : a = j <;> simp [h]) i
  rw [mulVec_mulVec,mulVec_single_one] at h
  exact h

lemma chartBound (r : Fin d → Fin n)
    (hr : ((cols b).submatrix r id).det ≠ 0) :
    (v (f ((cols b).submatrix r id).det)).log ≤ cost b f g v + n * height g v := by
  obtain ⟨B,hB,hdet⟩ := cost_spec b f g v
  let c := (entryBound g v).choose
  let D := chart b f g * B.val
  have hD : ∀ i j, D i j ∈ v.valuationSubring :=
    integralChart b f g v ((localFrame_iff _ _ _ _ _).mp hB)
  have h1 : 1 ≤ v c := (entryBound g v).choose_spec.1
  have hp : 0 < v c := lt_of_lt_of_le zero_lt_one h1
  have he : g.val * D = (cols b).map f * B.val := by
    unfold D chart
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.val_inv,Matrix.one_mul]
  have hE : ∀ i j, ((c⁻¹ • g.val) * D) i j ∈ v.valuationSubring := by
    intro i j
    apply integralVec v (A := c⁻¹ • g.val) _ (u := fun k => D k j) (fun k => hD k j)
    intro a k
    rw [v.mem_valuationSubring_iff,Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀,
        inv_mul_le_iff₀ hp,mul_one]
    exact (entryBound g v).choose_spec.2.1 _ _
  let M := (cols b).submatrix r id
  have hi := integralDet v (A := c⁻¹ • (M.map f * B.val)) (by
    intro i j
    have h := hE (r i) j
    rw [Matrix.smul_mul,he] at h
    exact h)
  have hm : v (f M.det) ≠ 0 := v.ne_zero_iff.mpr ((map_ne_zero_iff f f.injective).mpr hr)
  have hc : 0 ≤ (v c).log := le_log_of_exp_le (by simpa using h1)
  have hmap : (M.map f).det = f M.det := (f.map_det M).symm
  rw [det_smul,Fintype.card_fin,det_mul,hmap,map_mul,map_pow,map_inv₀,map_mul,hdet,
      ← exp_log hp.ne',← exp_log hm,← exp_neg,← exp_nsmul,← exp_add,← exp_add,exp_le_one_iff] at hi
  rw [nsmul_eq_mul,mul_neg] at hi
  have hd : d ≤ n := by
    have h := W.finrank_le
    rw [finrank_eq_card_basis b,Fintype.card_fin,Module.finrank_pi] at h
    simpa using h
  have h := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd) hc
  change (v (f M.det)).log ≤ _ + n * (v c).log
  omega

lemma sumBound {ι : Type} (w : ι → ℕ) (a h c : ι → ℤ)
    (ha : Function.HasFiniteSupport a) (hh : Function.HasFiniteSupport h)
    (hc : Function.HasFiniteSupport c) (he : ∀ p, c p ≤ a p + h p) :
    (∑' p, (w p : ℤ) * c p) ≤ (∑' p, (w p : ℤ) * a p) + (∑' p, (w p : ℤ) * h p) := by
  rw [← changeSum w a (a+h) h ha hh (fun _ => rfl)]
  apply Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (he i) (Int.natCast_nonneg _))
  · exact summable_of_hasFiniteSupport (hc.mul_right (fun i => (w i : ℤ)))
  · exact summable_of_hasFiniteSupport ((ha.add hh).mul_right (fun i => (w i : ℤ)))

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
variable (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ)

def heightFin (a : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum R) :=
  (n : ℤ) * height (GeneralLinearGroup.map (placeFin p) a) Valued.v

def heightInf (a : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum S) :=
  (n : ℤ) * height (GeneralLinearGroup.map (placeInf p) a) Valued.v

lemma height_finite (a : GL (Fin n) (Adele R S F)) :
    Function.HasFiniteSupport (heightFin a) := by
  change ∀ᶠ p in Filter.cofinite, heightFin a p = 0
  filter_upwards [cofiniteMatrix (a.val.map Prod.fst)] with p hp
  unfold heightFin
  rw [height_zero _ _ hp,mul_zero]

theorem degree_bdd [Finite (HeightOneSpectrum S)]
    (hp : ProductFormula q t F) (a : GL (Fin n) (Adele R S F)) :
    BddAbove (Set.range (degree q t a)) := by
  refine ⟨(∑' p, (q p : ℤ) * heightFin a p) + (∑' p, (t p : ℤ) * heightInf a p),?_⟩
  rintro _ ⟨W,rfl⟩
  let b := finBasis F W
  obtain ⟨r,hr⟩ := minorNonzero _ _ (retract_cols b)
  let x := ((cols b).submatrix r id).det
  have h1 := sumBound q (atFin b a) (heightFin a) (princ x) (cost_finite b a)
    (height_finite a) (finitePrinc _ hr) (fun p => chartBound b (algebraMap F (p.adicCompletion F))
      (GeneralLinearGroup.map (placeFin p) a) Valued.v r hr)
  have h2 := sumBound t (atInf b a) (heightInf a) (princ x) (Set.toFinite _)
    (Set.toFinite _) (finitePrinc _ hr) (fun p => chartBound b (algebraMap F (p.adicCompletion F))
      (GeneralLinearGroup.map (placeInf p) a) Valued.v r hr)
  have h3 := hp x hr
  unfold total at h3
  change amount q t b a ≤ _
  unfold amount
  omega

end
end AdelicHN
namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {F K : Type} [Field F] [Field K] {n d i x y u : ℕ}
variable (e : (Fin i ⊕ Fin u) ≃ (Fin x ⊕ Fin y))
variable (J : Matrix (Fin x) (Fin i) F) (H : Matrix (Fin y) (Fin i) F)
  (P : Matrix (Fin u) (Fin x) F) (Q : Matrix (Fin u) (Fin y) F)
  (S : Matrix (Fin x) (Fin u) F) (T : Matrix (Fin y) (Fin u) F)

def seqDet := ((fromBlocks J S (-H) T).submatrix e id).det

lemma seqDet_inv (L : Matrix (Fin i) (Fin x) F)
    (hL : L * J = 1) (h1 : P * J = Q * H) (h2 : P * S + Q * T = 1) :
    ((fromBlocks L 0 P Q).submatrix id e).det * seqDet e J H S T = 1 := by
  unfold seqDet
  rw [← det_mul,submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul,add_zero,neg_zero,Matrix.mul_neg,hL,h1,add_neg_cancel,h2,
    submatrix_id_id,det_fromBlocks_zero₂₁,det_one,mul_one]

lemma seqDet_ne_zero (L : Matrix (Fin i) (Fin x) F)
    (hL : L * J = 1) (h1 : P * J = Q * H) (h2 : P * S + Q * T = 1) :
    seqDet e J H S T ≠ 0 :=
  right_ne_zero_of_mul_eq_one (seqDet_inv e J H P Q S T L hL h1 h2)

lemma seqDet_map (f : F →+* K) :
    seqDet e (J.map f) (H.map f) (S.map f) (T.map f) = f (seqDet e J H S T) := by
  unfold seqDet
  rw [f.map_det]
  apply congrArg Matrix.det
  ext a b
  change (fromBlocks (J.map f) (S.map f) (-(H.map f)) (T.map f) (e a) b) = f (fromBlocks J S (-H) T (e a) b)
  cases e a <;> cases b <;> simp

lemma integralDetAny {α : Type} [Fintype α] [DecidableEq α] (v : Valuation K ℤᵐ⁰)
    {A : Matrix α α K} (h : ∀ a b, A a b ∈ v.valuationSubring) :
    v A.det ≤ 1 := by
  let U : Matrix α α v.valuationSubring := Matrix.of fun i j => ⟨A i j,h i j⟩
  rw [← v.mem_valuationSubring_iff]
  have he : (U.det : K) = A.det := v.valuationSubring.toSubring.subtype.map_det U
  rw [← he]
  exact U.det.property

lemma det_shift {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) (A : Matrix α α K) (M : Matrix α β K) (D : Matrix β β K) :
    ((A * M * D).submatrix id σ).det =
      A.det * (M.submatrix id σ).det * D.det := by
  rw [Matrix.submatrix_mul (A*M) D id σ σ σ.bijective,det_mul,det_submatrix_equiv_self,
    Matrix.submatrix_mul A M id id σ Function.bijective_id,submatrix_id_id,det_mul]

lemma det_invlog (v : Valuation K ℤᵐ⁰) (U : GL (Fin d) K) {c : ℤ}
    (hc : v U.val.det = exp (-c)) :
    v U.inv.det = exp c := by
  apply mul_left_cancel₀ (show v U.val.det ≠ 0 by rw [hc]; exact exp_ne_zero)
  rw [← map_mul, ← det_mul,U.val_inv,det_one,map_one,hc,← exp_add,neg_add_cancel,exp_zero]

set_option maxHeartbeats 500000 in
lemma seqLocal (L : Matrix (Fin i) (Fin x) F)
    (hL : L * J = 1) (h1 : P * J = Q * H) (h2 : P * S + Q * T = 1)
    (v : Valuation F ℤᵐ⁰)
    (I : GL (Fin i) F) (X : GL (Fin x) F) (Y : GL (Fin y) F) (U : GL (Fin u) F)
    (hI : ∀ a b, (I.inv * L * X.val) a b ∈ v.valuationSubring)
    (hP : ∀ a b, (U.inv * P * X.val) a b ∈ v.valuationSubring)
    (hQ : ∀ a b, (U.inv * Q * Y.val) a b ∈ v.valuationSubring)
    {ci cx cy cu : ℤ} (ei : v I.val.det = exp (-ci)) (ex : v X.val.det = exp (-cx))
    (ey : v Y.val.det = exp (-cy)) (eu : v U.val.det = exp (-cu)) :
    ci + cu ≤ cx + cy + (v (seqDet e J H S T)).log := by
  let A := fromBlocks I.inv 0 0 U.inv
  let M := fromBlocks L 0 P Q
  let D := fromBlocks X.val 0 0 Y.val
  have he : A * M * D = fromBlocks (I.inv * L * X.val) 0
      (U.inv * P * X.val) (U.inv * Q * Y.val) := by
    simp [A,M,D,fromBlocks_multiply]
  have hh : ∀ a b, (A * M * D) a b ∈ v.valuationSubring := by
    rw [he]
    rintro (a|a) (b|b)
    · exact hI _ _
    · exact Subring.zero_mem _
    · exact hP _ _
    · exact hQ _ _
  have hl := integralDetAny v (A := (A * M * D).submatrix id e) (fun a b => hh a (e b))
  have hinv : v (M.submatrix id e).det * v (seqDet e J H S T) = 1 := by
    rw [← map_mul]
    exact (congrArg v (seqDet_inv e J H P Q S T L hL h1 h2)).trans (map_one v)
  have h0 := right_ne_zero_of_mul_eq_one hinv
  have hv : v (M.submatrix id e).det = exp (-(v (seqDet e J H S T)).log) := by
    rw [exp_neg,exp_log h0]
    exact eq_inv_of_mul_eq_one_left hinv
  rw [det_shift,map_mul,map_mul,hv] at hl
  unfold A D at hl
  rw [det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,map_mul,map_mul,det_invlog v I ei,
      det_invlog v U eu,ex,ey,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_one_iff] at hl
  omega

end
end AdelicHN
namespace AdelicHN
open Matrix Module
open scoped Matrix WithZero
noncomputable section
variable {F : Type} [Field F] {n i x y u : ℕ} {A B X Y : Space F n}

lemma cols_eq (b : Basis (Fin x) F X) :
    cols b = LinearMap.toMatrix b (Pi.basisFun F (Fin n)) X.subtype := by
  ext i j
  simp [cols,LinearMap.toMatrix_apply]

lemma cols_inc (b : Basis (Fin i) F A) (b' : Basis (Fin x) F B) (h : A ≤ B) :
    cols b' * LinearMap.toMatrix b b' (Submodule.inclusion h) = cols b := by
  rw [cols_eq,cols_eq,← LinearMap.toMatrix_comp]
  rfl

structure Presentation (bI : Basis (Fin i) F A) (bX : Basis (Fin x) F X)
    (bY : Basis (Fin y) F Y) (bU : Basis (Fin u) F B) where
  e : (Fin i ⊕ Fin u) ≃ (Fin x ⊕ Fin y)
  J : Matrix (Fin x) (Fin i) F
  H : Matrix (Fin y) (Fin i) F
  P : Matrix (Fin u) (Fin x) F
  Q : Matrix (Fin u) (Fin y) F
  S : Matrix (Fin x) (Fin u) F
  T : Matrix (Fin y) (Fin u) F
  jcols : cols bX * J = cols bI
  pcols : cols bU * P = cols bX
  qcols : cols bU * Q = cols bY
  equal : P * J = Q * H
  sectionEq : P * S + Q * T = 1

lemma presentation (bI : Basis (Fin i) F (X ⊓ Y : Space F n)) (bX : Basis (Fin x) F X)
    (bY : Basis (Fin y) F Y) (bU : Basis (Fin u) F (X ⊔ Y : Space F n)) :
    Nonempty (Presentation bI bX bY bU) := by
  classical
  let p : X →ₗ[F] (X ⊔ Y : Space F n) := Submodule.inclusion le_sup_left
  let q : Y →ₗ[F] (X ⊔ Y : Space F n) := Submodule.inclusion le_sup_right
  let j : (X ⊓ Y : Space F n) →ₗ[F] X := Submodule.inclusion inf_le_left
  let h : (X ⊓ Y : Space F n) →ₗ[F] Y := Submodule.inclusion inf_le_right
  have hs : Function.Surjective (p.coprod q) := by
    intro z
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp z.property
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he⟩
  obtain ⟨s,hsec⟩ := (p.coprod q).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let s₁ := (LinearMap.fst F X Y).comp s
  let s₂ := (LinearMap.snd F X Y).comp s
  have he : Fintype.card (Fin i ⊕ Fin u) = Fintype.card (Fin x ⊕ Fin y) := by
    have hr := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rw [finrank_eq_card_basis bU,finrank_eq_card_basis bI,finrank_eq_card_basis bX,
      finrank_eq_card_basis bY,add_comm] at hr
    simpa only [Fintype.card_sum] using hr
  refine ⟨⟨Fintype.equivOfCardEq he,LinearMap.toMatrix bI bX j,LinearMap.toMatrix bI bY h,
    LinearMap.toMatrix bX bU p,LinearMap.toMatrix bY bU q,
    LinearMap.toMatrix bU bX s₁,LinearMap.toMatrix bU bY s₂,cols_inc _ _ inf_le_left,
    cols_inc _ _ le_sup_left,cols_inc _ _ le_sup_right,?_,?_⟩⟩
  · rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    rfl
  · have hsum : p.comp s₁ + q.comp s₂ = LinearMap.id := hsec
    rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp,← map_add,hsum,LinearMap.toMatrix_id]

variable {K : Type} [Field K] {d : ℕ}
lemma rowFrame (v : Valuation K ℤᵐ⁰) (A : Matrix (Fin n) (Fin d) K) (L : Matrix (Fin d) (Fin n) K)
    (h : L * A = 1) : ∃ B : GL (Fin d) K, ∃ r, B.inv = A.submatrix r id ∧ adapted v A B := by
  classical
  obtain ⟨s,hs⟩ := minorNonzero A L h
  have : Nonempty (Fin d → Fin n) := ⟨s⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin d → Fin n => v (A.submatrix r id).det) Finset.univ_nonempty
  have pos : 0 < v (A.submatrix r id).det :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hs)) (hr s (Finset.mem_univ _))
  let M := GeneralLinearGroup.mkOfDetNeZero (A.submatrix r id)
    (v.ne_zero_iff.mp pos.ne')
  refine ⟨M⁻¹,r,rfl,fun y => ⟨?_,?_⟩⟩
  · intro hy j
    have hj := hy (r j)
    change (M.val *ᵥ (M.inv *ᵥ y)) j ∈ v.valuationSubring at hj
    rwa [mulVec_mulVec, M.val_inv, one_mulVec] at hj
  · intro hy
    rw [mulVec_mulVec]
    refine integralVec v (fun i j => ?_) hy
    rw [v.mem_valuationSubring_iff,← mul_le_mul_iff_left₀ pos,one_mul]
    have e := hr (Function.update r j i) (Finset.mem_univ _)
    rw [pivotDet A r M.inv M.inv_val i j,map_mul] at e
    exact e


variable (b : Basis (Fin i) F A) (b' : Basis (Fin x) F X)
    (J : Matrix (Fin x) (Fin i) F) (f : F →+* K) (g : GL (Fin n) K)
    (v : Valuation K ℤᵐ⁰)

lemma chart_comp (hj : cols b' * J = cols b) :
    chart b' f g * J.map f = chart b f g := by
  unfold chart
  rw [Matrix.mul_assoc,← Matrix.map_mul,hj]

lemma integralInclusion (hj : cols b' * J = cols b)
    {I : GL (Fin i) K} {U : GL (Fin x) K}
    (hi : localFrame b f g v I) (hu : localFrame b' f g v U) :
    ∀ a c, (U.inv * J.map f * I.val) a c ∈ v.valuationSubring := by
  replace hi := (localFrame_iff _ _ _ _ _).mp hi
  replace hu := (localFrame_iff _ _ _ _ _).mp hu
  intro a c
  let y : Fin i → K := Pi.single c 1
  have hy : ∀ k, y k ∈ v.valuationSubring := by
    intro k
    by_cases h : k = c <;> simp [y,h]
  have he : chart b' f g * U.val * (U.inv * J.map f * I.val) = chart b f g * I.val := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U.val,U.val_inv,
      Matrix.mul_one,chart_comp b b' J f g hj]
  have h := (hu ((U.inv * J.map f * I.val) *ᵥ y)).mp (by
    rw [mulVec_mulVec,mulVec_mulVec,he,← mulVec_mulVec]
    exact (hi y).mpr hy) a
  simpa [y,Matrix.mulVec_single_one] using h
end
end AdelicHN
namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section

variable {F K : Type} [Field F] [Field K] {n i x y u : ℕ} {A B X Y : Space F n}
    {bI : Basis (Fin i) F A} {bX : Basis (Fin x) F X}
    {bY : Basis (Fin y) F Y} {bU : Basis (Fin u) F B}
    (p : Presentation bI bX bY bU)

def Presentation.scalar := seqDet p.e p.J p.H p.S p.T

lemma Presentation.scalar_ne_zero : p.scalar ≠ 0 := by
  apply seqDet_ne_zero p.e p.J p.H p.P p.Q p.S p.T (retract bI * cols bX) _ p.equal p.sectionEq
  rw [Matrix.mul_assoc,p.jcols,retract_cols]

lemma row_mul {a b c : ℕ} (M : Matrix (Fin n) (Fin a) K)
    (N : Matrix (Fin a) (Fin b) K) (r : Fin c → Fin n) :
    M.submatrix r id * N = (M * N).submatrix r id := by
  rfl

set_option maxHeartbeats 500000 in
lemma Presentation.local_bound (f : F →+* K) (g : GL (Fin n) K) (v : Valuation K ℤᵐ⁰) :
    cost bI f g v + cost bU f g v ≤
      cost bX f g v + cost bY f g v + (v (f p.scalar)).log := by
  obtain ⟨U,hU,eU⟩ := cost_spec bU f g v
  obtain ⟨X,hX,eX⟩ := cost_spec bX f g v
  obtain ⟨Y,hY,eY⟩ := cost_spec bY f g v
  obtain ⟨I,r,hr,hI⟩ := rowFrame v _ _ (leftChart bI f g)
  have ei : v I.val.det = exp (-(cost bI f g v)) := by
    rw [cost_eq bI f g v I hI,neg_neg,exp_log (show v I.val.det ≠ 0 from v.ne_zero_iff.mpr (GeneralLinearGroup.det I).ne_zero)]
  let L := I.val * (chart bX f g).submatrix r id
  have hl : L * p.J.map f = 1 := by
    unfold L
    rw [Matrix.mul_assoc,row_mul,chart_comp _ _ _ _ _ p.jcols,← hr,I.val_inv]
  have h1 : p.P.map f * p.J.map f = p.Q.map f * p.H.map f := by
    rw [← Matrix.map_mul,← Matrix.map_mul,p.equal]
  have h2 : p.P.map f * p.S.map f + p.Q.map f * p.T.map f = 1 := by
    rw [← Matrix.map_mul,← Matrix.map_mul]
    have h : (p.P * p.S + p.Q * p.T).map f = 1 := by
      rw [p.sectionEq,Matrix.map_one _ (map_zero f) (map_one f)]
    refine Eq.trans ?_ h
    ext a c
    exact (map_add f ((p.P * p.S) a c) ((p.Q * p.T) a c)).symm
  have hi : ∀ a d, (I.inv * L * X.val) a d ∈ v.valuationSubring := by
    unfold L
    rw [← Matrix.mul_assoc,I.inv_val,Matrix.one_mul,row_mul]
    exact fun a d => integralChart bX f g v ((localFrame_iff _ _ _ _ _).mp hX) (r a) d
  unfold Presentation.scalar
  rw [← seqDet_map]
  exact seqLocal p.e _ _ _ _ _ _ _ hl h1 h2 v I X Y U hi
    (integralInclusion _ _ _ f g v p.pcols hX hU)
    (integralInclusion _ _ _ f g v p.qcols hY hU) ei eX eY eU

lemma sumCompare {ι : Type} (w : ι → ℕ) (a b x y c : ι → ℤ)
    (ha : Function.HasFiniteSupport a) (hb : Function.HasFiniteSupport b)
    (hx : Function.HasFiniteSupport x) (hy : Function.HasFiniteSupport y)
    (hc : Function.HasFiniteSupport c) (he : ∀ p, a p + b p ≤ x p + y p + c p) :
    (∑' p, (w p : ℤ) * a p) + (∑' p, (w p : ℤ) * b p) ≤
      (∑' p, (w p : ℤ) * x p) + (∑' p, (w p : ℤ) * y p) + (∑' p, (w p : ℤ) * c p) := by
  rw [← changeSum w a (a+b) b ha hb (fun _ => rfl),← changeSum w x (x+y) y hx hy (fun _ => rfl)]
  exact sumBound w (x+y) c (a+b) (hx.add hy) hc (ha.add hb) he

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
variable (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ) [Finite (HeightOneSpectrum S)]

set_option maxHeartbeats 600000 in
theorem supermodular (hp : ProductFormula q t F) (a : GL (Fin n) (Adele R S F)) (X Y : Space F n) :
    degree q t a (X ⊓ Y) + degree q t a (X ⊔ Y) ≥ degree q t a X + degree q t a Y := by
  let w := finBasis F (X ⊓ Y : Space F n)
  let z := finBasis F (X ⊔ Y : Space F n)
  let x := finBasis F X
  let y := finBasis F Y
  obtain ⟨p⟩ := presentation w x y z
  have h1 := sumCompare q (atFin w a) (atFin z a) (atFin x a) (atFin y a) (princ p.scalar)
    (cost_finite _ _) (cost_finite _ _) (cost_finite _ _) (cost_finite _ _)
    (finitePrinc _ p.scalar_ne_zero) (fun v => p.local_bound (algebraMap F (v.adicCompletion F))
      (GeneralLinearGroup.map (placeFin v) a) Valued.v)
  have h2 := sumCompare t (atInf w a) (atInf z a) (atInf x a) (atInf y a) (princ p.scalar)
    (Set.toFinite _) (Set.toFinite _) (Set.toFinite _) (Set.toFinite _)
    (finitePrinc _ p.scalar_ne_zero) (fun v => p.local_bound (algebraMap F (v.adicCompletion F))
      (GeneralLinearGroup.map (placeInf v) a) Valued.v)
  have h3 := hp p.scalar p.scalar_ne_zero
  unfold total at h3
  change amount q t w a + amount q t z a ≥ amount q t x a + amount q t y a
  unfold amount
  omega

end
end AdelicHN

/-! ## Cuspidal vanishing from unipotent contraction -/

namespace AdelicHN
open Matrix
section
variable {G : Type} [Group G] (Γ K N : Subgroup G)

def contracted (g : G) : Prop :=
  ∀ u : N, ∃ a : N, a.val ∈ Γ ∧ ∃ h ∈ K, u.val * g = a.val * g * h

theorem cusp_zero {g : G} (hc : contracted Γ K N g) {f : G → ℂ}
    (hl : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x)
    (hr : ∀ h ∈ K, ∀ x, f (x*h) = f x)
    (hs : let H := Γ.comap N.subtype ⊔ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype
          ∀ S : Finset (N ⧸ H), (∀ x : N ⧸ H, x ∈ S) → ∑ x ∈ S, f (x.out.val * g) = 0) :
    f g = 0 := by
  classical
  let H := Γ.comap N.subtype ⊔ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype
  have all (u : N) : u ∈ H := by
    obtain ⟨a,ha,h,hh,he⟩ := hc u
    have h1 : a ∈ H := (le_sup_left : Γ.comap N.subtype ≤ H) ha
    have h2 : a⁻¹ * u ∈ H := by
      apply (le_sup_right : (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ≤ H)
      refine ⟨h,hh,?_⟩
      change g * h * g⁻¹ = a.val⁻¹ * u.val
      calc
        _ = a.val⁻¹ * (a.val * g * h) * g⁻¹ := by group
        _ = _ := by rw [← he]; group
    simpa using H.mul_mem h1 h2
  let x : N ⧸ H := QuotientGroup.mk (1 : N)
  have hx : ∀ y : N ⧸ H, y ∈ ({x} : Finset _) := by
    intro y
    rw [Finset.mem_singleton]
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (all _)
  have hzero := hs {x} hx
  obtain ⟨a,ha,h,hh,he⟩ := hc x.out
  rw [Finset.sum_singleton,he,hr h hh,hl _ ha] at hzero
  exact hzero

theorem finite_right_reps (K0 : Subgroup G) (hk : (K.subgroupOf K0).FiniteIndex) :
    ∃ S : Finset G, ∀ x ∈ K0, ∃ b ∈ S, ∃ h ∈ K, x = b*h := by
  classical
  let T := K.subgroupOf K0
  let _ := Fintype.ofFinite (K0 ⧸ T)
  refine ⟨Finset.univ.image (fun x : K0 ⧸ T => x.out.val),fun g hg => ?_⟩
  let y : K0 := ⟨g,hg⟩
  let x : K0 ⧸ T := QuotientGroup.mk y
  have he : x.out⁻¹ * y ∈ T := QuotientGroup.eq.mp (QuotientGroup.out_eq' x)
  exact ⟨x.out.val,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩, x.out.val⁻¹ * g, he,
    (mul_inv_cancel_left _ _).symm⟩
end

variable {R : Type} [CommRing R] {n : ℕ}
def radical (R : Type) [CommRing R] (n r : ℕ) : Subgroup (GeneralLinearGroup (Fin n) R) :=
  Subgroup.closure { u | (∀ i : Fin n, u.val i i = 1) ∧
    ∀ i j : Fin n, i ≠ j → ¬ (i.val < r ∧ r ≤ j.val) → u.val i j = 0 }

def reduction (G_F K0 K : Subgroup (GeneralLinearGroup (Fin n) R))
    (scalarGL : Rˣ →* GeneralLinearGroup (Fin n) R) : Prop :=
  ∃ S : Finset (GeneralLinearGroup (Fin n) R), ∀ g,
    (∃ γ ∈ G_F, ∃ z ∈ scalarGL.range, ∃ b ∈ S, ∃ h ∈ K0, g = γ * z * b * h) ∨
    (∃ γ ∈ G_F, ∃ r, 1 ≤ r ∧ r < n ∧ contracted G_F K (radical R n r) (γ*g))

theorem cusp_of_reduction (G_F K0 K : Subgroup (GeneralLinearGroup (Fin n) R))
    (scalarGL : Rˣ →* GeneralLinearGroup (Fin n) R) (ω : Rˣ →* ℂˣ)
    (hk : (K.subgroupOf K0).FiniteIndex) (hs : reduction G_F K0 K scalarGL) :
    let G := GeneralLinearGroup (Fin n) R
    let Z_A := scalarGL.range
    let isCusp : (G → ℂ) → Prop := fun f =>
      (∀ γ ∈ G_F, ∀ g : G, f (γ * g) = f g) ∧
      (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
      (∀ z : Rˣ, ∀ g : G, f (scalarGL z * g) = (ω z : ℂ) * f g) ∧
      (∀ r : ℕ, 1 ≤ r → r < n →
        let N_r : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, i ≠ j → ¬ (i.1 < r ∧ r ≤ j.1) → u.val i j = 0) }
        let N_rF : Subgroup N_r := G_F.comap N_r.subtype
        ∀ g : G,
          let H_g : Subgroup N_r := N_rF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N_r.subtype)
          ∀ S : Finset (N_r ⧸ H_g), (∀ x : N_r ⧸ H_g, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
    (∃ B_fin : Finset G, ∀ f : G → ℂ, isCusp f → ∀ g : G, f g ≠ 0 → ∃ γ ∈ G_F, ∃ z ∈ Z_A, ∃ b ∈ B_fin, ∃ h ∈ K, g = γ * z * b * h) ∧
    (∃ m : ℕ, ∃ basis : Fin m → (G → ℂ), (∀ i, isCusp (basis i)) ∧
      ∀ f : G → ℂ, isCusp f → ∃ c : Fin m → ℂ, ∀ g : G, f g = Finset.sum Finset.univ (fun i => c i * basis i g)) := by
  classical
  intro G Z_A isCusp
  refine (fun h => And.intro h (cuspSpan G_F K scalarGL ω h)) ?_
  obtain ⟨S,hS⟩ := hs
  obtain ⟨T,hT⟩ := finite_right_reps K K0 hk
  refine ⟨(S ×ˢ T).image (fun a => a.1 * a.2),?_⟩
  intro f hf g hg
  rcases hS g with ⟨γ,hγ,z,hz,b,hb,h,hh,rfl⟩|⟨γ,hγ,r,hr,hr',hc⟩
  · obtain ⟨b',hb',k,hk',rfl⟩ := hT h hh
    exact ⟨γ,hγ,z,hz,b*b',Finset.mem_image.mpr
      ⟨(b,b'),Finset.mem_product.mpr ⟨hb,hb'⟩,rfl⟩,k,hk',by group⟩
  · have he := cusp_zero _ _ _ hc hf.1 hf.2.1 (hf.2.2.2 r hr hr' (γ*g))
    exact (hg ((hf.1 _ hγ g).symm.trans he)).elim
end AdelicHN

/-! ## Finite reduction from bounds on diagonal exponents -/

namespace AdelicHN
open Matrix
section
variable {G : Type} [Group G] {n : ℕ}

def finiteWindow (n : ℕ) (l u : ℤ) : Set (Fin n → ℤ) :=
  {m | ∀ i, m i ∈ Set.Icc l u}

theorem finite_window (n : ℕ) (l u : ℤ) : (finiteWindow n l u).Finite := by
  classical
  let f := fun m : Fin n → Set.Icc l u => fun i => (m i).val
  exact (Set.finite_range f).subset (fun m h => ⟨fun i => ⟨m i,h i⟩,rfl⟩)

def gapAt (m : Fin n → ℤ) (r : ℕ) (b : ℤ) : Prop :=
  1 ≤ r ∧ r < n ∧ ∀ i j : Fin n, i.val < r → r ≤ j.val → b < m j - m i

theorem small_spread [NeZero n] (m : Fin n → ℤ) (h : Monotone m) {b : ℤ}
    (hb : 0 ≤ b) (hgap : ¬ ∃ r, gapAt m r b) :
    (fun i => m i - m 0) ∈ finiteWindow n 0 (n * b) := by
  have step (i : ℕ) (hi : i + 1 < n) :
      m ⟨i+1,hi⟩ ≤ m ⟨i,by omega⟩ + b := by
    by_contra! bad
    apply hgap
    refine ⟨i+1,Nat.succ_pos _,hi,fun x y hx hy => ?_⟩
    have hx' := h (show x ≤ ⟨i,by omega⟩ from Nat.le_of_lt_succ hx)
    have hy' := h (show (⟨i+1,hi⟩ : Fin n) ≤ y from hy)
    omega
  have aux (i : ℕ) (hi : i < n) : m ⟨i,hi⟩ - m 0 ≤ i * b := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := ih (by omega)
      have e' := step i hi
      rw [Nat.cast_succ,add_mul,one_mul]
      omega
  intro i
  exact ⟨sub_nonneg.mpr (h (Fin.zero_le _)), (aux _ i.isLt).trans
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr i.isLt.le) hb)⟩

theorem sumWindow (m : Fin n → ℤ) (l u : ℤ)
    (hl : ∀ i, l ≤ m i) (hu : ∑ i, m i ≤ u) :
    m ∈ finiteWindow n l (u - (n-1 : ℕ) * l) := by
  intro i
  refine ⟨hl i,?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hl j)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)] at hu
  omega

variable (Γ K0 : Subgroup G) (d : (Fin n → ℤ) → G)

theorem bounded_cover (S : Finset G) (l u : ℤ) (P : G → Prop)
    (h : ∀ g, P g → ∃ m : Fin n → ℤ, (∀ i, l ≤ m i) ∧ (∑ i, m i ≤ u) ∧
      ∃ γ ∈ Γ, ∃ b ∈ S, ∃ k ∈ K0, g = γ * d m * b * k) :
    ∃ T : Finset G, ∀ g, P g → ∃ γ ∈ Γ, ∃ b ∈ T, ∃ k ∈ K0, g = γ * b * k := by
  classical
  let W := (finite_window n l (u - (n-1 : ℕ) * l)).toFinset
  refine ⟨(W ×ˢ S).image (fun p => d p.1 * p.2),fun g hg => ?_⟩
  obtain ⟨m,hm,hm',γ,hγ,b,hb,k,hk,rfl⟩ := h g hg
  have hw : m ∈ W := by simpa only [W,Set.Finite.mem_toFinset] using sumWindow m l u hm hm'
  exact ⟨γ,hγ,_,Finset.mem_image.mpr ⟨(m,b),Finset.mem_product.mpr ⟨hw,hb⟩,rfl⟩,
    k,hk,by simp only [mul_assoc]⟩
end

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

theorem reduction_of_gap
    (Γ K0 K : Subgroup (GeneralLinearGroup (Fin n) R))
    (z : Rˣ →* GeneralLinearGroup (Fin n) R)
    (d : (Fin n → ℤ) → GeneralLinearGroup (Fin n) R)
    (hz : ∀ m : Fin n → ℤ, ∃ a ∈ z.range, d m = a * d (fun i => m i - m 0))
    (S : Finset (GeneralLinearGroup (Fin n) R))
    (cover : ∀ g, ∃ m : Fin n → ℤ, Monotone m ∧
      ∃ γ ∈ Γ, ∃ b ∈ S, ∃ k ∈ K0, g = γ * d m * b * k)
    (c : ℤ) (hc : 0 ≤ c)
    (kill : ∀ m r, gapAt m r c → ∀ b ∈ S, ∀ k ∈ K0,
      contracted Γ K (radical R n r) (d m * b * k)) :
    reduction Γ K0 K z := by
  classical
  let W := (finite_window n 0 (n*c)).toFinset
  refine ⟨(W ×ˢ S).image (fun p => d p.1 * p.2),fun g => ?_⟩
  obtain ⟨m,hm,γ,hγ,b,hb,k,hk,rfl⟩ := cover g
  by_cases hgap : ∃ r, gapAt m r c
  · obtain ⟨r,hr⟩ := hgap
    right
    refine ⟨γ⁻¹,Γ.inv_mem hγ,r,hr.1,hr.2.1,?_⟩
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_left]
    exact kill _ _ hr _ hb _ hk
  · left
    obtain ⟨a,ha,he⟩ := hz m
    have hw : (fun i => m i - m 0) ∈ W := by
      simpa only [W,Set.Finite.mem_toFinset] using small_spread m hm hc hgap
    exact ⟨γ,hγ,a,ha,_,Finset.mem_image.mpr ⟨(_,b),Finset.mem_product.mpr ⟨hw,hb⟩,rfl⟩,
      k,hk,by simp only [he,mul_assoc]⟩


section
variable {F : Type} [Field F]
open scoped Matrix

def boundedSlope (D : GL (Fin n) R → Space F n → ℤ) (g : GL (Fin n) R) (B : ℚ) :=
  ∀ W : Space F n, ⊥ < W → W < ⊤ →
        ((D g W : ℚ) / (Module.finrank F W : ℚ)) - ((D g ⊤ : ℚ) / (n : ℚ)) ≤ B

def lineBound (D : GL (Fin n) R → Space F n → ℤ) (g : GL (Fin n) R) (z : ℤ) :=
  ∃ W : Space F n, ⊥ < W ∧ Module.finrank F W = 1 ∧ z ≤ D g W

def frameBound (Γ K0 : Subgroup (GL (Fin n) R))
    (d : (Fin n → ℤ) → GL (Fin n) R) (D : GL (Fin n) R → Space F n → ℤ)
    (S : Finset (GL (Fin n) R)) (a C : ℤ) : Prop :=
  ∀ g, ∃ m : Fin n → ℤ, Monotone m ∧
    (∀ i, lineBound D g (-(a*m i))) ∧ D g ⊤ + a * (∑ i, m i) ≤ C ∧
    ∃ γ ∈ Γ, ∃ b ∈ S, ∃ k ∈ K0, g = γ * d m * b * k

omit [NeZero n] in
lemma bounded_cover_of_frame (Γ K0 : Subgroup (GL (Fin n) R))
    (d : (Fin n → ℤ) → GL (Fin n) R) (D : GL (Fin n) R → Space F n → ℤ)
    (S : Finset (GL (Fin n) R)) (a C : ℤ)
    (ha : 0 < a) (cover : frameBound Γ K0 d D S a C) (t : ℤ) (B : ℚ) :
    ∃ T : Finset (GL (Fin n) R), ∀ g, D g ⊤ = t → boundedSlope D g B →
      ∃ γ ∈ Γ, ∃ b ∈ T, ∃ k ∈ K0, g = γ * b * k := by
  let M := max t ⌈B + (t : ℚ) / n⌉
  let l := -(max 0 M)
  let u := max 0 (C - t)
  suffices h : ∃ T : Finset (GL (Fin n) R), ∀ g, D g ⊤ = t ∧ boundedSlope D g B →
      ∃ γ ∈ Γ, ∃ b ∈ T, ∃ k ∈ K0, g = γ * b * k by
    exact h.imp fun _ ht g he hB => ht g ⟨he,hB⟩
  apply bounded_cover Γ K0 d S l u
  rintro g ⟨ht,hB⟩
  obtain ⟨m,_,hm,hu,hcover⟩ := cover g
  refine ⟨m,?_,?_,hcover⟩
  · intro i
    obtain ⟨W,hw,hr,he⟩ := hm i
    have hd : D g W ≤ M := by
      by_cases h : W = ⊤
      · rw [h,ht]
        exact le_max_left _ _
      have hh := hB W hw (lt_top_iff_ne_top.mpr h)
      rw [hr, Nat.cast_one,div_one,ht] at hh
      refine le_trans ?_ (le_max_right _ _)
      have he' : (D g W : ℚ) ≤ ↑⌈B + (t : ℚ) / n⌉ :=
        (sub_le_iff_le_add.mp hh).trans (Int.le_ceil _)
      exact_mod_cast he'
    unfold l
    by_cases h : 0 ≤ m i
    · omega
    have := mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ a by omega) (show m i ≤ 0 by omega)
    rw [one_mul] at this
    omega
  · unfold u
    by_cases h : 0 ≤ ∑ i, m i
    · have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by omega) h
      rw [one_mul] at this
      omega
    · omega
end
end AdelicHN
namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {F R : Type} [Field F] [CommRing R] {n : ℕ}

def reductionData [NeZero n]
    (Γ K0 : Subgroup (GL (Fin n) R)) (scalarGL : Rˣ →* GL (Fin n) R)
    (D : GL (Fin n) R → Space F n → ℤ) : Prop :=
  ∃ (d : (Fin n → ℤ) → GL (Fin n) R) (S : Finset (GL (Fin n) R)) (a C : ℤ),
    0 < a ∧ frameBound Γ K0 d D S a C ∧
    (∀ m : Fin n → ℤ, ∃ z ∈ scalarGL.range, d m = z * d (fun i => m i - m 0)) ∧
    (∀ K : Subgroup (GL (Fin n) R), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
      ∃ c : ℤ, 0 ≤ c ∧ ∀ m r, gapAt m r c → ∀ b ∈ S, ∀ k ∈ K0,
        contracted Γ K (radical R n r) (d m * b * k))

end
end AdelicHN
