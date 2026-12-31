
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.LHomomorphism
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

abbrev Tor (I : Type) := I → ℂˣ

variable {I J T : Type}

/-- Laurent polynomials realized inside the functions on a complex torus. -/
def laurent (I : Type) : Subalgebra ℂ (Tor I → ℂ) :=
  Algebra.adjoin ℂ {p | ∃ i, p = (fun x => (x i : ℂ)) ∨ p = (fun x => (↑((x i : ℂˣ)⁻¹) : ℂ))}

def Regular (A : Subalgebra ℂ (T → ℂ)) (f : T → ℂˣ) : Prop :=
  (fun x => (f x : ℂ)) ∈ A ∧ (fun x => (↑(f x)⁻¹ : ℂ)) ∈ A

variable {A : Subalgebra ℂ (T → ℂ)} {f g : T → ℂˣ}

theorem coord (i : I) : Regular (laurent I) (fun x => x i) :=
  ⟨Algebra.subset_adjoin ⟨i,Or.inl rfl⟩, Algebra.subset_adjoin ⟨i,Or.inr rfl⟩⟩

theorem Regular.inv (h : Regular A f) : Regular A (fun t => (f t)⁻¹) :=
  ⟨h.2, by simpa only [inv_inv] using h.1⟩

theorem Regular.mul (h : Regular A f) (k : Regular A g) :
    Regular A (fun t => f t * g t) := by
  constructor
  · exact A.mul_mem h.1 k.1
  · simp only [mul_inv]
    exact A.mul_mem h.2 k.2

theorem Regular.one (A : Subalgebra ℂ (T → ℂ)) : Regular A (fun _ => 1) := by
  constructor
  · exact A.one_mem
  · simp only [inv_one]
    exact A.one_mem

theorem Regular.pow (h : Regular A f) (d : ℕ) : Regular A (fun t => f t ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using one A
  | succ d ih => simpa only [pow_succ] using ih.mul h

def spectra (I : Type) (W : Set (Tor I → Tor I)) : Spectrum (Tor I) := ⟨laurent I,W⟩

def glSpec (I : Type) : Spectrum (Tor I) :=
  spectra I (Set.range (fun w : Equiv.Perm I => fun t => t ∘ w))

theorem subst_laurent (F : T → Tor I) (h : ∀ i, Regular A (fun x => F x i)) :
    laurent I ≤ A.comap (pre F) := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl | rfl⟩
  · exact (h i).1
  · exact (h i).2

def toGL {S : Spectrum T} (F : T → Tor I) (h : ∀ i, Regular S.regular (fun x => F x i))
    (hw : ∀ w ∈ S.moves, ∀ t, ∃ v : Equiv.Perm I, F (w t) = F t ∘ v) :
    SpectralMap S (glSpec I) where
  point := F
  reg := subst_laurent F h
  orbit w h' t := by
    obtain ⟨v,e⟩ := hw w h' t
    exact ⟨_,⟨v,rfl⟩,e⟩

variable [Fintype I]

def traceFn (t : Tor I) : ℂ := ∑ i, (t i : ℂ)
def squareFn (t : Tor I) : ℂ := ∑ i, (t i : ℂ)^2

def e₁ (I : Type) [Fintype I] : Satake (glSpec I) := by
  refine ⟨traceFn,?_,?_⟩
  · change (fun t : Tor I => ∑ i, (t i : ℂ)) ∈ laurent I
    convert (laurent I).sum_mem (t := Finset.univ (α := I)) (f := fun i t => (t i : ℂ))
      (fun i _ => (coord i).1) using 1
    ext
    simp
  · rintro _ ⟨w,rfl⟩ t
    exact Equiv.sum_comp w (fun i => (t i : ℂ))

def powerTwo (I : Type) [Fintype I] : Satake (glSpec I) := by
  refine ⟨squareFn,?_,?_⟩
  · change (fun t : Tor I => ∑ i, (t i : ℂ)^2) ∈ laurent I
    convert (laurent I).sum_mem (t := Finset.univ (α := I)) (f := fun i t => (t i : ℂ)^2)
      (fun i _ => (laurent I).pow_mem (coord i).1 2) using 1
    ext
    simp
  · rintro _ ⟨w,rfl⟩ t
    exact Equiv.sum_comp w (fun i => (t i : ℂ)^2)

/-- Newton's second polynomial, valid also in ranks zero and one. -/
def e₂ (I : Type) [Fintype I] : Satake (glSpec I) :=
  algebraMap ℂ _ (2⁻¹) * (e₁ I ^ 2 - powerTwo I)

theorem e₂_eval (t : Tor I) :
    (e₂ I).val t = ((traceFn t)^2 - squareFn t) / 2 := by
  change (2:ℂ)⁻¹ * ((traceFn t)^2 - squareFn t) = _
  ring

end LanglandsGroups.EndoscopyLGroup
