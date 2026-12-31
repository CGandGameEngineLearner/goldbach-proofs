import Conjectures.TriangleLogSaving.Gr06.Linear
import Conjectures.TriangleLogSaving.Gr06.Contract
import Conjectures.TriangleLogSaving.Gr06.NoRep

-- Adapted from our GQ05 ShapeLaw and the lift argument in our GR06 Linear.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
-- Adapted to the central column from our GL06.

theorem shapeLaw {N m : ℕ} {v v' : V} {U : USet} {t : Picks} (h : Both N m v v' U t)
    (hcnt : 4*m ≤ (board v U t).card) :
    let Z := board v U t
    let n := spanN v
    let P := twin n (S v) (S v') Z
    let Q := twin n (-S v) (-S v') Z
    let E := free n P Q
    let M := lag P Q
    let J := Icc 1 n
    (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) →
    (∀ x ∈ Z, 1 ≤ x - S v' ∧ x + S v' < n) →
    (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) →
    (∀ x ∈ mirror n E, x % 3 ≠ 0) →
    (∀ d : ℤ, (∀ x ∈ core v U t, x+d ∈ mirror n E) → d ∈ arms v) →
    P.card = 2*Z.card ∧ (∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) →
     ((∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔
      ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ x ∈ E, w x = ∑ i, b i * mark Z v i ((n:ℤ)-x))) ∧
    (let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
∀ w, valid w → (∃ x ∈ E, 0 < w x) → ¬ ∃ C v, rep w C v) := by
  intro Z n P Q E M J hz hz' hl he cover
  have hc : 2 ≤ (core v U t).card := by
    have hu : (board v U t).card ≤ (core v U t).card + 1 := card_insert_le _ _
    have := h.large
    omega
  have hp := h.ds
  have hn : 1 ≤ n := by
    have := h.hh
    have := h.big
    unfold n spanN
    omega
  obtain ⟨cp,cq,card⟩ := contract h hz hz'
  have hp' := h.second.ds
  have law (w : ℕ → ℝ) := legal (s := S v) (t := S v') (by omega) (by omega)
    h.ne hz hz' cp cq hn w
  refine ⟨card,fun w hw => (law w).trans
    (linear h.divD hp hc h.ares h.cres he cover hl w hw),?_⟩
  intro valid cv ind Pz Ez ext rep w hv hw'
  have hw (x) (hx : x ∈ E) := (hv.1 x hx).1
  have hd := h.divD
  have hmod : ∀ x ∈ arms v, x % 3 = 0 := by
    simp only [arms,mem_union,mem_image,mem_univ,true_and]
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hd i
    have := hd i
    omega
  have hs : ∀ x ∈ arms v, -x ∈ arms v := by
    simp only [arms,mem_union,mem_image,mem_univ,true_and]
    rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact Or.inr ⟨i,rfl⟩
    exact Or.inl ⟨i,(neg_neg _).symm⟩
  have eq (z : ℕ) (hz : z ∈ E) : liftW n E w ((n:ℤ)-z) = w z := by
    rw [liftW,ite_eq_left (show (n:ℤ)-z ∈ mirror n E from ⟨z,hz,rfl⟩)]
    simp [face]
  have hnw (z) : 0 ≤ liftW n E w z := by
    by_cases h : z ∈ mirror n E
    · obtain ⟨y,hy,rfl⟩ := h
      rw [eq y hy]
      exact hw y hy
    simp [liftW,h]
  have h0 (z) (h : liftW n E w z ≠ 0) : z ∈ mirror n E :=
    by_contra fun he => h (ite_eq_right he)
  obtain ⟨f,_,_,hf,hf'⟩ := (EngineV.resolve _ (arms v) _ _ hc h.ares h.cres hmod hs
    he cover _ hnw h0).mp ((law w).mp hv.2)
  refine noRep Z (arms v) n P E (S v) (S v') ⟨t 0,mem_insert_self _ _⟩ cp h.ne h.sepD
    w f hf ?_ hw'
  intro a
  refine Eq.trans ?_ (hf' ((n:ℤ)-a))
  by_cases ha : a ∈ E.image (fun x : ℕ => (x:ℤ))
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [eq x hx, ite_eq_left (mem_image_of_mem _ hx), Int.toNat_natCast]
  rw [ite_eq_right ha, liftW, ite_eq_right]
  rintro ⟨x,hx,hx'⟩
  exact ha (mem_image.mpr ⟨x,hx,by omega⟩)

theorem sideSizes {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) :
    N ≤ spanN v ∧ spanN v ≤ 23*N ∧ 1024 ≤ spanN v ∧ Even (spanN v) := by
  have := h.big
  have hh := h.hh
  have hs := h.ss
  have hp := h.par
  unfold spanN
  rw [Nat.even_iff]
  omega

end PairV
