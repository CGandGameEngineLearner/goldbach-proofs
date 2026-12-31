import Conjectures.TriangleLogSaving.Gl06.Table
import Conjectures.TriangleLogSaving.Gl06.Board
import Conjectures.TriangleLogSaving.Gl06.Fees

-- Uses our GR05 Stage spacing condition via Board.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG
open Crown

private lemma armOff {v : V} {d : ℤ} (hd : d ∈ arms v) :
    ∃ k : Fin 11, off v k = d := by
  have hm : d ∈ gs v 0 := by rw [gs_zero]; simp [rest,hd]
  obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp hm
  have h : groupOf j = 0 := (mem_filter.mp hj).2
  have e : j = 0 := by fin_cases j <;> simp_all [groupOf]
  subst j
  exact ⟨k,by simp [loc,extra]⟩

private lemma rowPrimes {N : ℕ} {v : V} (h : RangeData N v)
    (j : Fin 10) (y x : ℤ) (ho : okRow N v y (groupOf j))
    (eq : x = y + extra v j) (hl : 8*(N:ℤ) ≤ x) (hu : x ≤ 15*(N:ℤ)) :
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d := by
  have hh := h.hh
  have ss := h.ss
  have prime (k : Fin 11) (hk : k.val < 3) : (x+off v k).natAbs.Prime := by
    have hm : loc v (j,k) ∈ fs v (groupOf j) :=
      mem_image.mpr ⟨(j,k),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,Or.inl hk⟩,rfl⟩,rfl⟩
    rw [eq,add_assoc]
    exact (ho.2 _ hm).1
  refine ⟨?_,?_,?_,?_⟩
  · have e := prime 2 (by decide)
    simp [off] at e
    rwa [show (H v-x).toNat = (x + -H v).natAbs by omega]
  · have e := prime 0 (by decide)
    simp [off,tag] at e
    rwa [show (x+S v).toNat = (x+S v).natAbs by omega]
  · have e := prime 1 (by decide)
    simp [off,tag] at e
    rwa [show (x-S v).toNat = (x + -S v).natAbs by omega]
  intro d hd p hp
  obtain ⟨k,rfl⟩ := armOff hd
  have hm : loc v (j,k) ∈ gs v (groupOf j) :=
    mem_image.mpr ⟨(j,k),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  rw [eq,add_assoc]
  exact ho.1 _ hm p hp

private lemma mainPrimes {N : ℕ} {v : V} (h : RangeData N v)
    (x : ℤ) (ho : okRow N v x 0) (hl : 109*(N:ℤ) ≤ 10*x)
    (i : Fin 4) : (x + D v i).toNat.Prime ∧ (i ≠ 3 → (x - D v i).toNat.Prime) := by
  have hh := h.ds
  have ss := h.ss
  have prime (k : Fin 11) (hk : k.val < 10) : (x+off v k).natAbs.Prime := by
    have hm : loc v (0,k) ∈ fs v 0 :=
      mem_image.mpr ⟨(0,k),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hk⟩⟩,rfl⟩,rfl⟩
    simpa [loc,extra] using (ho.2 _ hm).1
  constructor
  · let k : Fin 11 := ⟨i.val+3,by omega⟩
    have e : off v k = D v i := by fin_cases i <;> rfl
    have hp := prime k (by unfold k; simp; omega)
    rw [e] at hp
    have hp' : 0 < D v i := by fin_cases i <;> simp <;> omega
    rwa [show (x+D v i).toNat = (x+D v i).natAbs by omega]
  intro hi
  let k : Fin 11 := ⟨i.val+7,by omega⟩
  have e : off v k = -D v i := by fin_cases i <;> rfl
  have hp := prime k (by unfold k; simp; omega)
  rw [e] at hp
  have hp' : D v i < S v := by fin_cases i <;> simp <;> omega
  rwa [show (x-D v i).toNat = (x + -D v i).natAbs by omega]

private lemma mainImage (U : Finset ℕ) : mainSet U = U.image (fun y : ℕ => (y:ℤ)) := by
  ext y
  simp [mainSet,Finset.bind_def]

private lemma diffMod {x y : ℤ} (hx : x % 3 = 1) (hy : y % 3 = 2) : x ≠ y := by omega

theorem ready {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) (hw : wheel ∣ T) :
    z ∈ grid Var T wheel → (∀ i, rowok T i z) →
    let N := scale*T
    let v := sample (model T) z
    ∀ U ⊆ pool T z 0, 200 ≤ U.card → spaced U (rest v) →
    (∀ t : ℤ, (∀ x ∈ U, 0 < (x:ℤ)+t ∧ (x:ℤ)+t ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+t).toNat.minFac) → t ∈ rest v) →
    Ready N v U := by
  have h := @place T wheel ht z
  have e := @initial T ht hw z
  have r := @play T z ht hw
  generalize (z ∈ grid Var T wheel) = P at h e r ⊢
  intro hz ho N v U hu hc hs ht'
  have hr : RangeData N v := h hz
  obtain ⟨_,par,divD,cen⟩ := e hz
  have anchor : row v 1 % 3 = 2 := by simpa using (cen 1).1
  refine ⟨⟨hr,hc,?_,hs⟩,par,divD,?_,?_,ht'⟩
  · intro x hx
    obtain ⟨_,hl,hh,_,_,_,sep⟩ := r hz 0 x (hu hx)
    exact ⟨hl,hh,sep⟩
  · intro x hx
    have cases : x ∈ mainSet U ∨ ∃ j, row v j = x := by
      rcases mem_insert.mp hx with h1|h1
      · exact Or.inr ⟨1,h1.symm⟩
      rcases mem_union.mp h1 with h2|h2
      · exact Or.inl h2
      obtain ⟨j,_,hj⟩ := mem_image.mp h2
      exact Or.inr ⟨j,hj⟩
    rcases cases with hx'|⟨j,rfl⟩
    · rw [mainImage] at hx'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
      obtain ⟨ok,l,u,m,h5,hd,_⟩ := r hz 0 y (hu hy)
      change (y:ℤ) % 3 = 1 at m
      have ne : (y:ℤ) ≠ row v 1 := diffMod m anchor
      exact ⟨by rwa [ite_eq_right ne],h5,hd,
        rowPrimes hr 0 y y ok (by simp [extra]) (by change 109*(N:ℤ) ≤ 10*y at l; omega)
          (by change 10*(y:ℤ) ≤ 114*(N:ℤ) at u; omega)⟩
    obtain ⟨m,h5,hd⟩ := cen j
    change row v j % 3 = if j = 1 then 2 else 1 at m
    have hl := (space hr (j,0)).1
    have hh := (space hr (j,0)).2
    simp [test,tag] at hl hh
    have hp := hr.ss
    have hx' := hr.xx (groupOf j)
    have he : 0 ≤ extra v j := by
      have := hr.ds
      fin_cases j <;> simp [extra,diff] <;> omega
    refine ⟨?_,h5,hd,rowPrimes hr j (X v (groupOf j)) _ (ho _) rfl
      (by unfold row; omega) (by omega)⟩
    by_cases hj : j = 1
    · subst j
      rw [ite_eq_left rfl]
      exact anchor
    rw [ite_eq_right hj] at m
    have ne : row v j ≠ row v 1 := diffMod m anchor
    rwa [ite_eq_right ne]
  intro x hx
  rw [mainImage] at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have he := r hz 0 y (hu hy)
  exact mainPrimes hr y he.1 he.2.1

end SpanG
