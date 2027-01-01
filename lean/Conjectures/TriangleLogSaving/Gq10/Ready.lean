import Conjectures.TriangleLogSaving.Gq10.Table
import Conjectures.TriangleLogSaving.Gq10.Board
import Conjectures.TriangleLogSaving.Gq10.Fees
import Conjectures.TriangleLogSaving.Gq10.Pure

-- Adapted from our GQ05 Ready, GL06 Ready and current Table. Uses our GR05 Stage spacing condition via Board.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown EngineD

private lemma armOff {v : V} {d : ℤ} (hd : d ∈ arms v) :
    ∃ k : Fin 10, tag v k = d := by
  simp only [arms,mem_union,mem_image] at hd
  rcases hd with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact ⟨⟨i.val+3,by omega⟩,by fin_cases i <;> rfl⟩
  fin_cases i
  · exact ⟨3,by simp [D,tag]⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩

private lemma rowPrimes {N : ℕ} {v : V} (h : RangeData N v)
    (j : Fin 10) (y x : ℤ) (ho : okRow N v y (groupOf j))
    (eq : x = y + extra v j) (hl : 8*(N:ℤ) ≤ x) (hu : x ≤ 15*(N:ℤ)) :
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d := by
  have hh := h.hh
  have ss := h.ss
  have prime (k : Fin 10) (hk : k.val < 3) : (x+tag v k).natAbs.Prime := by
    have hm : loc v (j,k) ∈ fs v (groupOf j) :=
      mem_image.mpr ⟨(j,k),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,Or.inl hk⟩,rfl⟩,rfl⟩
    rw [eq,add_assoc]
    exact (ho.2 _ hm).1
  refine ⟨?_,?_,?_,?_⟩
  · have e := prime 2 (by decide)
    simp [tag] at e
    rwa [show (H v-x).toNat = (x + -H v).natAbs by omega]
  · have e := prime 0 (by decide)
    simp [tag] at e
    rwa [show (x+S v).toNat = (x+S v).natAbs by omega]
  · have e := prime 1 (by decide)
    simp [tag] at e
    rwa [show (x-S v).toNat = (x + -S v).natAbs by omega]
  intro d hd p hp
  obtain ⟨k,rfl⟩ := armOff hd
  have hm : loc v (j,k) ∈ gs v (groupOf j) :=
    mem_image.mpr ⟨(j,k),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  rw [eq,add_assoc]
  exact ho.1 _ hm p hp

private def info (N : ℕ) (v : V) (x : ℤ) : Prop :=
    (108*(N:ℤ) ≤ 10*x ∧ 10*x ≤ 115*(N:ℤ)) ∧
    (¬ (H v + 2*S v - x).toNat.Prime) ∧
    (∀ d ∈ arms v, ¬ (H v + S v - (x+d)).toNat.Prime) ∧
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d

private lemma fromPool {T : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base) :
    z ∈ grid Var T wheel →
    let N := scale*T
    let v := sample base z
    RangeData N v → ∀ (j : Fin 10) (x : ℕ), x ∈ (pool T base z (groupOf j)).filter (pureRow v (groupOf j)) →
    let q := (x:ℤ)+extra v j
    (q % 5 = if j = 4 then 4 else 1) ∧ info N v q := by
  have r := @play T base z ht hb
  have e := @bounds T wheel base z
  generalize (z ∈ grid Var T wheel) = P at e r ⊢
  intro hz N v h j x hx q
  obtain ⟨ok,hl,hu,hmod⟩ := r hz _ _ (mem_filter.mp hx).1
  change 109*(N:ℤ) ≤ 10*x at hl
  change 10*(x:ℤ) ≤ 114*(N:ℤ) at hu
  have he : 0 ≤ extra v j ∧ 10*extra v j ≤ (N:ℤ) := by
    have := h.ds
    have := h.ss
    fin_cases j <;> simp [extra] <;> omega
  have qb : 108*(N:ℤ) ≤ 10*q ∧ 10*q ≤ 115*(N:ℤ) := by unfold q; omega
  have hd := (hb.2 v (fun i => (e hz i).2)).2.2.1
  have hm : extra v j % 5 = 0 := by
    have := hd 1
    have := hd 2
    have := hd 3
    fin_cases j <;> simp [extra] <;> omega
  have hn := (mem_filter.mp hx).2 j rfl
  refine ⟨?_,qb,hn.1,hn.2,rowPrimes h j x q ok rfl (by omega) (by omega)⟩
  rw [show q = (x:ℤ)+extra v j by rfl, Int.add_emod, hm, add_zero, Int.emod_emod, hmod]
  fin_cases j <;> rfl

private lemma coreRep {U : USet} {t : Picks} {v : V} (F : Fin 7 → Finset ℕ)
    (hu : ∀ i, U i ⊆ F (idx i)) (hp : ∀ i, t i ∈ F (pad i))
    (x : ℤ) (hx : x ∈ core v U t) :
    ∃ (j : Fin 10) (y : ℕ), y ∈ F (groupOf j) ∧ j ≠ 4 ∧ (y:ℤ)+extra v j = x := by
  rcases mem_union.mp hx with hm | ha
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    refine ⟨⟨i.val,by omega⟩,y,?_,by fin_cases i <;> decide,?_⟩
    · rw [show groupOf ⟨i.val,by omega⟩ = idx i by fin_cases i <;> rfl]
      exact hu i hi
    · fin_cases i <;> simp [extra]
  simp only [auxSet,mem_insert,mem_singleton] at ha
  rcases ha with e|e|e|e|e|e|e|e <;> rw [e]
  · exact ⟨5,t 1,hp 1,by decide,by simp [extra]⟩
  · exact ⟨6,t 1,hp 1,by decide,rfl⟩
  · exact ⟨6,t 2,hp 2,by decide,rfl⟩
  · exact ⟨7,t 2,hp 2,by decide,rfl⟩
  · exact ⟨5,t 3,hp 3,by decide,by simp [extra]⟩
  · exact ⟨7,t 3,hp 3,by decide,rfl⟩
  · exact ⟨8,t 4,hp 4,by decide,by simp [extra]⟩
  · exact ⟨9,t 4,hp 4,by decide,rfl⟩

theorem ready {T m : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base)
    {U : USet} {t : Picks} :
    z ∈ grid Var T wheel →
    let N := scale*T
    let v := sample base z
    Dry N m v U t →
    (∀ i, U i ⊆ (pool T base z (idx i)).filter (pureRow v (idx i))) →
    (∀ i, t i ∈ (pool T base z (pad i)).filter (pureRow v (pad i))) →
    (∀ i, ∀ x ∈ U i, ∀ a ∈ arms v, ((x:ℤ)+a).toNat.Prime → a = D v i) →
    (∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v) →
    Ready N m v U t := by
  have r := @play T base z ht hb
  have f := @fromPool T base z ht hb
  have e := @bounds T wheel base z
  generalize (z ∈ grid Var T wheel) = P at r f e ⊢
  intro hz N v h hu hp rare' only'
  obtain ⟨_,par,divD,_⟩ := hb.2 v (fun i => (e hz i).2)
  have hr := h.toRangeData
  have facts : ∀ (j : Fin 10) (x : ℕ), x ∈ (pool T base z (groupOf j)).filter (pureRow v (groupOf j)) →
      ((x:ℤ)+extra v j) % 5 = (if j = 4 then 4 else 1) ∧ info N v (x+extra v j) :=
    f hz hr
  have anchor : (t 0:ℤ) % 5 = 4 ∧ info N v (t 0) := by
    simpa [extra] using facts 4 (t 0) (hp 0)
  have coreFacts (x : ℤ) (hx : x ∈ core v U t) : x % 5 = 1 ∧ info N v x := by
    obtain ⟨j,y,hy,hj,rfl⟩ := coreRep (fun i => (pool T base z i).filter (pureRow v i)) hu hp x hx
    simpa only [ite_eq_right hj] using facts j y hy
  have allFacts (x : ℤ) (hx : x ∈ board v U t) : info N v x := by
    rcases mem_insert.mp hx with rfl|ha
    · exact anchor.2
    exact (coreFacts x ha).2
  refine ⟨h,par,divD,anchor.1,fun x hx => (coreFacts x hx).1,
    fun x hx => (allFacts x hx).1,fun x hx => (allFacts x hx).2,?_,only'⟩
  intro i x hx d hd
  refine ⟨rare' i x hx d hd,fun he => ?_⟩
  have hm := ((fees hr i).2.2.2.2.2 d hd).mpr he
  obtain ⟨ho,hl,_⟩ := r hz _ x (mem_filter.mp (hu i hx)).1
  have prime := (ho.2 d hm).1
  change 109*(N:ℤ) ≤ 10*x at hl
  have hn : 0 ≤ d := by
    rw [he]
    obtain ⟨h1,h2,h3,_⟩ := hr.ds
    fin_cases i <;> simp [D] at h1 h2 h3 ⊢ <;> omega
  rwa [show ((x:ℤ)+d).toNat = ((x:ℤ)+d).natAbs by omega]

end DenseQ
