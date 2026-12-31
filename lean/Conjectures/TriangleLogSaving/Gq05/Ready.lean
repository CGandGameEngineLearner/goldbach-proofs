import Conjectures.TriangleLogSaving.Gq05.Table
import Conjectures.TriangleLogSaving.Gq05.Board
import Conjectures.TriangleLogSaving.Gq05.Fees

-- Adapted from our GL06 Ready and current Table. Uses our GR05 Stage spacing condition via Board.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace VertexQ
open Crown EngineQ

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

private lemma passGrid {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R := fun h => g (f h)
private theorem useRepl {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ} {z : I → ℕ}
    {R : (I → ℕ) → Prop} (h : ∀ w, w ∈ grid I T M → R w) :
    z ∈ grid I T M → ∀ a y, y ∈ cells T M → R (repl a z y) :=
  fun hz a _ hy => h _ (repl_grid hz a hy)

private def info (N : ℕ) (v : V) (x : ℤ) : Prop :=
    (108*(N:ℤ) ≤ 10*x ∧ 10*x ≤ 115*(N:ℤ)) ∧
    (5:ℤ) ∣ H v + 2*S v - x ∧
    (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (x+d) ∨ (19:ℤ) ∣ H v + S v - (x+d)) ∧
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d

private lemma fromPool {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) (hw : wheel ∣ T) :
    z ∈ grid Var T wheel →
    let N := scale*T
    let v := sample (model T) z
    RangeData N v → ∀ (j : Fin 10) (x : ℕ), x ∈ pool T z (groupOf j) →
    let q := (x:ℤ)+extra v j
    (q % 3 = if j = 4 then 2 else 1) ∧ info N v q := by
  have r := @play T z ht hw
  have e := @useRepl Var _ _ T wheel z (fun w => ∀ l,
    (wheel:ℤ) ∣ sample (model T) w l - model T l)
    (fun w => passGrid (@bounds T wheel (model T) w) fun h0 l => (h0 l).2)
  generalize (z ∈ grid Var T wheel) = P at e r ⊢
  intro hz N v h j x hx q
  obtain ⟨ok,hl,hu,_⟩ := r hz _ _ hx
  change 109*(N:ℤ) ≤ 10*x at hl
  change 10*(x:ℤ) ≤ 114*(N:ℤ) at hu
  have he : 0 ≤ extra v j ∧ 10*extra v j ≤ (N:ℤ) := by
    have := h.ds
    have := h.ss
    fin_cases j <;> simp [extra] <;> omega
  have qb : 108*(N:ℤ) ≤ 10*q ∧ 10*q ≤ 115*(N:ℤ) := by unfold q; omega
  obtain ⟨y,hy,hx'⟩ := mem_image.mp hx
  let i := groupOf j
  let u := sample (model T) (repl (.base i) z y)
  have h0 (l : Fin 12) (hi : l.val ≠ i.val + 5) : u l = v l := by
    simp [u,v,move,hi]
  have hh : H u = H v := h0 0 (by simp)
  have hs : S u = S v := h0 1 (by simp)
  have hd : D u = D v := by
    funext a
    simp only [D,h0 2 (by simp),h0 3 (by simp),h0 4 (by simp)]
  have hxx : X u (groupOf j) = (x:ℤ) := by
    change (X u (groupOf j)).toNat = x at hx'
    have := h.big
    omega
  have data := (initial hw (e hz (.base i) y (mem_filter.mp hy).1)).2.2.2 j
  change (row u j % 3 = if j = 4 then 2 else 1) ∧
    (5:ℤ) ∣ H u + 2*S u - row u j ∧
    (∀ d ∈ arms u, (11:ℤ) ∣ H u + S u - (row u j+d) ∨ (19:ℤ) ∣ H u + S u - (row u j+d)) at data
  have eq : row u j = q := by simp only [row,hxx,q,extra,hd]
  rw [eq,hh,hs,show arms u = arms v by simp [arms,hd]] at data
  exact ⟨data.1,qb,data.2.1,data.2.2,rowPrimes h j x q ok rfl (by omega) (by omega)⟩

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

theorem ready {T m : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) (hw : wheel ∣ T)
    {U : USet} {t : Picks} :
    z ∈ grid Var T wheel →
    let N := scale*T
    let v := sample (model T) z
    Dry N m v U t →
    (∀ i, U i ⊆ pool T z (idx i)) →
    (∀ i, t i ∈ pool T z (pad i)) →
    (∀ i, ∀ x ∈ U i, ∀ a ∈ arms v, ((x:ℤ)+a).toNat.Prime → a = D v i) →
    (∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v) →
    Ready N m v U t := by
  have r := @play T z ht hw
  have f := @fromPool T z ht hw
  have e := @bounds T wheel (model T) z
  generalize (z ∈ grid Var T wheel) = P at r f e ⊢
  intro hz N v h hu hp rare' only'
  obtain ⟨_,par,divD,_⟩ := initial hw (v := v) (fun i => (e hz i).2)
  have hr := h.toRangeData
  have facts : ∀ (j : Fin 10) (x : ℕ), x ∈ pool T z (groupOf j) →
      ((x:ℤ)+extra v j) % 3 = (if j = 4 then 2 else 1) ∧ info N v (x+extra v j) :=
    f hz hr
  have anchor : (t 0:ℤ) % 3 = 2 ∧ info N v (t 0) := by
    simpa [extra] using facts 4 (t 0) (hp 0)
  have coreFacts (x : ℤ) (hx : x ∈ core v U t) : x % 3 = 1 ∧ info N v x := by
    obtain ⟨j,y,hy,hj,rfl⟩ := coreRep (pool T z) hu hp x hx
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
  obtain ⟨ho,hl,_⟩ := r hz _ x (hu i hx)
  have prime := (ho.2 d hm).1
  change 109*(N:ℤ) ≤ 10*x at hl
  have hn : 0 ≤ d := by
    rw [he]
    obtain ⟨h1,h2,h3,_⟩ := hr.ds
    fin_cases i <;> simp [D] at h1 h2 h3 ⊢ <;> omega
  rwa [show ((x:ℤ)+d).toNat = ((x:ℤ)+d).natAbs by omega]

end VertexQ
