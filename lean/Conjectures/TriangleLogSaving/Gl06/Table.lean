import Conjectures.TriangleLogSaving.Gl06.Setup
import Conjectures.TriangleLogSaving.Gl06.Sample
import Conjectures.TriangleLogSaving.Gl06.Cut
import Conjectures.TriangleLogSaving.Gl06.Ground

open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace SpanG

def rowok (T : ℕ) (i : Fin 6) (z : Var → ℕ) :=
  let v := sample (model T) z
  okRow (scale*T) v (X v i) i

def pool (T : ℕ) (z : Var → ℕ) (i : Fin 6) :=
  ((cells T wheel).filter (fun y => rowok T i (repl (.base i) z y))).image fun y =>
    (X (sample (model T) (repl (.base i) z y)) i).toNat

theorem stay (v : V) (z : Var → ℕ) (j : Fin 6) (y : ℕ) :
    let u := sample v (repl (.base j) z y)
    let w := sample v z
    H u = H w ∧ S u = S w ∧ D u = D w ∧ arms u = arms w ∧ fs u = fs w ∧ gs u = gs w ∧
      (∀ i, i ≠ j → X u i = X w i) := by
  intro u w
  have h (i : Fin 12) (hi : i.val ≠ j.val + 6) : u i = w i := by
    simp [u,w,move,hi]
  have hh : H u = H w := h 0 (by simp)
  have hs : S u = S w := h 1 (by simp)
  have hd : D u = D w := funext fun i => h ⟨i.val+2, by omega⟩ (by simp; omega)
  have hl : loc u = loc w := by
    funext k
    simp only [loc,extra,diff,off,tag,hh,hs,hd]
  refine ⟨hh,hs,hd,by simp [arms,hd],by funext i; simp [fs,hl],by funext i; simp [gs,hl],?_⟩
  intro i hi
  exact h ⟨i.val+6, by omega⟩ (by simp; omega)

theorem others (T : ℕ) (z : Var → ℕ) (i j : Fin 6) (hne : i ≠ j) (y : ℕ) :
    rowok T i (repl (.base j) z y) ↔ rowok T i z := by
  obtain ⟨_,_,_,_,hf,hg,hx⟩ := stay (model T) z j y
  simp only [rowok,okRow,hf,hg,hx i hne]

private lemma offsetEq {i : Fin 6} (v : V) (k : K) (h : groupOf k.1 = i) :
    X v i + loc v k = if k.2 = 2 then -test k v else test k v := by
  simp only [loc,off,test,row,h]
  split <;> ring

theorem table {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) :
    z ∈ grid Var T wheel → wins (scale*T) univ chosen (valAt (model T)) z → ∀ i, rowok T i z := by
  have h := @place T wheel ht z
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  intro hz hw i
  let v := sample (model T) z
  change okRow (scale*T) v (X v i) i
  constructor
  · intro a ha p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    rw [offsetEq v k (mem_filter.mp hk).2]
    have hn : ¬ (p:ℤ) ∣ test k v := hw.1 k (mem_univ _) p hp
    split <;> simpa using hn
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    rw [offsetEq v k (mem_filter.mp hk).2]
    have hp : (test k v).toNat.Prime := hw.2 k (mem_filter.mp hk).1
    have hl : 8*((scale*T:ℕ):ℤ) ≤ test k v := (space (h hz) k).1
    have he : (test k v).natAbs = (test k v).toNat := by omega
    split <;> simp only [Int.natAbs_neg, he] <;> exact ⟨hp,by omega⟩

private theorem useRepl {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ} {z : I → ℕ}
    {R : (I → ℕ) → Prop} (h : ∀ w, w ∈ grid I T M → R w) :
    z ∈ grid I T M → ∀ a y, y ∈ cells T M → R (repl a z y) :=
  fun hz a _ hy => h _ (repl_grid hz a hy)

private theorem replRange {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) :
    z ∈ grid Var T wheel → ∀ (i : Fin 6) (y : ℕ), y ∈ cells T wheel →
      RangeData (scale*T) (sample (model T) (repl (.base i) z y)) := by
  have h := @useRepl Var _ _ T wheel z (fun w => RangeData (scale*T) (sample (model T) w))
    (@place T wheel ht)
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  exact fun hz i y hy => h hz (.base i) y hy

theorem poolsize {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) :
    z ∈ grid Var T wheel → ∀ i : Fin 6,
    (pool T z i).card = ((cells T wheel).filter (fun y => rowok T i (repl (.base i) z y))).card := by
  have h := @replRange T z ht
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  intro hz i
  apply card_image_of_injOn
  intro a ha b hb he
  have pos (y : ℕ) (hy : y ∈ cells T wheel) :
      (X (sample (model T) (repl (.base i) z y)) i).toNat =
        (X (sample (model T) z) i + ((y:ℤ)-z (.base i))).toNat ∧
      0 ≤ X (sample (model T) z) i + ((y:ℤ)-z (.base i)) := by
    have hl := (h hz i y hy).xx i
    simp only [X,move,ite_true] at hl ⊢
    exact ⟨trivial,by omega⟩
  obtain ⟨ea,pa⟩ := pos a (mem_filter.mp ha).1
  obtain ⟨eb,pb⟩ := pos b (mem_filter.mp hb).1
  dsimp only at he
  omega

private lemma repRow (v : V) (i : Fin 6) :
    ∃ j : Fin 10, row v j = X v i ∧ (j = 1 ↔ i = 1) := by
  refine ⟨![0,1,2,4,6,8] i,?_⟩
  fin_cases i <;> simp [row,groupOf,extra]

theorem play {T : ℕ} {z : Var → ℕ} (ht : 1 ≤ T) (hw : wheel ∣ T) :
    z ∈ grid Var T wheel → ∀ (i : Fin 6) (x : ℕ), x ∈ pool T z i →
    let N := scale*T
    let v := sample (model T) z
    okRow N v x i ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) ∧
    ((x:ℤ) % 3 = if i = 1 then 2 else 1) ∧
    (5:ℤ) ∣ H v + 2*S v - x ∧
    (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (x+d) ∨ (19:ℤ) ∣ H v + S v - (x+d)) ∧
    (∀ j : Fin 6, i < j → (x:ℤ)+4*S v < X v j) := by
  have h := @replRange T z ht
  have e := @useRepl Var _ _ T wheel z _ (@initial T ht hw)
  generalize (z ∈ grid Var T wheel) = P at h e ⊢
  intro hz i x hx N v
  obtain ⟨y,hy,hx'⟩ := mem_image.mp hx
  obtain ⟨hy,ho⟩ := mem_filter.mp hy
  let u := sample (model T) (repl (.base i) z y)
  have hr : RangeData N u := h hz i y hy
  have hl := hr.xx i
  have xu : (x:ℤ) = X u i := by
    change (X u i).toNat = x at hx'
    omega
  obtain ⟨hh,hs,_,ha,hf,hg,hj⟩ := stay (model T) z i y
  obtain ⟨j,hj',hji⟩ := repRow u i
  have data := (e hz (.base i) y hy).2.2.2 j
  change H u = H v at hh
  change S u = S v at hs
  change arms u = arms v at ha
  change ∀ j, j ≠ i → X u j = X v j at hj
  change row u j = X u i at hj'
  dsimp only [u] at hj' hh hs ha
  simp only [hj',hji,hh,hs,ha] at data
  rw [xu]
  refine ⟨?_,hl.1,hl.2,data.1,data.2.1,data.2.2,?_⟩
  · simpa only [rowok,okRow,hf,hg] using ho
  · intro l hil
    simpa only [hj l hil.ne',show S u = S v from hs] using hr.sep i l hil

end SpanG
