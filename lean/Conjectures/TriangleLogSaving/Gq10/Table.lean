import Conjectures.TriangleLogSaving.Gq10.Setup
import Conjectures.TriangleLogSaving.Gq10.Sample
import Conjectures.TriangleLogSaving.Gq10.Ground

-- Adapted from our GQ05 Table and our private GL06 Table with seven row groups.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open EngineD

def rowok (T : ℕ) (base : V) (i : Fin 7) (z : Var → ℕ) :=
  let v := sample base z
  okRow (scale*T) v (X v i) i

def pool (T : ℕ) (base : V) (z : Var → ℕ) (i : Fin 7) :=
  ((cells T wheel).filter (fun y => rowok T base i (repl (.base i) z y))).image fun y =>
    (X (sample base (repl (.base i) z y)) i).toNat

private theorem stay (v : V) (z : Var → ℕ) (j : Fin 7) (y : ℕ) :
    let u := sample v (repl (.base j) z y)
    let w := sample v z
    H u = H w ∧ S u = S w ∧ D u = D w ∧ arms u = arms w ∧ fs u = fs w ∧ gs u = gs w ∧
      (∀ i, i ≠ j → X u i = X w i) := by
  intro u w
  have h (i : Fin 12) (hi : i.val ≠ j.val + 5) : u i = w i := by
    simp [u,w,move,hi]
  have hh : H u = H w := h 0 (by simp)
  have hs : S u = S w := h 1 (by simp)
  have hd : D u = D w := by
    funext i
    simp only [D,h 2 (by simp),h 3 (by simp),h 4 (by simp)]
  have hl : loc u = loc w := by
    funext k
    simp only [loc,extra,tag,hh,hs,hd]
  refine ⟨hh,hs,hd,by simp [arms,hd],by funext i; simp [fs,hl],by funext i; simp [gs,hl],?_⟩
  intro i hi
  exact h ⟨i.val+5, by omega⟩ (by simp; omega)

theorem others (T : ℕ) (base : V) (z : Var → ℕ) (i j : Fin 7) (hne : i ≠ j) (y : ℕ) :
    rowok T base i (repl (.base j) z y) ↔ rowok T base i z := by
  obtain ⟨_,_,_,_,hf,hg,hx⟩ := stay base z j y
  simp only [rowok,okRow,hf,hg,hx i hne]

theorem offsetEq {i : Fin 7} (v : V) (k : K) (h : groupOf k.1 = i) :
    X v i + loc v k = if k.2 = 2 then -test k v else test k v := by
  simp only [loc,test,row,h]
  split
  · next he => rw [he]; simp [tag]; ring
  · ring

private lemma passGrid {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R := fun h => g (f h)

private theorem samplePlace {T M : ℕ} {base : V} (ht : 1 ≤ T) (hb : ValidBase T base) {z : Var → ℕ} :
    z ∈ grid Var T M → RangeData (scale*T) (sample base z) :=
  passGrid (@bounds T M base z) fun h => place ht hb fun i => (h i).1

theorem table {T : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base)
   (gate : (Var → ℕ) → Prop) :
   z ∈ grid Var T wheel → ∀ F : Finset (Fin 7),
   wins gate (scale*T) (univ.filter fun k : K => groupOf k.1 ∈ F)
     (chosen.filter fun k => groupOf k.1 ∈ F) (valAt base) z ↔ gate z ∧ ∀ i ∈ F, rowok T base i z := by
  have h := @samplePlace T wheel base ht hb z
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  intro hz F
  let v := sample base z
  have hl (k : K) : 8*((scale*T:ℕ):ℤ) ≤ test k v := (space (h hz) k).1
  have he (k : K) : (test k v).natAbs = (test k v).toNat := by
    have := hl k
    omega
  constructor
  · intro hw
    refine ⟨hw.1.1,?_⟩
    intro i hi
    change okRow (scale*T) v (X v i) i
    constructor
    · intro a ha p hp
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      have eq := (mem_filter.mp hk).2
      rw [offsetEq v k eq]
      have hn : ¬ (p:ℤ) ∣ test k v :=
        hw.1.2 k (mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hi⟩) p hp
      split <;> simpa using hn
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨hk,eq⟩ := mem_filter.mp hk
      rw [offsetEq v k eq]
      have hp : (test k v).toNat.Prime := hw.2 k (mem_filter.mpr ⟨hk,eq.symm ▸ hi⟩)
      have := hl k
      split <;> simp only [Int.natAbs_neg, he] <;> exact ⟨hp,by omega⟩
  rintro ⟨hg,hw⟩
  refine ⟨⟨hg,?_⟩,?_⟩
  · intro k hk p hp
    have hn := (hw _ (mem_filter.mp hk).2).1 (loc v k)
      (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩) p hp
    change ¬ (p:ℤ) ∣ X v (groupOf k.1) + loc v k at hn
    rw [offsetEq v k rfl] at hn
    change ¬ (p:ℤ) ∣ test k v
    split at hn <;> simpa using hn
  · intro k hk
    obtain ⟨hk,hi⟩ := mem_filter.mp hk
    have hp := ((hw _ hi).2 (loc v k)
      (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,rfl⟩,rfl⟩)).1
    change (X v (groupOf k.1) + loc v k).natAbs.Prime at hp
    rw [offsetEq v k rfl] at hp
    change (test k v).toNat.Prime
    split at hp <;> simpa only [Int.natAbs_neg,he] using hp

private theorem useRepl {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ} {z : I → ℕ}
    {R : (I → ℕ) → Prop} (h : ∀ w, w ∈ grid I T M → R w) :
    z ∈ grid I T M → ∀ a y, y ∈ cells T M → R (repl a z y) :=
  fun hz a _ hy => h _ (repl_grid hz a hy)

private theorem replRange {T : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base) :
    z ∈ grid Var T wheel → ∀ (i : Fin 7) (y : ℕ), y ∈ cells T wheel →
      RangeData (scale*T) (sample base (repl (.base i) z y)) := by
  have h := @useRepl Var _ _ T wheel z (fun w => RangeData (scale*T) (sample base w))
    (@samplePlace T wheel base ht hb)
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  exact fun hz i y hy => h hz (.base i) y hy

theorem poolsize {T : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base) :
    z ∈ grid Var T wheel → ∀ i : Fin 7,
    (pool T base z i).card = ((cells T wheel).filter (fun y => rowok T base i (repl (.base i) z y))).card := by
  have h := @replRange T base z ht hb
  generalize (z ∈ grid Var T wheel) = P at h ⊢
  intro hz i
  apply card_image_of_injOn
  intro a ha b hb he
  have pos (y : ℕ) (hy : y ∈ cells T wheel) :
      (X (sample base (repl (.base i) z y)) i).toNat =
        (X (sample base z) i + ((y:ℤ)-z (.base i))).toNat ∧
      0 ≤ X (sample base z) i + ((y:ℤ)-z (.base i)) := by
    have hl := (h hz i y hy).xx i
    simp only [X,move,ite_true] at hl ⊢
    exact ⟨trivial,by omega⟩
  obtain ⟨ea,pa⟩ := pos a (mem_filter.mp ha).1
  obtain ⟨eb,pb⟩ := pos b (mem_filter.mp hb).1
  dsimp only at he
  omega

private lemma repRow (v : V) (i : Fin 7) :
    ∃ j : Fin 10, row v j = X v i ∧ (j = 4 ↔ i = 4) := by
  refine ⟨![0,1,2,3,4,5,8] i,?_⟩
  fin_cases i <;> simp [row,groupOf,extra]

theorem play {T : ℕ} {base : V} {z : Var → ℕ} (ht : 1 ≤ T) (hb : ValidBase T base) :
    z ∈ grid Var T wheel → ∀ (i : Fin 7) (x : ℕ), x ∈ pool T base z i →
    let N := scale*T
    let v := sample base z
    okRow N v x i ∧ 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) ∧
    ((x:ℤ) % 5 = if i = 4 then 4 else 1) := by
  have h := @replRange T base z ht hb
  have e := @useRepl Var _ _ T wheel z (fun w => ∀ l,
    (wheel:ℤ) ∣ sample base w l - base l)
    (fun w => passGrid (@bounds T wheel base w) fun h0 l => (h0 l).2)
  generalize (z ∈ grid Var T wheel) = P at h e ⊢
  intro hz i x hx N v
  obtain ⟨y,hy,hx'⟩ := mem_image.mp hx
  obtain ⟨hy,ho⟩ := mem_filter.mp hy
  let u := sample base (repl (.base i) z y)
  have hr : RangeData N u := h hz i y hy
  have hl := hr.xx i
  have xu : (x:ℤ) = X u i := by
    change (X u i).toNat = x at hx'
    omega
  obtain ⟨_,_,_,_,hf,hg,_⟩ := stay base z i y
  obtain ⟨j,hj,hji⟩ := repRow u i
  have data := (hb.2 u (e hz (.base i) y hy)).2.2.2 j
  rw [hj, if_congr hji rfl rfl] at data
  rw [xu]
  refine ⟨?_,hl.1,hl.2,data⟩
  simpa only [rowok,okRow,hf,hg] using ho

end DenseQ
