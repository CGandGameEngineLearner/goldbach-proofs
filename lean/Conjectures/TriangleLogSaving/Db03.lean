import Conjectures.TriangleLogSaving.Db03.Price
import Conjectures.TriangleLogSaving.Db03.Upper
import Conjectures.TriangleLogSaving.Db03.Flow
import Conjectures.TriangleLogSaving.Db03.Div
import Conjectures.TriangleLogSaving.Db03.Clip
import Conjectures.TriangleLogSaving.Db03.Make

theorem Conjectures.TriangleLogSaving.Db03 : (open scoped Classical in
∀ N D : ℕ, 1024 ≤ N → Even N →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
X ≤ D^2 → 2*D < X →
let C := R.filter fun x => ¬x.Prime
let l := fun x : ℕ => x.minFac
let r := fun x : ℕ => if x/l x ≤ D ∧ l x ≠ x/l x then x/l x else 0
∀ p : ℕ, p.Prime → 5 ≤ p →
let cost := fun c : ℕ → ZMod p => ∑ x ∈ C,
 let u := (c (l x)+c (r x)).val
 min u (p-u)
let A := R.filter Nat.Prime
let val := fun u : ℕ → ℝ => ∑ x ∈ A, u x
let ok := fun (u v : ℕ → ℝ) =>
 (∀ x ∈ R, u x ∈ Set.Icc (0:ℝ) 1 ∧ v x ∈ Set.Icc (0:ℝ) 1) ∧
 ∀ d ∈ Finset.Icc 1 D,
  (∑ x ∈ R.filter (fun x => d ∣ x), u x) = (∑ x ∈ R.filter (fun x => d ∣ x), v x)
∃ c : ℕ → ZMod p, c 0 = 1 ∧ (∀ b : ℕ → ZMod p, b 0 = 1 → cost c ≤ cost b) ∧
 let m : ℝ := (min (2*A.card) (cost c) : ℕ)
 (∀ u v, ok u v → 2*|val u-val v| ≤ m) ∧
 ∃ u v, ok u v ∧ (∀ x ∈ R, u x ∈ ({0,1/2,1} : Set ℝ) ∧ v x ∈ ({0,1/2,1} : Set ℝ)) ∧
  2*|val u-val v| = m) := by
  classical
  intro N D hn he X I R hx hd C l r p _ hp cost A val ok
  have : NeZero p := ⟨by omega⟩
  have hu : R = A ∪ C := by
    ext x
    simp only [A, C, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdis : Disjoint A C := Finset.disjoint_left.mpr fun _ ha hc =>
    (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp ha).2
  have hr : ∀ w, Dble.reads D R w ↔
      ((∑ x ∈ R, w x) = 0 ∧ Dble.conserv C l r w) := Dble.resolve N D hn he hx hd
  obtain ⟨c,hc,hmin⟩ := Dble.minim (p := p) C l r
  refine ⟨c,hc,hmin,?_⟩
  intro m
  constructor
  · intro u v h
    apply Dble.upper R A C l r hu hdis c hc (Dble.clip hp) u v h.1
    exact (hr _).mp (fun d hD => by rw [Finset.sum_sub_distrib, h.2 d hD, sub_self])
  let k := min (2*A.card) (cost c)
  have hcap (U : Set Dble.V) (hs : (0,true) ∈ U) (ht : (0,false) ∉ U) :
      k ≤ Dble.cap C l r U := by
    obtain ⟨a,ha,h⟩ := Dble.price C l r (Dble.unitFee hp) U hs ht
    exact (min_le_right _ _).trans ((hmin a ha).trans h)
  obtain ⟨f,hf,eq⟩ := Dble.flow (Dble.edges C) (Dble.leftV l r) (Dble.rightV l r)
    (0,true) (0,false) (by decide) k hcap
  obtain ⟨ha,hb,hg⟩ := Dble.from_net C l r k f hf eq
  obtain ⟨u,v,h1,h2,h3,h4,h5⟩ := Dble.make R A C hu hdis (Dble.avg f) ha k (min_le_left _ _) hb
  have hz : Dble.reads D R (fun x => u x - v x) := by
    refine (hr _).mpr ⟨h4, fun t => ?_⟩
    rw [Finset.sum_congr (s₁ := C) rfl h3]
    refine Eq.trans (Finset.sum_congr rfl fun x h => ?_) (hg t)
    exact congrArg (· * (t (l x) + t (r x))) (h3 x h)
  refine ⟨u,v,⟨h1,fun d hD => ?_⟩,h2,h5⟩
  have h := hz d hD
  rw [Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h
