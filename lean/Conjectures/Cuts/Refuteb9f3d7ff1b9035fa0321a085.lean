import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Stars
import Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085.Linear

theorem Conjectures.Cuts.Refuteb9f3d7ff1b9035fa0321a085 : ¬ (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let D := Finset.range 171
let idx := fun q : ℕ => (Q.filter fun x => x < q).card
let realCut := fun V : Finset ℕ => (cut V).image idx
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let I := Finset.range 176
let P := Finset.range 28
let K := Finset.Ico 28 176
let enc := fun U : Finset ℕ =>
  ∃ V ∈ (Finset.range 169).powerset, realCut V = U ∨ realCut V = D \ U
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 176 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card ≤ 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∃ (r : ℕ → Finset ℕ) (owner : ℕ → ℕ), design r owner) := by
  classical
  rintro ⟨r,host,sub,distinct,hd,free,sz,dbl,ch,dis,hit,real,hr⟩
  have hr' : KCSix.robust KCSix.D (KCSix.I.image r) id := by
    intro e he w v hw hv h
    apply hr e he w v hw hv
    intro s hs
    obtain ⟨i,hi,hsi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
    have sd : s ⊆ KCSix.D := hsi ▸ sub i hi
    have hh : KCSix.lin KCSix.D s w ^ 2 = KCSix.lin KCSix.D s v ^ 2 := h s hs
    rw [← KCSix.signFormula sd,← KCSix.signFormula sd] at hh
    exact hh
  let F : KCSix.Design :=
    ⟨r,host,sub,hd,fun i hi => (ch i hi).2,fun i hi => (ch i hi).1,dis,
      fun p hp => (sz p hp).2.1,free,hr'⟩
  have g : F.Rules := ⟨fun p hp => (sz p hp).2.2,dbl,hit⟩
  have lo : F.Lower := fun p hp => (sz p hp).1
  have inj : Set.InjOn F.r (↑KCSix.I : Set ℕ) :=
    Finset.card_image_iff.mp (by change (KCSix.I.image r).card = KCSix.I.card; simpa [KCSix.I] using distinct)
  refine KCSix.Design.combine g lo (KCSix.Design.onePerParent lo g) inj ?_
  intro i hi
  obtain ⟨s,hs,m⟩ := real i hi
  change JNine.clear (r i)
  refine JNine.realizable (Finset.mem_powerset.mp hs) ?_ (sub i hi)
  simp only [ite_not,JNine.cut,JNine.D,PhaseRows.bit,PhaseRows.rowset] at m ⊢
  exact m

