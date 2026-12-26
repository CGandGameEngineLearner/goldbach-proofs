import Conjectures.TriangleLogSaving.Pb04.SwGift

namespace F.Switch.Dual
open Finset
open F.Run (sig row pool smaller fits noisy)

structure Plan where
  m : Frame
  drop : ℕ
  group : List ℕ
  donors : ℕ → Gift

def separated (p : Plan) (s : List ℕ) : Bool :=
  check p.m p.drop s || p.group.all fun v =>
    !(s.all (fun j => TQuad.adj (side v) (sig j))) &&
      check (update p.m (p.donors v)) p.drop s

def audit (p : Plan) : ℕ → List ℕ → List ℕ → Bool
| 0, s, u => separated p s && u.isEmpty
| n+1, s, u => separated p s && u.all (fun i => audit p n (i::s) (smaller u i))

def domain (p : Plan) := pool.filter fun i => i != p.drop
def part (p : Plan) (i : ℕ) := audit p 2 [i] (smaller (domain p) i)

structure Sound (p : Plan) (v : ℕ) : Prop where
  primary : initial p.m = true
  extra : warranted v (p.donors v) = true
  fits : Run.fits (blend p.m.a (p.donors v).v).f = true
  listed : v ∈ p.group
  success : audit p 3 [] (domain p) = true

variable {p : Plan} {v : ℕ} {z : ℕ → ℝ} {e : ℕ}

def Adjacent (p : Plan) (z : ℕ → ℝ) (e : ℕ) :=
  ∀ i ∈ range 184, i ≠ p.drop → ∀ j ∈ range 184, j ≠ p.drop → i ≠ j →
    noisy z e i → noisy z e j → TQuad.adj (sig i) (sig j) = true
def Extends (p : Plan) (v : ℕ) (z : ℕ → ℝ) (e : ℕ) :=
  lin (paint (side v)) z ≠ 0 →
  ∀ i ∈ range 184, i ≠ p.drop → noisy z e i → TQuad.adj (side v) (sig i) = true
def Active (p : Plan) (z : ℕ → ℝ) (e : ℕ) (s : List ℕ) :=
  ∀ j ∈ s, j ∈ range 184 ∧ j ≠ p.drop ∧ noisy z e j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem stableAt (hp : Sound p v) (he : Extends p v z e) {s : List ℕ}
    (hs : Active p z e s) (hc : separated p s = true) : Stable z p.drop s := by
  have hm := correct hp.primary z
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · exact stable hm h
  have hh := List.all_eq_true.mp h v hp.listed
  rw [Bool.and_eq_true] at hh
  have hz : lin (paint (side v)) z = 0 := by
    by_contra hn
    have hq : s.all (fun i => TQuad.adj (side v) (sig i)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨a,b,c⟩ := hs i hi
      exact he hn i a b c
    simp [hq] at hh
  exact stable (combine hm hp.extra hp.fits hz) hh.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem cleared (hp : Sound p v) (cross : Adjacent p z e) (he : Extends p v z e)
    (n : ℕ) (s u : List ℕ) (ch : audit p n s u = true) (hs : Active p z e s)
    (subset : ∀ i ∈ range 184, i ∉ p.drop :: s → noisy z e i → i ∈ u) :
    ∀ i ∈ range 184, i ∉ p.drop :: s → lin (row i) z = 0 := by
  classical
  induction n generalizing s u with
  | zero =>
    rw [audit,Bool.and_eq_true,List.isEmpty_iff] at ch
    intro i hi hn
    by_contra nz
    have emp : ∀ j ∈ range 184, j ∉ p.drop :: s → noisy z e j → False := by
      intro j hj hf no
      have h := subset j hj hf no
      simp [ch.2] at h
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (stableAt hp he hs ch.1 _ hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))
  | succ n ih =>
    rw [audit,Bool.and_eq_true] at ch
    let C := (range 184).filter fun i => i ∉ p.drop :: s ∧ noisy z e i
    by_cases hC : C.Nonempty
    · let j := C.max' hC
      have hj := C.max'_mem hC
      obtain ⟨hj',hj'',hnj⟩ := mem_filter.mp hj
      have hu := subset j hj' hj'' hnj
      have nj : j ≠ p.drop := fun e => hj'' (List.mem_cons.mpr (.inl e))
      have plus : Active p z e (j::s) := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl|h
        · exact ⟨hj',nj,hnj⟩
        exact hs _ h
      have res := ih (j::s) (smaller u j) (List.all_eq_true.mp ch.2 j hu) plus (by
        intro k hk kn nz
        simp only [List.mem_cons,not_or] at kn
        have ht : k ∉ p.drop :: s := fun h => (List.mem_cons.mp h).elim kn.1 kn.2.2
        have le : k ≤ j := Finset.le_max' C k (mem_filter.mpr ⟨hk,ht,nz⟩)
        exact List.mem_filter.mpr ⟨subset k hk ht nz,by
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (lt_of_le_of_ne le kn.2.1),cross j hj' nj k hk kn.1
            (Ne.symm kn.2.1) hnj nz⟩⟩)
      exfalso
      apply hnj.2
      refine stableAt hp he hs ch.1 _ hj' hj'' ?_
      intro k hk hf ne
      apply res k hk
      simp only [List.mem_cons,not_or] at hf ⊢
      exact ⟨hf.1,ne,hf.2⟩
    have emp : ∀ j ∈ range 184, j ∉ p.drop :: s → noisy z e j → False :=
      fun j hj hf no => hC ⟨j,mem_filter.mpr ⟨hj,hf,no⟩⟩
    intro i hi hn
    by_contra nz
    have ie : i = e := by by_contra ne; exact emp i hi hn ⟨ne,nz⟩
    subst i
    exact nz (stableAt hp he hs ch.1 _ hi hn (fun j hj hf ne => by
      by_contra hn'; exact emp j hj hf ⟨ne,hn'⟩))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem remove (hp : Sound p v) (cross : Adjacent p z e) (he : Extends p v z e) :
    ∀ i ∈ range 184, i ≠ p.drop → lin (row i) z = 0 := by
  have h := cleared hp cross he _ _ _ hp.success (by intro i hi; contradiction) (by
    intro i hi ne _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ne
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hi),bne_iff_ne.mpr ne⟩)
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

end F.Switch.Dual
