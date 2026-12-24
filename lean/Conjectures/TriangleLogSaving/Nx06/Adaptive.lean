import Conjectures.TriangleLogSaving.Nx06.Sizes
import Conjectures.TriangleLogSaving.Nx06.TwoCuts

namespace XFour
open Finset

def resolves (p : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  ∀ a b : ℕ → ℝ, good p a → good p b → sc a C ^ 2 = sc b C ^ 2 → sameD a b

variable {p a b c d : ℕ → ℝ}

lemma sameD.trans (h : sameD a b) (e : sameD b c) : sameD a c :=
  fun x hx => (h x hx).trans (e x hx)

/-- If one solution pair differs on more than two rows,
    there cannot be a third solution in that fibre. -/
lemma transport (pa : good p a) (pb : good p b) (pc : good p c) (pd : good p d)
    (ab : duo a b) (cd : duo c d) (size : (delta a b).card ≠ 2)
    (C : Finset ℕ) (eq : sc c C ^ 2 = sc d C ^ 2) :
    sc a C ^ 2 = sc b C ^ 2 := by
  have dich (q : ℕ → ℝ) (pq : good p q) : sameD q a ∨ sameD q b := by
    by_contra! h
    exact size (triple.sizes (a := a) (b := b) (c := q)
      ⟨ab,pa.join pq (fun x => h.1 x.symm),pb.join pq (fun x => h.2 x.symm)⟩).1
  rcases dich c pc with ca|cb <;> rcases dich d pd with da|db
  · exact (cd.ne (ca.trans da.symm)).elim
  · rwa [ca.atSet C,db.atSet C] at eq
  · rw [cb.atSet C,da.atSet C] at eq
    exact eq.symm
  · exact (cd.ne (cb.trans db.symm)).elim

lemma adaptive (both : ∀ a b : ℕ → ℝ, duo a b →
    sc a {48,49} ^ 2 = sc b {48,49} ^ 2 → sc a {48,67} ^ 2 = sc b {48,67} ^ 2 → False)
    (p : ℕ → ℝ) (pos : ∀ i ∈ D, 0 < p i) : resolves p {48,49} ∨ resolves p {48,67} := by
  by_contra! bad
  obtain ⟨h,k⟩ := bad
  unfold resolves at h k
  push Not at h k
  obtain ⟨a,b,pa,pb,h,ne⟩ := h
  obtain ⟨c,d,pc,pd,k,nf⟩ := k
  have ab := pa.join pb ne
  have cd := pc.join pd nf
  have two : (delta a b).card = 2 :=
    by_contra fun z => both a b ab h (transport pa pb pc pd ab cd z _ k)
  have second : (delta c d).card = 2 :=
    by_contra fun z => both c d cd (transport pc pd pa pb cd ab z _ h) k
  have le := (card_le_card
    (union_subset (subsetChanges pa pb) (subsetChanges pc pd)))
  have lim : (changes p).card ≤ 3 := by
    have pp : good p p := ⟨pos,fun _ _ => rfl⟩
    by_cases same : sameD p a
    · exact bound (pp.join pb (fun eq => ne (same.symm.trans eq)))
    · exact bound (pp.join pa same)
  have t := le.trans lim
  rw [onlySecond c d cd second k] at t
  rcases onlyFirst a b ab two h with e|e
  · rw [e] at t
    exact (by decide : ¬ (({38,90} : Finset ℕ) ∪ {45,109}).card ≤ 3) t
  · rw [e] at t
    exact (by decide : ¬ (({70,150} : Finset ℕ) ∪ {45,109}).card ≤ 3) t
end XFour
