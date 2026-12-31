import Conjectures.TriangleLogSaving.Gr05.Discard
import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

def detours (N u v : ℕ) : Finset ℤ :=
  let U := (u:ℤ)-4*N
  let V := (v:ℤ)-4*N
  {0,U,-U,V,-V}

private def atomS (n z : ℕ) (a : ℤ) := ((n:ℤ)-z-a).toNat

private lemma pairS {n : ℕ} {T : Finset ℕ} {D : Finset ℤ} (hs : spaced T D)
    (a b : ℤ) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (he : ∀ z ∈ T, ∀ d ∈ D, (atomS n z d:ℤ) = (n:ℤ)-z-d) :
    ∃ P : Finset ℕ,
      (∀ p, p ∈ P ↔ ∃ z ∈ T, p = atomS n z a ∨ p = atomS n z b) ∧
      (∀ f : ℤ → ℝ, (∑ p ∈ P, f p) =
        ∑ z ∈ T, (f ((n:ℤ)-z-a) + f ((n:ℤ)-z-b))) ∧ 2*T.card = P.card := by
  let I := fun d => T.image (fun z => atomS n z d)
  have inj (d) (hd : d ∈ D) : Set.InjOn (fun z => atomS n z d) T := by
    intro x hx y hy h
    change atomS n x d = atomS n y d at h
    have := he x hx d hd
    have := he y hy d hd
    omega
  have dis : Disjoint (I a) (I b) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hq
    have e1 := he x hx a ha
    have e2 := he y hy b hb
    have eq := hs x hx y hy a ha b hb (by omega)
    omega
  refine ⟨I a ∪ I b,?_,?_,?_⟩
  · intro p
    simp only [I,mem_union,mem_image]
    grind
  · intro f
    rw [sum_union dis, sum_add_distrib, sum_image (inj a ha), sum_image (inj b hb)]
    exact congrArg₂ (· + ·) (sum_congr rfl (fun z hz => congrArg f (he z hz a ha)))
      (sum_congr rfl (fun z hz => congrArg f (he z hz b hb)))
  · rw [card_union_of_disjoint dis,card_image_of_injOn (inj a ha),
      card_image_of_injOn (inj b hb),two_mul]

private lemma armS {N n z w : ℕ} (hN : 100 ≤ N) (hn : n ∈ targ N) (hc : z ∈ cent N) (hw : w ∈ off N)
    (h : arm N n z w) (hs : ¬((z:ℤ)+(-((w:ℤ)-4*N)-n)).natAbs.Prime) :
    let d := (w:ℤ)-4*N
    ((atomS n z d:ℤ) = (n:ℤ)-z-d ∧ atomS n z d ∈ Aset n ∧ atomS n z d ∈ Bset n) ∧
    ((atomS n z (-d):ℤ) = (n:ℤ)-z-(-d) ∧ atomS n z (-d) ∉ Aset n ∧ atomS n z (-d) ∈ Bset n) := by
  simp only [targ, cent, off, mem_Icc] at hn hc hw
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp only [area,mem_Icc] at h1 h2
  have ha (x : ℕ) (hx : 12*N ≤ x ∧ x ≤ 16*N) : n-x ∈ arena n := by
    simp only [arena,mem_filter,mem_Icc]
    omega
  have hb (x : ℕ) (hx : 12*N ≤ x ∧ x ≤ 16*N) (hp : x.Prime) : n-x ∈ Bset n := by
    refine mem_filter.mpr ⟨ha x hx,?_⟩
    rwa [show n-(n-x) = x by omega]
  have hh : atomS n z ((w:ℤ)-4*N) = n-hi N z w := by unfold atomS hi; omega
  have hl : atomS n z (-((w:ℤ)-4*N)) = n-lo N z w := by unfold atomS lo; omega
  have he : ((z:ℤ)+(-((w:ℤ)-4*N)-n)).natAbs = n-lo N z w := by unfold lo at h2 ⊢; omega
  rw [he] at hs
  dsimp only
  rw [hh,hl]
  exact ⟨⟨by unfold hi at h1 ⊢; omega,mem_filter.mpr ⟨ha _ h1,h5⟩,hb _ h1 h3⟩,
    ⟨by unfold lo at h2 ⊢; omega,fun hm => hs (mem_filter.mp hm).2,hb _ h2 h4⟩⟩

theorem shape {N n u v : ℕ} (hN : 100 ≤ N) (hn : n ∈ targ N) (hu : u ∈ off N)
    (hv : v ∈ off N) (hg : good N u v) {T : Finset ℕ} (ht : T ⊆ safeRows N n u v)
    (hs : spaced T (detours N u v)) :
    let U := (u:ℤ)-4*N
    let V := (v:ℤ)-4*N
    ∃ P Q : Finset ℕ, Print n T P Q U V ∧ P ⊆ Aset n ∧ P ∪ Q ⊆ Bset n ∧ Disjoint Q (Aset n) ∧
      (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+(U+V)) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
      back n T ⊆ free n P Q ∧ 2*T.card = P.card := by
  intro U V
  have hneq : U ≠ V ∧ U+V ≠ 0 ∧ U ≠ 0 ∧ V ≠ 0 := by
    simp only [U,V,good,off,mem_Icc] at hg hu hv ⊢
    omega
  have du (z) (hz : z ∈ T) := by
    obtain ⟨hr,he⟩ := mem_filter.mp (ht hz)
    obtain ⟨hc,h1,_,_⟩ := mem_filter.mp hr
    exact armS hN hn hc hu h1 (he _ (by simp [extras]))
  have dv (z) (hz : z ∈ T) := by
    obtain ⟨hr,he⟩ := mem_filter.mp (ht hz)
    obtain ⟨hc,_,h2,_⟩ := mem_filter.mp hr
    exact armS hN hn hc hv h2 (he _ (by simp [extras]))
  have mid (z) (hz : z ∈ T) : z ≤ n ∧ n-z ∈ Uset n ∧ n-z ∉ Aset n := by
    obtain ⟨hr,he⟩ := mem_filter.mp (ht hz)
    obtain ⟨hc,_,_,hcl⟩ := mem_filter.mp hr
    simp only [targ,cent,mem_Icc] at hc hn
    refine ⟨by omega,mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · simp only [arena,mem_filter,mem_Icc]
      omega
    · rw [show n-(n-z) = z by omega]
      exact clean_weak (by omega) (by omega) hcl
    · have h := he (-(n:ℤ)) (by simp [extras])
      rw [show ((z:ℤ)+ -(n:ℤ)).natAbs = n-z by omega] at h
      exact fun hm => h (mem_filter.mp hm).2
  have he (z) (hz : z ∈ T) (a) (ha : a ∈ detours N u v) :
      (atomS n z a:ℤ) = (n:ℤ)-z-a := by
    simp only [detours,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · have := (mid z hz).1
      unfold atomS
      omega
    · exact (du z hz).1.1
    · exact (du z hz).2.1
    · exact (dv z hz).1.1
    · exact (dv z hz).2.1
  obtain ⟨P,hP,sp,hcard⟩ := pairS hs U V (by simp [detours,U]) (by simp [detours,V]) hneq.1 he
  obtain ⟨Q,hQ,sq,_⟩ := pairS hs (-U) (-V) (by simp [detours,U]) (by simp [detours,V])
    (fun h => hneq.1 (neg_injective h)) he
  have pa (p) (hp : p ∈ P) : p ∈ Aset n ∧ p ∈ Bset n := by
    obtain ⟨z,hz,rfl|rfl⟩ := (hP p).mp hp
    · exact (du z hz).1.2
    · exact (dv z hz).1.2
  have qa (q) (hq : q ∈ Q) : q ∉ Aset n ∧ q ∈ Bset n := by
    obtain ⟨z,hz,rfl|rfl⟩ := (hQ q).mp hq
    · exact (du z hz).2.2
    · exact (dv z hz).2.2
  simp only [sub_neg_eq_add] at sq
  refine ⟨P,Q,⟨hneq.1,hneq.2.1,sp,sq⟩,fun _ h => (pa _ h).1,?_,
    disjoint_left.mpr (fun _ h => (qa _ h).1),?_,?_,hcard⟩
  · intro x hx
    exact (mem_union.mp hx).elim (fun h => (pa _ h).2) (fun h => (qa _ h).2)
  · have shift (z) (hz : z ∈ T) :
        (atomS n z U:ℤ)+(U+V) = atomS n z (-V) ∧
        (atomS n z V:ℤ)+(U+V) = atomS n z (-U) := by
      dsimp only [U,V]
      rw [(du z hz).1.1,(dv z hz).1.1,(dv z hz).2.1,(du z hz).2.1]
      constructor <;> ring
    intro x
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨z,hz,rfl|rfl⟩ := (hP p).mp hp
      · exact ⟨_,(hQ _).mpr ⟨z,hz,Or.inr rfl⟩,(shift z hz).1⟩
      · exact ⟨_,(hQ _).mpr ⟨z,hz,Or.inl rfl⟩,(shift z hz).2⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨z,hz,rfl|rfl⟩ := (hQ q).mp hq
      · exact ⟨_,(hP _).mpr ⟨z,hz,Or.inr rfl⟩,(shift z hz).2.symm⟩
      · exact ⟨_,(hP _).mpr ⟨z,hz,Or.inl rfl⟩,(shift z hz).1.symm⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hle,hm,hnp⟩ := mid z hz
    refine mem_sdiff.mpr ⟨hm,?_⟩
    simp only [mem_union]
    rintro ((h|h)|h)
    · exact hnp h
    · exact hnp (pa _ h).1
    have ban (y) (hy : y ∈ T) (a) (ha : a ∈ detours N u v) (hne : a ≠ 0)
        (eq : n-z = atomS n y a) : False := by
      have := he y hy a ha
      have := hs z hz y hy 0 (by simp [detours]) a ha (by omega)
      omega
    obtain ⟨y,hy,h|h⟩ := (hQ _).mp h
    · exact ban y hy (-U) (by simp [detours,U]) (neg_ne_zero.mpr hneq.2.2.1) h
    · exact ban y hy (-V) (by simp [detours,V]) (neg_ne_zero.mpr hneq.2.2.2) h

end Crown
