import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.States

/-!
We track both the action on finite points and the specialized reflection matrices modulo the
lifting ideal. Elements acting trivially preserve the congruences and the exact polynomial
lift.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Matrix

def quot (L : LiftHyp D) := Ideal.Quotient.mk (Ideal.span {L.F ^ L.m})
def mat (L : LiftHyp D) (w : Word) := (quot L).mapMatrix (L.φ.mapMatrix (wmat w))
lemma mat_app (L : LiftHyp D) (u v : Word) : mat L (u++v) = mat L u * mat L v := by
  simp only [mat,wmat_append,map_mul]

def Same (L : LiftHyp D) (F : E) (M : ℕ) (u v : Word) :=
  mat L u = mat L v ∧ F.mv (M:=M) u = F.mv v
def Ker (L : LiftHyp D) (F : E) (M : ℕ) (u : Word) :=
  mat L u = 1 ∧ ∀ p : State M, F.mv u p = p

lemma trivialKer (L : LiftHyp D) (F : E) (M : ℕ) : Ker L F M [] := by
  exact ⟨by simp [mat], fun _ => rfl⟩

lemma Ker.pair (h : Ker L F M w) (hu : Same L F M u v) : Ker L F M (u ++ w ++ v.reverse) := by
  constructor
  · rw [mat_app,mat_app,h.1,hu.1,mul_one]
    simp only [mat,← map_mul,wmat_mul_reverse,map_one]
  intro p
  rw [E.mv_app,E.mv_app,h.2,hu.2]
  exact act_act_reverse _ _ _ _ _ _

lemma Ker.conj (h : Ker L F M w) (u : Word) : Ker L F M (u ++ w ++ u.reverse) :=
  h.pair ⟨rfl,rfl⟩

lemma Ker.wrapped (h : Ker L F M w) (i : I) : Ker L F M (wrap i w) := h.conj [i]

lemma mv_red (F : E) (w : Word) (p : State M) : F.mv (red w) p = F.mv w p := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [red, show F.mv (i::w) p = vieta (F.K:ZMod M) F.a F.b F.c i (F.mv w p) from rfl, ← ih]
    cases he : red w with
    | nil => rfl
    | cons j w' =>
      simp only
      split_ifs with hij
      · subst j;exact (SurfaceCore.vieta_vieta _ _ _ _ _ _).symm
      rfl

lemma Ker.reduce (h : Ker L F M w) : Ker L F M (red w) :=
  ⟨by simpa only [mat,wmat_red] using h.1, fun p => (mv_red F w p).trans (h.2 p)⟩

lemma quot_eq {p q : Polynomial ℤ} : quot L p = quot L q ↔ L.F^L.m ∣ p-q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma Ker.exact (h : Ker L F M w) {e : ℕ} (hu : D.Exact e u) : D.Exact e (w++u) := by
  refine L.exact_congr e _ _ ?_ hu
  intro i
  apply quot_eq.mp
  have hv (v : Word) : quot L (L.ν v i) = (mat L v *ᵥ ((quot L) ∘ L.v0)) i := by
    rw [quot_eq.mpr (L.loc v i),RingHom.map_mulVec]
    rfl
  rw [hv,hv,mat_app,h.1,one_mul]

lemma nonempty_ker (hf : F.Good) (hu : Reduced u) (hv : Reduced v) (hne : u ≠ v)
    (hs : Same L F M u v) : ∃ w : Word, Ker L F M w ∧ w ≠ [] ∧ List.IsChain (· ≠ ·) w := by
  have hk := ((trivialKer L F M).pair hs).reduce
  simp only [List.append_nil] at hk
  refine ⟨_,hk,?_,red_chain _⟩
  intro hh
  have ht : F.v (u++v.reverse) = F.v [] := by rw [← (F.red _).1,hh]
  rw [E.app] at ht
  have h : F.v v.reverse = F.v u.reverse := F.inj u (ht.trans (act_act_reverse _ _ _ _ u F.s).symm)
  have hr (z : Word) (hz : Reduced z) : Reduced z.reverse :=
    (reduced_iff_chain _).mpr (List.isChain_reverse.mpr
      (((reduced_iff_chain _).mp hz).imp fun _ _ h' => Ne.symm h'))
  exact hne (List.reverse_injective (hf.inj (hr u hu) (hr v hv) h.symm))

def Ends (i j : I) (w : Word) := List.IsChain (· ≠ ·) w ∧ w.head? = some i ∧ w.getLast? = some j

variable {i j k l : I}

lemma Ends.rev (h : Ends i j u) : Ends j i u.reverse :=
  ⟨List.isChain_reverse.mpr (h.1.imp (fun _ _ hh => Ne.symm hh)),
    by rw [List.head?_reverse,h.2.2],by rw [List.getLast?_reverse,h.2.1]⟩

lemma Ends.app (h : Ends i j u) (h' : Ends k l v) (hn : j ≠ k) : Ends i l (u++v) := by
  refine ⟨h.1.append h'.1 ?_,by simp [List.head?_append,h.2.1],by simp [List.getLast?_append,h'.2.2]⟩
  intro x hx y hy
  rw [h.2.2] at hx; rw [h'.2.1] at hy
  simp at hx hy; subst x; subst y; exact hn

lemma Ends.wrap (h : Ends i j u) (hx : k ≠ i) (hy : j ≠ k) : Ends k k (SurfaceCore.wrap k u) :=
  ((show Ends k k [k] by simp [Ends]).app h hx).app (by simp [Ends]) hy

lemma third (i j : I) : ∃ x : I, x ≠ i ∧ j ≠ x := by revert i j; decide

lemma Ker.ends (h : Ker L F M u) (hne : u ≠ []) (hu : List.IsChain (· ≠ ·) u) (i : I) :
    ∃ w, Ker L F M w ∧ Ends i i w := by
  obtain ⟨x,hx⟩ : ∃ x, u.head? = some x := by cases u <;> simp_all
  obtain ⟨y,hy⟩ : ∃ y, u.getLast? = some y := by
    rcases u.eq_nil_or_concat with h'|⟨l,b,h'⟩
    · contradiction
    exact ⟨b, by rw [h'];simp⟩
  obtain ⟨k,hk,hk'⟩ := third x y
  have ht := (show Ends x y u from ⟨hu,hx,hy⟩).wrap hk hk'
  by_cases hki : k = i
  · subst k; exact ⟨_,h.wrapped i,ht⟩
  exact ⟨_,(h.wrapped k).wrapped i,ht.wrap (Ne.symm hki) hki⟩

end
end SDR
