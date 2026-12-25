import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Base

namespace SFB
noncomputable section

open SurfaceCore
variable {M : ℕ} {F : E} {u w : Word}
lemma E.app (F : E) (u w : Word) : F.v (u++w) = F.turn u (F.v w) := act_append _ _ _ _ _ _ _
lemma E.inj (F : E) (u : Word) : Function.Injective (F.turn u) :=
  Function.LeftInverse.injective (act_reverse_act _ _ _ _ u)
lemma E.red (F : E) (u : Word) : F.v (SurfaceCore.red u) = F.v u ∧ (SurfaceCore.red u).length ≤ u.length := by
  induction u with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i w ih =>
    rw [SurfaceCore.red]
    obtain ⟨he,hl⟩ := ih
    rw [show F.v (i::w) = vieta F.K F.a F.b F.c i (F.v w) from rfl,← he]
    cases h : SurfaceCore.red w with
    | nil => exact ⟨rfl,by simp⟩
    | cons j w' =>
      rw [h,List.length_cons] at hl
      simp only
      split_ifs with hij
      · subst j; exact ⟨(vieta_vieta _ _ _ _ _ _).symm,by simp;omega⟩
      exact ⟨rfl,by simp;omega⟩

abbrev State (M : ℕ) := I → ZMod M
def modPt (M : ℕ) (p : Pt) : State M := fun i => (p i : ZMod M)
def E.mv (F : E) (w : Word) (p : State M) : State M :=
  act (F.K:ZMod M) F.a F.b F.c w p

lemma E.mod_mv (F : E) (M : ℕ) (u : Word) (p : Pt) :
    modPt M (F.turn u p) = F.mv u (modPt M p) :=
  SurfaceCore.act_map (Int.castRingHom (ZMod M)) _ _ _ _ _ _
lemma E.mod_app (F : E) (M : ℕ) (u w : Word) :
    modPt M (F.v (u++w)) = F.mv u (modPt M (F.v w)) := by rw [E.app,E.mod_mv]
lemma E.mv_app (F : E) (u w : Word) (p : State M) :
    F.mv (u++w) p = F.mv u (F.mv w p) := act_append _ _ _ _ _ _ _
lemma E.mv_inj (F : E) (u : Word) : Function.Injective (F.mv (M:=M) u) :=
  Function.LeftInverse.injective (act_reverse_act _ _ _ _ u)
lemma collide [NeZero M] (n : ℕ) (h : M^3 ≤ n) (f : ℕ → State M) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧ f i = f j := by
  have hc : Fintype.card (State M) = M^3 := by simp [State,I,ZMod.card]
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n+1) => f i)
    (by rw [hc,Fintype.card_fin];omega)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,by omega,he⟩
  exact ⟨j,i,h,by omega,he.symm⟩

lemma short [NeZero M] (F : E) (p : State M) (w : Word) :
    ∃ u : Word, u.length ≤ M^3 ∧ F.mv u p = F.mv w p := by
  by_cases h : w.length ≤ M^3
  · exact ⟨w,h,rfl⟩
  obtain ⟨i,j,hij,hj,he⟩ := collide w.length (by omega : M^3 ≤ w.length)
    (fun i => F.mv (w.drop i) p)
  let q := w.take i ++ w.drop j
  have hl : q.length < w.length := by simp [q];omega
  obtain ⟨u,hu,he'⟩ := short F p q
  refine ⟨u,hu,he'.trans ?_⟩
  change F.mv (w.take i ++ w.drop j) p = _
  rw [E.mv_app,← he,← E.mv_app,List.take_append_drop]
termination_by w.length

lemma alt_add (i j : I) (a b : ℕ) : alt i j (a+b) = alt i j a ++ alt i j b := by
  induction a with
  | zero => simp [alt]
  | succ a ih => rw [Nat.succ_add,alt,ih,alt];rfl

lemma loop [NeZero M] (F : E) (p : State M) (i j : I) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ n ≤ M^3*(B+1) ∧ F.mv (alt i j n) p = p := by
  obtain ⟨a,b,hab,hb,he⟩ := collide (M^3) le_rfl (fun n => F.mv (alt i j (n*(B+1))) p)
  let n := (b-a)*(B+1)
  have h1 : B < n := Nat.lt_succ_self B |>.trans_le (le_mul_of_one_le_left (by omega) (by omega))
  refine ⟨n,h1,Nat.mul_le_mul_right _ (by omega : b-a ≤ M^3),F.mv_inj (alt i j (a*(B+1))) ?_⟩
  rw [← E.mv_app,← alt_add,show a*(B+1)+n=b*(B+1) by unfold n;rw [← Nat.add_mul,Nat.add_sub_of_le hab.le]]
  exact he.symm

lemma joinAlt {i j : I} {n : ℕ} (hij : i ≠ j) (hn : 0 < n)
    (hw : Reduced w) (h : ∀ x ∈ w.head?, j ≠ x) :
    Reduced (alt i j n ++ w) ∧ (alt i j n ++ w).head? = some i := by
  refine ⟨(reduced_iff_chain _).mpr ((alt_chain hij _).append ((reduced_iff_chain _).mp hw) ?_),?_⟩
  · intro x hx;rw [alt_last i j n x hx]; exact h
  cases n with
  | zero => omega
  | succ n => simp [alt]
lemma tall_join {B : ℕ} (hu : ∀ i, i ∈ u) (hw : B ≤ w.length) : Tall B (u++w) := by
  intro i
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (hu i)
  exact ⟨a,b++w,by simp,by simp;omega⟩

def span (B M : ℕ) := 6*(M^3*(B+1))+M^3

lemma correct [NeZero M] (F : E) (a v w : Word) (ha : Reduced a) (B : ℕ) :
    ∃ q c : Word, Reduced (a++q) ∧ Tall B q ∧ c.length ≤ span B M ∧
      q.length ≤ span B M + w.length ∧ F.v q = F.turn c (F.v w) ∧
      modPt M (F.v q) = modPt M (F.v v) := by
  obtain ⟨z,hz,hz'⟩ := short F (modPt M (F.v w)) (v++w.reverse)
  let r := red (z++w)
  have hr : Reduced r := (reduced_iff_chain _).mpr (red_chain _)
  have he : F.v r = F.turn z (F.v w) := (F.red _).1.trans (F.app z w)
  have he' : modPt M (F.v r) = modPt M (F.v v) := by
    rw [he,E.mod_mv,hz',← E.mod_mv,E.turn,act_append,E.v,E.turn,act_reverse_act];rfl
  obtain ⟨i,j,k,hij,hik,hjk,h1,h2⟩ :
      ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (∀ x ∈ a.getLast?, x ≠ i) ∧ (∀ x ∈ r.head?, j ≠ x) := by
    have aux : ∀ x y : I, ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ≠ i ∧ j ≠ y := by decide
    obtain ⟨i,j,k,hij,hik,hjk,h1,h2⟩ := aux (a.getLast?.getD 0) (r.head?.getD 0)
    exact ⟨i,j,k,hij,hik,hjk,fun x hx => by simpa [show a.getLast? = some x from hx] using h1,
      fun x hx => by simpa [show r.head? = some x from hx] using h2⟩
  obtain ⟨n,hn,hn',h3⟩ := loop F (modPt M (F.v r)) i j B
  obtain ⟨m,hm,hm',h4⟩ := loop F (modPt M (F.v r)) i k B
  let b := alt i j n
  let d := alt i k m
  have hb : Reduced (b++r) ∧ (b++r).head? = some i := joinAlt hij (by omega) hr h2
  have hb' : Reduced (b++(b++r)) ∧ (b++(b++r)).head? = some i :=
    joinAlt hij (by omega) hb.1 (by simp [hb.2,hij.symm])
  have hd : Reduced (d++(b++(b++r))) ∧ (d++(b++(b++r))).head? = some i :=
    joinAlt hik (by omega) hb'.1 (by simp [hb'.2,hik.symm])
  refine ⟨d++(b++(b++r)),d++(b++(b++z)),?_,?_,?_,?_,?_,?_⟩
  · rw [reduced_iff_chain]
    exact ((reduced_iff_chain _).mp ha).append ((reduced_iff_chain _).mp hd.1) (by simpa [hd.2] using h1)
  · rw [← List.append_assoc d b]
    apply tall_join
    · intro x
      have hx := (by decide : ∀ i j k x : I, i ≠ j → i ≠ k → j ≠ k → x=i ∨ x=j ∨ x=k)
        i j k x hij hik hjk
      cases n <;> cases m <;> first | omega | (simp [b,d,alt]; tauto)
    simp [b,alt_length]; omega
  · simp [span,b,d,alt_length]; omega
  · have hrl : r.length ≤ (z++w).length := (F.red _).2
    simp [span,b,d,alt_length] at hrl ⊢; omega
  · rw [E.app,E.app,E.app,he]; simp only [E.turn,act_append]
  · rw [E.mod_app,E.mod_app,E.mod_app,h3,h3,h4,he']

end
end SFB
