import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Weight

/-!
Conjugate by q+1 alternating pairs. The inner run changes weights affinely in q. The outer run
makes the final weight quadratic, with leading coefficient determined by the intervening word.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

def block (w : Word) (q : ℕ) := alt 0 2 (q+1) ++ w ++ alt 2 0 (q+1)
def word (u w : Word) (q : ℕ) := block w q ++ u
def Ready (u : Word) := Reduced u ∧ ∀ j ∈ u.head?, (0:I) ≠ j
lemma alt_rev (i j : I) (q : ℕ) : (alt i j q).reverse = alt j i q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [alt,List.reverse_cons,List.reverse_cons,ih,alt_add]
    simp [alt]
lemma Ker.block {q : ℕ} (h : Ker L F M w) : Ker L F M (SDR.block w q) := by
  simpa [alt_rev,SDR.block] using h.conj (alt 0 2 (q+1))
lemma alt_ends {i j : I} (h : i ≠ j) (q : ℕ) : Ends i j (alt i j (q+1)) := by
  refine ⟨alt_chain h _,rfl,?_⟩
  rw [← List.head?_reverse,alt_rev];rfl
lemma word_red {q : ℕ} (hr : Ready u) (hw : Ends 1 1 w) :
    Reduced (word u w q) ∧ (word u w q).head? = some 0 := by
  have ht : Ends 0 0 (block w q) :=
    ((alt_ends (by decide : (0:I) ≠ 2) q).app hw (by decide)).app (alt_ends (by decide) _) (by decide)
  refine ⟨(reduced_iff_chain _).mpr (ht.1.append ((reduced_iff_chain _).mp hr.1) ?_),
    by simp [word,List.head?_append,ht.2.1]⟩
  intro x hx;rw [ht.2.2] at hx;simp at hx;subst x;exact hr.2

lemma word_inj {q p : ℕ} (h : w.length = v.length) (he : word u w q = word u v p) : w = v := by
  have hl := congrArg List.length he
  simp only [word,block,List.length_append,alt_length] at hl
  have hp : q = p := by omega
  subst p
  exact List.append_cancel_left (List.append_cancel_right (List.append_cancel_right he))

lemma word_tall {q j B : ℕ} (hw : Ends 1 1 w) (hj : j ≤ q) (hb : B ≤ q) :
    Tall B ((word u w q).drop j) := by
  have h1 : 1 ∈ w := List.mem_of_mem_head? hw.2.1
  have ht : Tall B (([0,2] ++ w) ++ (alt 2 0 (q+1) ++ u)) := by
    apply tall_join
    · intro i;fin_cases i <;> simp [h1]
    · simp [alt_length];omega
  have he : word u w q = alt 0 2 q ++ (([0,2] ++ w) ++ (alt 2 0 (q+1) ++ u)) := by
    unfold word block
    rw [alt_add 0 2]
    simp [alt]
  rw [he,List.drop_append_of_le_length (by rw [alt_length];omega)]
  exact ht.pre _

lemma walt (x : Vec) (q : ℕ) :
    wt (alt 2 0 (q+1)) x = ![x 2+(2*q+1)*x 1,x 1,x 2+(2*q+2)*x 1] := by
  induction q with
  | zero =>
    funext i;fin_cases i <;> norm_num [alt,wt,update,show (2:I)+1=0 by decide,show (2:I)+2=1 by decide] <;> ring
  | succ q ih =>
    rw [alt,wt,wt,ih]
    funext i;fin_cases i <;> norm_num [update,show (2:I)+1=0 by decide,show (2:I)+2=1 by decide] <;> ring

lemma walt' (x : Vec) (q : ℕ) :
    wt (alt 0 2 q) x 0 = x 0 + 2*q*x 1 ∧ wt (alt 0 2 q) x 1 = x 1 := by
  induction q with
  | zero => simp [alt,wt]
  | succ q ih =>
    rw [alt,change_self, change_other _ _ (by decide : (1:I) ≠ 0)]
    change wt (2 :: alt 0 2 q) x 1 + wt (2 :: alt 0 2 q) x 2 = _ ∧ _
    rw [change_self, change_other _ _ (by decide : (1:I) ≠ 2)]
    rw [show (2:I)+1=0 by decide,show (2:I)+2=1 by decide,ih.1,ih.2]
    exact ⟨by ring,rfl⟩

def slope (x : Vec) : Vec := ![2*x 1,x 1,2*x 1]
def off (x : Vec) : Vec := ![x 2+x 1,x 1,x 2+2*x 1]
lemma wblock (x : Vec) (q : ℕ) (hw : Ends 1 1 w) :
    let s := wt w (slope x)
    let b := wt w (off x)
    wt (block w q) x 0 = 2*s 1*q^2 + (s 0+2*s 1+2*b 1)*q + (b 0+2*b 1) := by
  have hi : wt w (wt (alt 2 0 (q+1)) x) = wt w (fun i => off x i + q*slope x i) := by
    rcases w.eq_nil_or_concat with h|⟨v,i,h⟩
    · have := hw.2.1;simp [h] at this
    have h1 := hw.2.2;simp [h] at h1;subst i
    rw [h,List.concat_eq_append,wapp,wapp,walt]
    apply congrArg (wt v)
    funext j;fin_cases j <;> norm_num [wt,update,off,slope,show (1:I)+2=0 by decide] <;> ring
  unfold block
  rw [wapp,wapp,hi,wt_lin,(walt' _ _).1]
  dsimp only;ring

end
end SDR
