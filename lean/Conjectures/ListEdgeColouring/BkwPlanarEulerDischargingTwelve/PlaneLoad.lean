import Mathlib
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneCount

/-!
A capacity argument and simultaneous list extension across an independent
set. No rotations or simplicity are used in this part.
-/

open Finset ThinGraph
namespace TwoDensity

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}
variable [DecidableEq V] {U A : Finset V}

theorem load_bound {B : Finset V} (su : B ⊆ U) (adj : ∀ x ∈ B, Link D S x w) :
    Finset.card B ≤ deg D (Fan D S U) w := by
  choose f hf using adj
  by_cases hE : Nonempty E
  · let g := fun x => if m : x ∈ B then f x m else Classical.choice hE
    have ok (x) (m : x ∈ B) : Edge D S w x (g x) := by
      simpa only [g,dite_eq_left m] using (hf x m).flip
    apply card_le_card_of_injOn g
    · intro x mx
      have e := ok x mx
      exact in_star.mpr ⟨in_fan.mpr ⟨e.mem,x,su mx,e.right⟩,e.left⟩
    intro x mx y my eq
    exact Classical.byContradiction fun ne => (ok x mx).diff (ok y my) ne eq
  have : B = ∅ := eq_empty_of_forall_notMem fun x mx => hE ⟨f x mx⟩
  simp [this]

/-- If total demand exceeds the available capacity, a nonempty set
survives where every neighbor is strictly overloaded. -/
theorem overload_core (D : E → Sym2 V) (S : Finset E) (cost : V → ℕ)
    (adj : ∀ ⦃x y⦄, Link D S x y → x ∈ U → y ∈ A)
    (deficit : ∑ y ∈ A, cost y < #U) :
    ∃ X ⊆ U, X.Nonempty ∧
      ∀ ⦃x y⦄, Link D S x y → x ∈ X → cost y < deg D (Fan D S X) y := by
  classical
  induction A using Finset.strongInductionOn generalizing U with
  | _ A ih =>
    by_cases good : ∀ ⦃x y⦄, Link D S x y → x ∈ U → cost y < deg D (Fan D S U) y
    · exact ⟨U,Subset.rfl,card_pos.mp (by omega),good⟩
    push Not at good
    obtain ⟨x,w,edge,mx,cheap⟩ := good
    have mw := adj edge mx
    let B := U.filter fun v => Link D S v w
    have su : B ⊆ U := filter_subset _ _
    have size : #B ≤ cost w :=
      (load_bound su fun _ mb => (mem_filter.mp mb).2).trans cheap
    have rem : ∑ y ∈ A.erase w, cost y < #(U \ B) := by
      have := add_sum_erase A cost mw
      have := card_sdiff_add_card_eq_card su
      omega
    have adj' : ∀ ⦃x y⦄, Link D S x y → x ∈ U \ B → y ∈ A.erase w := by
      intro a b r ma
      obtain ⟨mu,nb⟩ := mem_sdiff.mp ma
      refine mem_erase.mpr ⟨?_,adj r mu⟩
      rintro rfl
      exact nb (mem_filter.mpr ⟨mu,r⟩)
    obtain ⟨X,u,n,q⟩ := ih _ (erase_ssubset mw) adj' rem
    exact ⟨X,u.trans sdiff_subset,n,q⟩

/-- The bipartite local degree theorem will be supplied by the public
BKW module. -/
def LocalLists (D : E → Sym2 V) :=
  ∀ (S : Finset E) (L : E → Finset ℕ), Bip D S →
    (∀ e ∈ S, ∀ x y, D e = s(x,y) → max (deg D S x) (deg D S y) ≤ #(L e)) →
    Sol D S L

def Minimal (D : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) :=
  (¬ Sol D S L) ∧ ∀ ⦃T⦄, T ⊂ S → Sol D T L

variable [DecidableEq E]

omit [DecidableEq V] in
theorem patch (p : Paint D (S \ F) L c)
    (q : Paint D F (pool D (S \ F) L c) d) : Sol D S L := by
  refine ⟨fun e => if e ∈ F then d e else c e,?_,?_⟩
  · rintro e me f mf ⟨ne,r⟩
    change Meet D e f at r
    dsimp only
    split <;> split
    next a b => exact q.proper e a f b ⟨ne,r⟩
    next a b => exact (in_pool.mp (q.fits e a)).2 f (mem_sdiff.mpr ⟨mf,b⟩) r
    next a b => exact ((in_pool.mp (q.fits f b)).2 e (mem_sdiff.mpr ⟨me,a⟩) r.rev).symm
    next a b =>
      exact p.proper _ (mem_sdiff.mpr ⟨me,a⟩) _ (mem_sdiff.mpr ⟨mf,b⟩) ⟨ne,r⟩
  intro e me
  split
  next a => exact (in_pool.mp (q.fits _ a)).1
  next a => exact p.fits _ (mem_sdiff.mpr ⟨me,a⟩)

theorem Minimal.heavy (h : Minimal D S L) (hl : Supply S L k) : Heavy D S k := by
  rintro x y ⟨e,he⟩
  by_contra! bad
  obtain ⟨c,p⟩ := h.2 (erase_ssubset he.mem)
  obtain ⟨d,q,_⟩ := he.repair hl p (by unfold deg at bad; omega)
  exact h.1 ⟨d,q⟩

theorem load_spare (hk : 12 ≤ k) (hl : Supply S L k) (bd : ∀ y, deg D S y ≤ k)
    (lo : ∀ x ∈ U, deg D S x ≤ 3)
    (big : ∀ ⦃x y⦄, Link D S x y → x ∈ U →
      cap (deg D S y) < deg D (Fan D S U) y)
    (he : Edge D S x y e) (mx : x ∈ U) (c : E → ℕ) :
    max (deg D (Fan D S U) x) (deg D (Fan D S U) y) ≤
      Finset.card (pool D (S \ Fan D S U) L c e) := by
  let F := Fan D S U
  have cross : star D (S \ F) x = ∅ := by
    apply star_clear
    intro g mg
    obtain ⟨me,ex⟩ := in_star.mp mg
    exact in_fan.mpr ⟨me,x,mx,ex⟩
  have eq : star D (S \ F) y = star D S y \ star D F y := by
    ext g
    simp only [in_star,mem_sdiff]
    tauto
  have sum : deg D (S \ F) y + deg D F y = deg D S y := by
    unfold deg
    rw [eq,card_sdiff_add_card_eq_card (star_sub fan_sub _ _)]
  have a := big he.link mx
  have b := lo _ mx
  have v := bd y
  unfold cap at a
  have dx : deg D F x = deg D S x := congrArg card (fan_full mx)
  apply he.spare c hl
  change #(star D (S \ F) x) + deg D (S \ F) y +
    max (deg D F x) (deg D F y) ≤ k
  rw [cross,card_empty,dx]
  change (if 12 ≤ deg D S y then 2 else if 11 ≤ deg D S y then 1 else 0) < deg D F y at a
  split_ifs at a <;> omega

theorem Minimal.contra (h : Minimal D S L) (hl : Supply S L k) (lp : Loopless D)
    (hk : 12 ≤ k) (bd : ∀ x, deg D S x ≤ k) (sp : Sparse D S)
    (bkw : LocalLists D) : False := by
  have ns : S.Nonempty := by
    by_contra! empty
    subst S
    exact h.1 ⟨fun _ => 0,by constructor <;> simp [Proper]⟩
  have hv := h.heavy hl
  have excess := hv.overload hk sp lp ns bd
  obtain ⟨U,su,nu,heavy⟩ := overload_core D S (fun y => cap (deg D S y))
    (fun _ _ r _ => r.rev.live_left) excess
  have lo : ∀ x ∈ U, deg D S x ≤ 3 := fun _ m => (mem_filter.mp (su m)).2
  have sep := hv.separated hk (U := U) (fun x m => (lo x m).trans (by decide))
  obtain ⟨x,mx⟩ := nu
  obtain ⟨g,mg,xg⟩ := in_live.mp (mem_filter.mp (su mx)).1
  have fg : g ∈ Fan D S U := in_fan.mpr ⟨mg,x,mx,xg⟩
  obtain ⟨c,p⟩ := h.2 (remove_strict mg fg)
  have solve : Sol D (Fan D S U) (pool D (S \ Fan D S U) L c) := by
    apply bkw _ _ sep.bip
    intro e me u v eq
    obtain ⟨se,w,mw,we⟩ := in_fan.mp me
    have he : Edge D S u v e := ⟨se,eq⟩
    rw [eq,Sym2.mem_iff] at we
    rcases we with rfl | rfl
    · exact load_spare hk hl bd lo heavy he mw c
    rw [max_comm]
    exact load_spare hk hl bd lo heavy he.flip mw c
  obtain ⟨d,q⟩ := solve
  exact h.1 (patch p q)

/-- A two-density criterion for list edge coloring of loopless multigraphs.
No embedding or connectedness hypothesis is required. -/
theorem Sparse.color (sp : Sparse D S) (lp : Loopless D) (bkw : LocalLists D)
    (hk : 12 ≤ k) (bd : ∀ x, deg D S x ≤ k) (hl : Supply S L k) : Sol D S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_contra bad
    have minimal : Minimal D S L := by
      refine ⟨bad,?_⟩
      intro T su
      exact ih T su (sp.sub su.1)
        (fun x => (card_le_card (star_sub su.1 D x)).trans (bd x)) (hl.sub su.1)
    exact minimal.contra hl lp hk bd sp bkw

end TwoDensity
