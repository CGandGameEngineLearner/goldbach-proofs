import Mathlib
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneTurn

/-!
A reverse deletion argument for Euler bounds on arbitrary edge subsets.
If an insertion attaches a new vertex, the last edge there has identical
sides and costs no face label when removed. Otherwise at most one face
label need be merged. The original rotations never change.
-/

open Finset ThinGraph
namespace TwoDensity

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}
variable [DecidableEq V] [DecidableEq E] {C : Type} {ρ : Slots D S E} {κ : Slots D S C}

variable [DecidableEq C]

def Connected (D : E → Sym2 V) (S : Finset E) : Prop := by
  classical
  exact S.Nonempty ∧ ∀ W ⊆ live D S, W.Nonempty → W ≠ live D S →
    (S.filter fun e => (∃ u ∈ W, u ∈ D e) ∧ ∃ v, v ∉ W ∧ v ∈ D e).Nonempty

def Euler (ρ : Slots D S E) (C : Type) [DecidableEq C] (T : Finset E) :=
  ∃ κ : Slots D S C, Rotation D S ρ κ ∧ Flat ρ κ T ∧
    Finset.card T + 2 ≤ #(live D T) + #(colors κ T)

theorem live_insert (D : E → Sym2 V) (T : Finset E) (e : E) :
    live D (insert e T) = (D e).toFinset ∪ live D T := by
  ext x
  simp [in_live,or_and_right,exists_or]

theorem Rotation.euler_top [Fintype C] (r : Rotation D S ρ κ)
    (onto : ∀ a, ∃ v ∈ live D S, ∃ i, κ v i = a)
    (chi : #(live D S) + Fintype.card C = #S + 2) : Euler ρ C S := by
  have eq : colors κ S = univ := eq_univ_of_forall fun a => by
    obtain ⟨v,mv,i,hi⟩ := onto a
    exact in_colors.mpr ⟨v,mv,in_around.mpr ⟨i,hi⟩⟩
  refine ⟨κ,r,fun x mx i n => (n (in_star.mp (r.slot mx i)).1).elim,?_⟩
  rw [eq,card_univ,chi]

theorem Rotation.fold_edge (r : Rotation D S ρ κ) (lp : Loopless D)
    (he : Edge D S x y e) :
    ∃ f : C → C, (∀ a : C, ∀ b : C, f a ≠ a → f b ≠ b → a = b) ∧
    ∀ v ∈ live D S, ∀ i, ρ v i = e → f (κ v i) = f (κ v (prev i)) := by
  obtain ⟨i,hi⟩ := r.find he.here
  obtain ⟨j,hj⟩ := r.find he.flip.here
  let f := fun a => if a = κ x i then κ x (prev i) else a
  have fx : f (κ x i) = f (κ x (prev i)) := by
    by_cases d : κ x (prev i) = κ x i <;> simp [f,d]
  refine ⟨f,?_,?_⟩
  · intro a b na nb
    have unique (a) (ha : f a ≠ a) : a = κ x i := by
      by_contra ne
      exact ha (ite_eq_right ne)
    exact (unique _ na).trans (unique _ nb).symm
  intro v mv l eq
  have ev := (in_star.mp (r.slot mv l)).2
  rw [eq,he.eq,Sym2.mem_iff] at ev
  rcases ev with ev | ev
  · subst v
    rw [r.inj mv (eq.trans hi.symm)]
    exact fx
  subst v
  obtain ⟨u,t⟩ := r.glue _ he.mem _ _ (lp.ne he) he.eq i j hi hj
  rw [r.inj mv (eq.trans hj.symm),← u,← t]
  exact fx.symm

theorem Euler.internal (h : Euler ρ C (insert e T)) (lp : Loopless D)
    (me : e ∈ S) (ne : e ∉ T) (same : live D (insert e T) = live D T) :
    Euler ρ C T := by
  obtain ⟨κ,r,flat,le⟩ := h
  obtain ⟨x,y,eq⟩ := pair (D e)
  obtain ⟨f,one,hf⟩ := r.fold_edge lp (Edge.mk me eq)
  let κ' : Slots D S C := fun v i => f (κ v i)
  have loss (a) (ma : a ∈ colors κ T \ colors κ' T) : f a ≠ a := by
    obtain ⟨m,n⟩ := mem_sdiff.mp ma
    obtain ⟨v,mv,z⟩ := in_colors.mp m
    obtain ⟨i,hi⟩ := in_around.mp z
    intro fixed
    exact n (in_colors.mpr ⟨v,mv,in_around.mpr ⟨i,(congrArg f hi).trans fixed⟩⟩)
  have bound : #(colors κ T \ colors κ' T) ≤ 1 :=
    card_le_one.mpr fun a ma b mb => one a b (loss a ma) (loss b mb)
  have size := card_le_card_sdiff_add_card (s := colors κ T) (t := colors κ' T)
  refine ⟨κ',r.relabel f,?_,?_⟩
  · intro v mv i ni
    by_cases eq : ρ v i = e
    · exact hf v mv i eq
    exact congrArg f (flat v mv i (by simp [eq,ni]))
  have sc : colors κ (insert e T) = colors κ T := by rw [colors,colors,same]
  rw [same,sc,card_insert_of_notMem ne] at le
  omega

theorem Euler.pendant (h : Euler ρ C (insert e T)) (lp : Loopless D)
    (he : Edge D S x y e) (mx : x ∈ live D T) (ny : y ∉ live D T)
    (ne : e ∉ T) : Euler ρ C T := by
  obtain ⟨κ,r,flat,le⟩ := h
  obtain ⟨i,hi⟩ := r.find he.here
  obtain ⟨j,hj⟩ := r.find he.flip.here
  have same : live D (insert e T) = insert y (live D T) := by
    ext z
    rw [live_insert,he.eq,mem_union,Sym2.mem_toFinset,Sym2.mem_iff,mem_insert]
    exact ⟨fun p => p.elim (fun q => q.elim (fun hx => .inr (hx.symm ▸ mx)) Or.inl)
      Or.inr,fun p => p.imp_left Or.inr⟩
  have only (g) (mg : g ∈ star D (insert e T) y) : g = e := by
    obtain ⟨m,gy⟩ := in_star.mp mg
    exact (mem_insert.mp m).resolve_right fun mt => ny (in_live.mpr ⟨g,mt,gy⟩)
  have lone := r.lone flat he.flip.link.live_left
    (fun g mg f mf => (only g mg).trans (only f mf).symm)
  obtain ⟨a,b⟩ := r.glue _ he.mem _ _ (lp.ne he) he.eq i j hi hj
  have sub : colors κ (insert e T) ⊆ colors κ T := by
    intro c mc
    obtain ⟨v,mv,s⟩ := in_colors.mp mc
    rw [same,mem_insert] at mv
    rcases mv with rfl | m
    · obtain ⟨l,hl⟩ := in_around.mp s
      exact in_colors.mpr ⟨x,mx,in_around.mpr ⟨i,a.trans ((lone _ l).trans hl)⟩⟩
    exact in_colors.mpr ⟨v,m,s⟩
  refine ⟨κ,r,?_,?_⟩
  · intro v mv l n
    by_cases eq : ρ v l = e
    · have ev := (in_star.mp (r.slot mv l)).2
      rw [eq,he.eq,Sym2.mem_iff] at ev
      rcases ev with ev | ev
      · subst v
        rw [r.inj mv (eq.trans hi.symm),a,b]
        exact lone _ _
      subst v
      exact lone _ _
    exact flat _ mv l (by simp [eq,n])
  have := card_le_card sub
  rw [card_insert_of_notMem ne,same,card_insert_of_notMem ny] at le
  omega

theorem Euler.down (top : Euler ρ C S) (lp : Loopless D) (conn : Connected D S)
    (su : T ⊆ S) (ne : T.Nonempty) : Euler ρ C T := by
  classical
  induction T using WellFounded.induction (measure fun U : Finset E => #S - #U).wf with
  | h T ih =>
    have step (e) (me : e ∈ S) (nt : e ∉ T) : Euler ρ C (insert e T) := by
      have sub : insert e T ⊆ S := insert_subset me su
      apply ih _ _ sub (insert_nonempty _ _)
      change #S - #(insert e T) < #S - #T
      have := card_le_card sub
      rw [card_insert_of_notMem nt] at *
      omega
    by_cases same : live D T = live D S
    · by_cases eq : T = S
      · exact eq.symm ▸ top
      have miss : ¬ S ⊆ T := fun h => eq (Subset.antisymm su h)
      obtain ⟨e,me,nt⟩ := not_subset.mp miss
      apply (step e me nt).internal lp me nt
      exact Subset.antisymm ((live_sub D (insert_subset me su)).trans same.ge)
        (live_sub D (subset_insert _ _))
    obtain ⟨e,me⟩ := conn.2 _ (live_sub D su) (live_nonempty D ne) same
    obtain ⟨se,⟨x,mx,ex⟩,y,ny,ey⟩ := mem_filter.mp me
    have nt : e ∉ T := fun mt => ny (in_live.mpr ⟨e,mt,ey⟩)
    have xy := ne_of_mem_of_not_mem mx ny
    exact (step e se nt).pendant lp ⟨se,(Sym2.mem_and_mem_iff xy).mp ⟨ex,ey⟩⟩ mx ny nt

end TwoDensity
