import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinPaint

/-!
Counting in a loopless indexed graph. The two density hypotheses do
not presuppose a surface or simplicity.
-/

open Finset ThinGraph
namespace TwoDensity

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

def Loopless (D : E → Sym2 V) := ∀ e, ¬ (D e).IsDiag

def Bip (D : E → Sym2 V) (S : Finset E) :=
  ∃ p : V → Bool, ∀ e ∈ S, ∀ x ∈ D e, ∀ y ∈ D e, x ≠ y → p x ≠ p y

theorem Bip.sub (h : Bip D S) (su : T ⊆ S) : Bip D T := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun e me => hp e (su me)⟩

theorem pair (t : Sym2 V) : ∃ x y, t = s(x,y) :=
  Sym2.inductionOn t fun x y => ⟨x,y,rfl⟩

theorem Loopless.ne (h : Loopless D) (he : Edge D S x y e) : x ≠ y := by
  intro eq
  exact h e (by rw [he.eq,Sym2.mk_isDiag_iff]; exact eq)

theorem Loopless.lne (h : Loopless D) (ex : Link D S x y) : x ≠ y := by
  obtain ⟨e,he⟩ := ex
  exact h.ne he

variable [DecidableEq V]

structure Sparse (D : E → Sym2 V) (S : Finset E) : Prop where
  total : ∀ T ⊆ S, T.Nonempty → #T < 3 * #(live D T)
  cuts : ∀ T ⊆ S, Bip D T → #T ≤ 2 * #(live D T)

theorem Sparse.sub (h : Sparse D S) (su : T ⊆ S) : Sparse D T :=
  ⟨fun _ v => h.total _ (v.trans su),fun _ v => h.cuts _ (v.trans su)⟩

def deg (D : E → Sym2 V) (S : Finset E) (x : V) := #(star D S x)

theorem deg_pos (hx : x ∈ live D S) : 0 < deg D S x := by
  obtain ⟨e,me,ex⟩ := in_live.mp hx
  exact card_pos.mpr ⟨e,in_star.mpr ⟨me,ex⟩⟩

theorem live_sub (D : E → Sym2 V) (su : T ⊆ S) : live D T ⊆ live D S := by
  intro x hx
  obtain ⟨e,me,ex⟩ := in_live.mp hx
  exact in_live.mpr ⟨e,su me,ex⟩

theorem live_nonempty (D : E → Sym2 V) (hs : S.Nonempty) : (live D S).Nonempty := by
  obtain ⟨e,me⟩ := hs
  obtain ⟨x,y,h⟩ := pair (D e)
  exact ⟨x,(Edge.mk me h).link.live_left⟩

theorem hand (h : Loopless D) (S : Finset E) :
    ∑ x ∈ live D S, deg D S x = 2 * #S := by
  have eq (e) (he : e ∈ S) : (live D S).filter (fun x => x ∈ D e) = (D e).toFinset := by
    ext x
    simp only [mem_filter,Sym2.mem_toFinset]
    exact ⟨And.right,fun m => ⟨in_live.mpr ⟨e,he,m⟩,m⟩⟩
  calc
    _ = ∑ e ∈ S, #((live D S).filter fun x => x ∈ D e) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x e => x ∈ D e)
    _ = ∑ _e ∈ S, 2 := sum_congr rfl (fun e me => by
      rw [eq e me,Sym2.card_toFinset_of_not_isDiag _ (h e)])
    _ = _ := by simp [Nat.mul_comm]

def Fan (D : E → Sym2 V) (S : Finset E) (U : Finset V) : Finset E :=
  S.filter fun e => ((D e).toFinset ∩ U).Nonempty

variable {U A : Finset V}

theorem in_fan : e ∈ Fan D S U ↔ e ∈ S ∧ ∃ x ∈ U, x ∈ D e := by
  simp [Fan,Finset.Nonempty, and_comm]

theorem fan_sub : Fan D S U ⊆ S := filter_subset _ _

theorem fan_full (hx : x ∈ U) : star D (Fan D S U) x = star D S x := by
  ext e
  simp only [in_star,in_fan]
  exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,x,hx,a.2⟩,a.2⟩⟩

def Separated (D : E → Sym2 V) (S : Finset E) (U : Finset V) :=
  ∀ ⦃x y⦄, Link D S x y → x ∈ U → y ∉ U

theorem Separated.bip (h : Separated D S U) : Bip D (Fan D S U) := by
  refine ⟨fun x => decide (x ∈ U),?_⟩
  intro e he x hx y hy ne
  obtain ⟨me,z,mz,hz⟩ := in_fan.mp he
  have r : Edge D S x y e := ⟨me,(Sym2.mem_and_mem_iff ne).mp ⟨hx,hy⟩⟩
  rw [r.eq,Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · simp [mz,h r.link mz]
  simp [mz,h r.flip.link mz]

theorem Separated.count (h : Separated D S U) :
    Finset.card (Fan D S U) = ∑ x ∈ U, deg D S x := by
  classical
  have eq (e) (he : e ∈ S) :
      Finset.card (U.filter fun x => x ∈ D e) = if e ∈ Fan D S U then 1 else 0 := by
    split
    next present =>
      obtain ⟨_,x,mx,hx⟩ := in_fan.mp present
      apply card_eq_one.mpr
      refine ⟨x,?_⟩
      ext y
      simp only [mem_filter,mem_singleton]
      refine ⟨fun m => ?_, fun e => e.symm ▸ And.intro mx hx⟩
      by_contra ne
      exact h ⟨e,he,(Sym2.mem_and_mem_iff ne).mp ⟨m.2,hx⟩⟩ m.1 mx
    next absent =>
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem (fun x m => absent
        (in_fan.mpr ⟨he,x,mem_filter.mp m⟩))
  symm
  calc
    _ = ∑ e ∈ S, #(U.filter fun x => x ∈ D e) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x e => x ∈ D e)
    _ = ∑ e ∈ S, if e ∈ Fan D S U then 1 else 0 := sum_congr rfl eq
    _ = _ := by rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr fan_sub]

theorem fan_range (hu : ∀ ⦃x y⦄, Link D S x y → x ∈ U → y ∈ A) :
    live D (Fan D S U) ⊆ U ∪ A := by
  intro y my
  obtain ⟨e,me,ey⟩ := in_live.mp my
  obtain ⟨se,x,mx,ex⟩ := in_fan.mp me
  by_cases xy : x = y
  · subst y
    exact mem_union_left _ mx
  exact mem_union_right _ (hu ⟨e,se,(Sym2.mem_and_mem_iff xy).mp ⟨ex,ey⟩⟩ mx)

def Heavy (D : E → Sym2 V) (S : Finset E) (k : ℕ) :=
  ∀ ⦃x y⦄, Link D S x y → k + 2 ≤ deg D S x + deg D S y

theorem Heavy.min (h : Heavy D S k) (bound : ∀ x, deg D S x ≤ k) (mx : x ∈ live D S) :
    2 ≤ deg D S x := by
  obtain ⟨e,me,ex⟩ := in_live.mp mx
  obtain ⟨y,he⟩ := pick_other (in_star.mpr ⟨me,ex⟩)
  have := h he.link
  have := bound y
  omega

theorem Heavy.separated (h : Heavy D S k) (hk : 12 ≤ k)
    (lo : ∀ x ∈ U, deg D S x ≤ 5) : Separated D S U := by
  intro x y r mx my
  have := h r
  have := lo x mx
  have := lo y my
  omega

theorem Heavy.middle (h : Heavy D S k) (hk : 12 ≤ k) (sp : Sparse D S) :
    ∑ x ∈ (live D S).filter (fun x => 3 ≤ deg D S x ∧ deg D S x ≤ 5), deg D S x ≤
    2 * (#((live D S).filter fun x => 3 ≤ deg D S x ∧ deg D S x ≤ 5) +
      Finset.card ((live D S).filter fun x => 9 ≤ deg D S x)) := by
  let U := (live D S).filter fun x => 3 ≤ deg D S x ∧ deg D S x ≤ 5
  let A := (live D S).filter fun x => 9 ≤ deg D S x
  have lo : ∀ x ∈ U, deg D S x ≤ 5 := fun _ m => (mem_filter.mp m).2.2
  have sep := h.separated hk lo
  have sub : live D (Fan D S U) ⊆ U ∪ A := by
    apply fan_range
    intro x y r mx
    exact mem_filter.mpr ⟨r.rev.live_left,by have := h r; have := lo x mx; omega⟩
  rw [← sep.count]
  exact (sp.cuts _ fan_sub sep.bip).trans
    (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _)))

theorem Heavy.delete_two (h : Heavy D S k) (hk : 12 ≤ k) (sp : Sparse D S)
    (lp : Loopless D) (ns : S.Nonempty) :
    ∑ x ∈ live D S, deg D S x + 2 * #((live D S).filter fun x => deg D S x = 2) <
      6 * #(live D S) := by
  classical
  let U := (live D S).filter fun x => deg D S x = 2
  let I := Fan D S U
  have ur (x) (mx : x ∈ U) : deg D S x = 2 := (mem_filter.mp mx).2
  have sep := h.separated (U := U) hk (fun x mx => (ur x mx).le.trans (by decide))
  have count : #I = 2 * #U := by
    rw [show I = Fan D S U from rfl,sep.count,sum_congr rfl ur]
    simp [Nat.mul_comm]
  have proper : U ⊂ live D S := by
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ?_
    obtain ⟨e,me⟩ := ns
    obtain ⟨x,y,ex⟩ := pair (D e)
    have r := (Edge.mk me ex).link
    by_cases mx : x ∈ U
    · exact ⟨y,r.rev.live_left,sep r mx⟩
    exact ⟨x,r.live_left,mx⟩
  have sub : live D (S \ I) ⊆ live D S \ U := by
    intro x mx
    refine mem_sdiff.mpr ⟨live_sub D sdiff_subset mx,?_⟩
    obtain ⟨e,me,ex⟩ := in_live.mp mx
    exact fun m => (mem_sdiff.mp me).2 (in_fan.mpr ⟨(mem_sdiff.mp me).1,x,m,ex⟩)
  have ui := card_sdiff_add_card_eq_card (show I ⊆ S from fan_sub)
  have vu := card_sdiff_add_card_eq_card proper.1
  have small : #(S \ I) < 3 * #(live D S \ U) := by
    rcases (S \ I).eq_empty_or_nonempty with nil | ne
    · rw [nil,card_empty]
      have := card_lt_card proper
      omega
    exact (sp.total _ sdiff_subset ne).trans_le (Nat.mul_le_mul_left _ (card_le_card sub))
  rw [hand lp]
  change 2 * #S + 2 * #U < _
  omega

def cap (d : ℕ) := if 12 ≤ d then 2 else if 11 ≤ d then 1 else 0

theorem weight (d : ℕ) (h : 2 ≤ d) :
    6 + 2 * (if 3 ≤ d ∧ d ≤ 5 then 1 else 0) + 2 * (if 9 ≤ d then 1 else 0) +
      2 * cap d ≤
    d + 2 * (if d = 2 then 1 else 0) + (if 3 ≤ d ∧ d ≤ 5 then d else 0) +
      2 * (if d ≤ 3 then 1 else 0) := by
  unfold cap
  split_ifs <;> omega

/-- A minimal counterexample necessarily violates the capacity bound
on the neighbors of vertices of degree two or three. -/
theorem Heavy.overload (h : Heavy D S k) (hk : 12 ≤ k) (sp : Sparse D S)
    (lp : Loopless D) (ns : S.Nonempty) (bound : ∀ x, deg D S x ≤ k) :
    (∑ x ∈ live D S, cap (deg D S x)) < #((live D S).filter fun x => deg D S x ≤ 3) := by
  have a := h.delete_two hk sp lp ns
  have b := h.middle hk sp
  have weights := sum_le_sum (s := live D S) (fun x hx => weight _ (h.min bound hx))
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at weights
  omega

end TwoDensity
