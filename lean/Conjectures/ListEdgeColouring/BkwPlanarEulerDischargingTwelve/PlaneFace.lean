import Mathlib
import Conjectures.ListEdgeColouring.BkwPlanarEulerDischargingTwelve.PlaneEuler

/-!
Counting labels by vertex support. Every label in a subgraph of minimum
degree two occurs at three or more vertices. In a bipartite subgraph the
lower bound rises to four. This applies even to labels with disconnected
support, avoiding face boundary conventions.
-/

open Finset ThinGraph
namespace TwoDensity

variable {V E : Type} {D : E → Sym2 V} {S T F : Finset E} {k : ℕ}
  {x y z w u v a b : V} {e f g i j : E} {c d : E → ℕ} {L : E → Finset ℕ}

def Twice (D : E → Sym2 V) (T : Finset E) (U : Finset V) :=
  ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, Link D T x y ∧ Link D T x z ∧ y ≠ z

variable [DecidableEq V] {U : Finset V}

theorem Twice.lower (h : Twice D T U) (lp : Loopless D) (nu : U.Nonempty)
    (b : Bool) (bip : b = true → Bip D T) : (if b then 4 else 3) ≤ #U := by
  obtain ⟨x,mx⟩ := nu
  obtain ⟨y,my,z,mz,xy,xz,yz⟩ := h x mx
  have ny := lp.lne xy
  have nz := lp.lne xz
  have tri : ({x,y,z} : Finset V) ⊆ U := by simp [insert_subset_iff,mx,my,mz]
  have size : #({x,y,z} : Finset V) = 3 := card_eq_three.mpr ⟨x,y,z,ny,nz,yz,rfl⟩
  cases b with
  | false => exact size.ge.trans (card_le_card tri)
  | true =>
    obtain ⟨p,hp⟩ := bip rfl
    have diff {u v} (r : Link D T u v) : p u ≠ p v := by
      obtain ⟨e,he⟩ := r
      exact hp e he.mem u he.left v he.right (lp.ne he)
    have py := diff xy
    have pz := diff xz
    have same : p y = p z :=
      (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ py pz
    obtain ⟨a,ma,d,md,ya,yd,ad⟩ := h y my
    obtain ⟨w,mw,yw,wx⟩ : ∃ w ∈ U, Link D T y w ∧ w ≠ x := by
      by_cases ax : a = x
      · exact ⟨d,md,yd,fun e => ad (ax.trans e.symm)⟩
      exact ⟨a,ma,ya,ax⟩
    have wy := (lp.lne yw).symm
    have wz : w ≠ z := by
      rintro rfl
      exact diff yw same
    have count := card_le_card (insert_subset mw tri)
    rw [card_insert_of_notMem (by simp [wx,wy,wz]),size] at count
    exact count

variable [DecidableEq E] {C : Type} {ρ : Slots D S E} {κ : Slots D S C}
  [DecidableEq C] {a : C}

def support (κ : Slots D S C) (T : Finset E) (a : C) :=
  (live D T).filter fun x => a ∈ around κ x

theorem Rotation.near (r : Rotation D S ρ κ) (lp : Loopless D)
    (su : T ⊆ S) (mx : x ∈ live D T) {i : Fin (deg D S x)}
    (me : ρ x i ∈ T) (site : κ x i = a ∨ κ x (prev i) = a) :
    ∃ y ∈ support κ T a, Edge D T x y (ρ x i) := by
  have mem := (in_star.mp (r.slot (live_sub D su mx) i)).2
  obtain ⟨y,he⟩ := pick_other (in_star.mpr ⟨me,mem⟩)
  have hy := r.mirror lp (Edge.mk (su he.mem) he.eq) i rfl site
  exact ⟨y,mem_filter.mpr ⟨he.flip.link.live_left,hy⟩,he⟩

theorem Rotation.twice (r : Rotation D S ρ κ) (lp : Loopless D)
    (su : T ⊆ S) (simple : Set.InjOn D ↑S) (flat : Flat ρ κ T)
    (δ : ∀ x ∈ live D T, 2 ≤ deg D T x) : Twice D T (support κ T a) := by
  intro x hx
  obtain ⟨mx,ma⟩ := mem_filter.mp hx
  obtain ⟨i,j,ne,mi,mj,hi,hj⟩ := r.exits su flat mx ma (δ x mx)
  obtain ⟨y,my,ey⟩ := r.near lp su mx mi hi
  obtain ⟨z,mz,ez⟩ := r.near lp su mx mj hj
  refine ⟨y,my,z,mz,ey.link,ez.link,?_⟩
  rintro rfl
  exact ne (simple (su mi) (su mj) (ey.eq.trans ez.eq.symm))

theorem Rotation.incidence (r : Rotation D S ρ κ) (lp : Loopless D)
    (su : T ⊆ S) (flat : Flat ρ κ T) :
    ∑ a ∈ colors κ T, #(support κ T a) ≤ 2 * #T := by
  calc
    _ = ∑ x ∈ live D T, #((colors κ T).filter fun a => a ∈ around κ x) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a x => a ∈ around κ x)
    _ ≤ ∑ x ∈ live D T, deg D T x := by
      refine sum_le_sum fun x mx => ?_
      exact (card_le_card (show (colors κ T).filter (fun a => a ∈ around κ x) ⊆ around κ x
        from fun _ m => (mem_filter.mp m).2)).trans (r.palette_le su flat mx)
    _ = _ := hand lp _

theorem Rotation.face_bound (r : Rotation D S ρ κ) (lp : Loopless D)
    (su : T ⊆ S) (simple : Set.InjOn D ↑S) (flat : Flat ρ κ T)
    (δ : ∀ x ∈ live D T, 2 ≤ deg D T x) (b : Bool) (bip : b = true → Bip D T) :
    (if b then 4 else 3) * #(colors κ T) ≤ 2 * #T := by
  have h (a) (ma : a ∈ colors κ T) : (if b then 4 else 3) ≤ #(support κ T a) := by
    obtain ⟨x,mx,hx⟩ := in_colors.mp ma
    exact (r.twice lp su simple flat δ).lower lp ⟨x,mem_filter.mpr ⟨mx,hx⟩⟩ b bip
  have le := (sum_le_sum h).trans (r.incidence lp su flat)
  simpa only [sum_const,smul_eq_mul,Nat.mul_comm #(colors κ T)] using le

theorem Euler.strict (top : Euler ρ C S) (lp : Loopless D) (conn : Connected D S)
    (simple : Set.InjOn D ↑S) (su : T ⊆ S) (ns : T.Nonempty)
    (b : Bool) (bip : b = true → Bip D T) : #T < (if b then 2 else 3) * #(live D T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases δ : ∀ x ∈ live D T, 2 ≤ deg D T x
    · obtain ⟨κ,r,flat,le⟩ := top.down lp conn su ns
      have size := r.face_bound lp su simple flat δ b bip
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at size ⊢ <;> omega
    push Not at δ
    obtain ⟨x,mx,dx⟩ := δ
    obtain ⟨e,me,ex⟩ := in_live.mp mx
    have drop : live D (T.erase e) ⊂ live D T := by
      refine (ssubset_iff_of_subset (live_sub D (erase_subset _ _))).mpr ⟨x,mx,?_⟩
      intro there
      obtain ⟨f,mf,fx⟩ := in_live.mp there
      obtain ⟨ne,ft⟩ := mem_erase.mp mf
      exact ne (card_le_one.mp (show #(star D T x) ≤ 1 from Nat.le_of_lt_succ dx)
        _ (in_star.mpr ⟨ft,fx⟩) _ (in_star.mpr ⟨me,ex⟩))
    have dv := card_lt_card drop
    have count := card_erase_add_one me
    rcases (T.erase e).eq_empty_or_nonempty with empty | active
    · rw [empty,card_empty] at count
      split <;> omega
    have small := ih _ (erase_ssubset me) ((erase_subset _ _).trans su) active
      (fun eq => (bip eq).sub (erase_subset _ _))
    split_ifs at * <;> omega

theorem Euler.sparse (top : Euler ρ C S) (lp : Loopless D) (conn : Connected D S)
    (simple : Set.InjOn D ↑S) : Sparse D S := by
  refine ⟨fun T su ne => top.strict lp conn simple su ne false (by simp),?_⟩
  intro T su bi
  rcases T.eq_empty_or_nonempty with nil | ne
  · simp [nil]
  exact (top.strict lp conn simple su ne true (fun _ => bi)).le

end TwoDensity
