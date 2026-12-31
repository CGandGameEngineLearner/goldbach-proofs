import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureDotPort02.NSABoot
-- SPDX-License-Identifier: Apache-2.0

/- The estimate is adapted from the proof in
Conjectures.Bsd.ClosureDotPort02.NSASwellMany (Apache-2.0).
Here it applies to the separate shelf used by the arena. -/
noncomputable section
namespace ArenaTransport
open Conjectures.Bsd.ShaAvArenaV2 ShelfModel Filter

private theorem rootCount_ge_idx {n : ℕ} (hn : 100 ≤ n) : n ≤ rootCount n := by
  apply le_rootCount
  have hnat : n^(n+1) ≤ 2^(n*(n+1)) := by
    calc
      n^(n+1) ≤ (2^n)^(n+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (Nat.pow_mul _ _ _).symm
  let D : ℕ := 2^(2^(n^(510000000+1)))
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpAux (a : ℕ) (ha : 4 ≤ a) : n^4 ≤ 2^(n^a) :=
    (Nat.pow_le_pow_right (by omega : 0 < n) ha).trans Nat.lt_two_pow_self.le
  have hpN := hpAux (510000000+1) (by decide)
  have hp : (n : ℝ)^4 ≤ ((2^(n^(510000000+1)) : ℕ) : ℝ) := by exact_mod_cast hpN
  have hs100 : (100 : ℝ)^2 ≤ (n : ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num) hnR 2
  have hfactor : (2 : ℝ) ≤ (57/100000 : ℝ) * (n : ℝ)^2 := by linarith
  have hpoly : ((n*(n+1) : ℕ) : ℝ) ≤ (57/100000 : ℝ) *
      ((2^(n^(510000000+1)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      (n : ℝ)*((n : ℝ)+1) ≤ 2*(n : ℝ)^2 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (by linarith : 0 ≤ (n : ℝ)-1)]
      _ ≤ ((57/100000 : ℝ)*(n : ℝ)^2)*(n : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hfactor (sq_nonneg (n : ℝ))
      _ = (57/100000 : ℝ)*(n : ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hlog : Real.log (D : ℝ) =
      ((2^(n^(510000000+1)) : ℕ) : ℝ) * Real.log 2 := by
    simp only [D,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have harg : (((n*(n+1) : ℕ):ℝ) * Real.log 2) ≤
      (57/100000 : ℝ) * Real.log (D : ℝ) := by
    rw [hlog]
    calc
      _ ≤ ((57/100000 : ℝ)*((2^(n^(510000000+1)) : ℕ):ℝ))*Real.log 2 :=
        mul_le_mul_of_nonneg_right hpoly (Real.log_nonneg (by norm_num))
      _ = _ := by ring
  have hinner : (2 : ℝ)^(n*(n+1)) ≤ Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ)) := by
    calc
      _ = Real.exp (((n*(n+1) : ℕ):ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr harg
  have houter : (2 : ℝ)^(n*(n+1)) ≤
      Real.exp (Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ))) :=
    hinner.trans ((le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num)).trans (Real.add_one_le_exp _))
  have hceil : Real.exp (Real.exp ((57/100000 : ℝ)*Real.log (D : ℝ))) ≤
      (horizonCount n : ℝ) := by
    unfold horizonCount D
    exact Nat.le_ceil _
  have hc : 2^(n*(n+1)) ≤ horizonCount n := by exact_mod_cast houter.trans hceil
  exact hnat.trans (hc.trans (le_max_right ..))

theorem root_room (m : ℕ) : ∀ᶠ s in Plane.full, m < rootCount s.idx := by
  filter_upwards [Plane.idx_ge (fun _ => max 100 (m+1))] with s h
  have hn : 100 ≤ s.idx := (le_max_left ..).trans h
  have hm : m < s.idx := Nat.lt_of_succ_le ((le_max_right ..).trans h)
  exact hm.trans_le (rootCount_ge_idx hn)

end ArenaTransport

end

/-!
A countable random variable with a prescribed ultrafilter distribution can
be realized on the outer coordinates. A second variable may be chosen
later to give any prescribed joint distribution with the first.
-/

noncomputable section
namespace ArenaTransport
open Conjectures.Bsd.ShaAvArenaV2 ShelfModel Filter
local instance : LinearOrder Coor := source.order
local instance : Nonempty Coor := source.nonempty
variable {I J : Type}

def Early (x : Outer → I) : Prop :=
  ∃ i : Coor, ∀ a b : Outer, (∀ j ≤ i, a j = b j) → x a = x b

private theorem code_sets (J : Type) [Countable J] :
    ∃ f : Requests → Set J, Function.Surjective f := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat J
  refine ⟨fun r => {j | r (g j) = 1}, fun u => ?_⟩
  refine ⟨fun k => if k ∈ g '' u then 1 else 0, ?_⟩
  ext j
  simp [Set.mem_image, hg.eq_iff]

/-- Add a variable, preserving all earlier tests. -/
theorem extend_outer [Countable J] (v : Ultrafilter J)
    (f : J → I) (x : Outer → I) (hx : Early x)
    (h : source.uf.map x = v.map f) :
    ∃ y : Outer → J, Early y ∧ source.uf.map y = v ∧ f ∘ y =ᶠ[↑source.uf] x := by
  classical
  obtain ⟨c, hc⟩ := hx
  obtain ⟨i, hi⟩ := source.after (fun _ => c)
  have ci : c < i := hi id
  obtain ⟨R, hR⟩ := code_sets J
  have nj : Nonempty J := by
    obtain ⟨j, _⟩ := (show ∀ᶠ _ in (v : Filter J), True from .of_forall fun _ => trivial).exists
    exact ⟨j⟩
  let sat (s : Finset Requests) (a : I) (j : J) :=
    f j = a ∧ ∀ r ∈ s, R r ∈ v → j ∈ R r
  let get (s : Finset Requests) (a : I) : J :=
    if e : ∃ j, sat s a j then e.choose else Classical.choice nj
  have win : ∀ᶠ z in (source.uf : Filter Outer), ∃ j, sat (z i) (x z) j := by
    apply source.fresh i (fun s z => ∃ j, sat s (x z) j) _ ∅
    · intro s _
      change ∀ᶠ a in ((source.uf.map x : Ultrafilter I) : Filter I), ∃ j, sat s a j
      rw [h]
      have hh : ∀ᶠ j in (v : Filter J), ∀ r ∈ s, R r ∈ v → j ∈ R r := by
        apply (eventually_all_finset s).mpr
        intro r _
        by_cases hr : R r ∈ v
        · exact (show ∀ᶠ j in (v : Filter J), j ∈ R r from hr).mono fun _ hj _ => hj
        exact .of_forall fun _ er => False.elim (hr er)
      exact hh.mono fun j hj => ⟨j, rfl, hj⟩
    · intro _ a b hab
      rw [hc a b (fun j hj => hab j (hj.trans_lt ci))]
  let y (z : Outer) := get (z i) (x z)
  have spec : ∀ᶠ z in (source.uf : Filter Outer), sat (z i) (x z) (y z) := by
    filter_upwards [win] with z hz
    simp only [y, get, dite_eq_left hz]
    exact hz.choose_spec
  refine ⟨y, ⟨i, ?_⟩, Ultrafilter.eq_of_le ?_, spec.mono fun _ e => e.1⟩
  · intro a b eq
    dsimp only [y]
    rw [eq i le_rfl, hc a b fun j hj => eq j (hj.trans ci.le)]
  · intro u hu
    obtain ⟨r, rfl⟩ := hR u
    have mem : ∀ᶠ z in (source.uf : Filter Outer), r ∈ z i :=
      source.fresh i (fun s _ => r ∈ s) (fun _ _ _ _ => Iff.rfl) {r}
        fun _ g => .of_forall fun _ => g (Finset.mem_singleton_self _)
    exact (spec.and mem).mono fun _ e => e.1.2 r e.2 hu

theorem realize_outer [Countable J] (v : Ultrafilter J) :
    ∃ y : Outer → J, Early y ∧ source.uf.map y = v := by
  obtain ⟨y, hy, hv, _⟩ := extend_outer v (fun _ => ()) (fun _ => ())
    ⟨Classical.ofNonempty, fun _ _ _ => rfl⟩ (Ultrafilter.eq_of_le (by
      rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_const, Filter.map_const]))
  exact ⟨y, hy, hv⟩

end ArenaTransport

end

noncomputable section
namespace ArenaTransport
open Filter
universe u v w

def distribution {X : Type} (b : Ultrafilter X) {I : Type u} (x : Germ (b : Filter X) I) : Ultrafilter I :=
  x.liftOn (fun f => b.map f) fun f g h => by
    apply Ultrafilter.eq_of_le
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_congr h]

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel GermKit

variable {I : Type u} {J : Type v} {K : Type w}

def law (x : G I) := distribution uf x.val

theorem law_g (s : Stage) (x : Sample → I) :
    law (g s x) = (uf.map (trim s)).map x := (Ultrafilter.map_map ..).symm

theorem law_map (f : I → J) (x : G I) :
    law (G.map f x) = (law x).map f := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  exact (Ultrafilter.map_map uf (a ∘ trim s) f).symm

theorem law_ev_g {s : Stage} {x : Sample → I} {p : I → Prop} :
    (∀ᶠ i in (law (g s x) : Filter I), p i) ↔ ∀ᶠ a in base s, p (x a) := Iff.rfl

theorem law_ev_map {x : G I} {p : J → Prop} {f : I → J} :
    (∀ᶠ j in (law (G.map f x) : Filter J), p j) ↔ ∀ᶠ i in (law x : Filter I), p (f i) := by
  rw [law_map]
  exact Iff.rfl

theorem map_id (x : G I) : G.map id x = x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_const (x : G I) (j : J) : G.map (fun _ => j) x = gc J j := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_comp (f : J → K) (e : I → J) (x : G I) :
    G.map f (G.map e x) = G.map (fun i => f (e i)) x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map₂_comp {T : Type*} (f : J → K → T) (e : I → J) (d : I → K) (x : G I) :
    G.map₂ f (G.map e x) (G.map d x) = G.map (fun i => f (e i) (d i)) x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_eq {x : G I} {f h : I → J} :
    G.map f x = G.map h x ↔ ∀ᶠ i in (law x : Filter I), f i = h i := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  exact geq (j := s) (x := f ∘ a) (y := h ∘ a)

theorem refine_var {x : G I} {e : J → I} {y : G J} (he : G.map e y = x) (f : I → K) :
    G.map f x = G.map (fun j => f (e j)) y := by
  subst x
  exact map_comp ..

theorem pair (x : G I) (y : G J) :
    ∃ z : G (I × J), G.map Prod.fst z = x ∧ G.map Prod.snd z = y := by
  obtain ⟨s,a,b,rfl,rfl⟩ := pair_surj x y
  exact ⟨g s (fun k => (a k, b k)), rfl, rfl⟩

end L

namespace R
open OAI.NumberTheory.RankCircuits NSA ShelfModel GermKit

variable {I : Type u} {J : Type v} {K : Type w}

def law (x : G I) := distribution uf x.val

theorem law_g (s : Stage) (x : Sample → I) :
    law (g s x) = (uf.map (trim s)).map x := (Ultrafilter.map_map ..).symm

theorem law_map (f : I → J) (x : G I) :
    law (G.map f x) = (law x).map f := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  exact (Ultrafilter.map_map uf (a ∘ trim s) f).symm

theorem law_ev_g {s : Stage} {x : Sample → I} {p : I → Prop} :
    (∀ᶠ i in (law (g s x) : Filter I), p i) ↔ ∀ᶠ a in base s, p (x a) := Iff.rfl

theorem law_ev_map {x : G I} {p : J → Prop} {f : I → J} :
    (∀ᶠ j in (law (G.map f x) : Filter J), p j) ↔ ∀ᶠ i in (law x : Filter I), p (f i) := by
  rw [law_map]
  exact Iff.rfl

theorem map_id (x : G I) : G.map id x = x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_const (x : G I) (j : J) : G.map (fun _ => j) x = gc J j := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_comp (f : J → K) (e : I → J) (x : G I) :
    G.map f (G.map e x) = G.map (fun i => f (e i)) x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map₂_comp {T : Type*} (f : J → K → T) (e : I → J) (d : I → K) (x : G I) :
    G.map₂ f (G.map e x) (G.map d x) = G.map (fun i => f (e i) (d i)) x := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  rfl

theorem map_eq {x : G I} {f h : I → J} :
    G.map f x = G.map h x ↔ ∀ᶠ i in (law x : Filter I), f i = h i := by
  obtain ⟨s, a, rfl⟩ := g_surj _ x
  exact geq (j := s) (x := f ∘ a) (y := h ∘ a)

theorem refine_var {x : G I} {e : J → I} {y : G J} (he : G.map e y = x) (f : I → K) :
    G.map f x = G.map (fun j => f (e j)) y := by
  subst x
  exact map_comp ..

theorem pair (x : G I) (y : G J) :
    ∃ z : G (I × J), G.map Prod.fst z = x ∧ G.map Prod.snd z = y := by
  obtain ⟨s,a,b,rfl,rfl⟩ := pair_surj x y
  exact ⟨g s (fun k => (a k, b k)), rfl, rfl⟩

end R

end ArenaTransport

end

/-!
Realize a countable distribution in the pure-germ model, in a way
that allows any subsequent countable extension.
-/
noncomputable section
namespace ArenaTransport.L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel GermKit Filter
local instance : LinearOrder Coor := source.order
local instance : Nonempty Coor := source.nonempty

variable {I J : Type}

def Seed (x : G I) : Prop :=
  ∃ X : Outer → I, Early X ∧ x.val = (↑(X ∘ World.outer) : Germ full I)

theorem early_read [Countable I] (X : Outer → I) (hx : Early X) :
    ∃ x : G I, x.val = (↑(X ∘ World.outer) : Germ full I) := by
  classical
  obtain ⟨c, hc⟩ := hx
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat I
  let _ : Nonempty I := ⟨X fun _ => ∅⟩
  let send (n m : ℕ) := if n < rootCount m then n else 0
  let z (w : World) := send (f (X w.outer)) w.idx
  have hz (w) : z w < rootCount w.idx := by
    unfold z send
    split
    · assumption
    · exact rootCount_pos _
  let s : Stage := ⟨.first, z, c, fun _ => 1, fun w => by simpa using hz w, by
    intro u a b hab
    exact congrArg (fun k => send (f k) u.idx) (hc a b hab)⟩
  refine ⟨g s (fun t => Function.invFun f t.z), Germ.coe_eq.mpr ?_⟩
  change ∀ᶠ a in (source.uf : Filter Outer), ∀ᶠ t in Plane.full,
    Function.invFun f (send (f (X a)) t.idx) = X a
  refine .of_forall fun a => ?_
  filter_upwards [root_room (f (X a))] with t h
  simp only [send, ite_eq_left h, Function.leftInverse_invFun hf _]

theorem outer_law {x : G I} {X : Outer → I}
    (e : x.val = (↑(X ∘ World.outer) : Germ full I)) :
    law x = source.uf.map X := by
  unfold law
  rw [e]
  apply Ultrafilter.eq_of_le
  intro s hs
  change ∀ᶠ a in (source.uf : Filter Outer), ∀ᶠ _ in Plane.full, X a ∈ s
  exact (show ∀ᶠ a in (source.uf : Filter Outer), X a ∈ s from hs).mono
    fun _ h => .of_forall fun _ => h

theorem realize [Countable I] (v : Ultrafilter I) :
    ∃ x : G I, Seed x ∧ law x = v := by
  obtain ⟨X,hX,e⟩ := realize_outer v
  obtain ⟨x,hx⟩ := early_read X hX
  exact ⟨x, ⟨X,hX,hx⟩, (outer_law hx).trans e⟩

theorem extend [Countable J] (v : Ultrafilter J) (f : J → I)
    {x : G I} (hx : Seed x) (h : law x = v.map f) :
    ∃ y : G J, Seed y ∧ law y = v ∧ G.map f y = x := by
  obtain ⟨X,hX,ex⟩ := hx
  obtain ⟨Y,hY,eY,r⟩ := extend_outer v f X hX ((outer_law ex).symm.trans h)
  obtain ⟨y,ey⟩ := early_read Y hY
  refine ⟨y, ⟨Y,hY,ey⟩, (outer_law ey).trans eY, Subtype.ext ?_⟩
  change Germ.map f y.val = x.val
  rw [ey, ex, Germ.map_coe, Germ.coe_eq]
  change ∀ᶠ a in (source.uf : Filter Outer), ∀ᶠ _ in Plane.full, f (Y a) = X a
  exact r.mono fun _ g => .of_forall fun _ => g

end ArenaTransport.L

end

/-!
Only countably many tests on a new witness must be preserved when
moving to the scalar script. A single stage suffices for standard tests.
-/
noncomputable section
namespace ArenaTransport.R
open OAI.NumberTheory.RankCircuits NSA ShelfModel GermKit Filter

variable {I J : Type}

theorem extend (x : G I) (f : J → I) (p : ℕ → J → Prop)
    (h : ∀ n : ℕ, ∀ᶠ i in (law x : Filter I), ∃ j, f j = i ∧ ∀ k ≤ n, p k j) :
    ∃ y : G J, G.map f y = x ∧ ∀ n, ∀ᶠ j in (law y : Filter J), p n j := by
  classical
  obtain ⟨s,a,rfl⟩ := g_surj _ x
  let sat (i : I) (n : ℕ) (j : J) := f j = i ∧ ∀ k ≤ n, p k j
  let can (i : I) (n : ℕ) := ∃ j, sat i n j
  have fit (n : ℕ) : ∀ᶠ t in base s, can (a t) n := h n
  obtain ⟨_,j₀,_⟩ := (fit 0).exists
  let size (t : Sample) := Nat.findGreatest (can (a t)) t.head.outer
  let b (t : Sample) : J := if e : can (a t) (size t) then e.choose else j₀
  have good (n : ℕ) : ∀ᶠ t in base s, f (b t) = a t ∧ p n (b t) := by
    have ge : ∀ᶠ t in base s, n ≤ t.head.outer := plane (Plane.outer_ge n)
    filter_upwards [ge, fit n] with t hn ht
    have win : can (a t) (size t) := Nat.findGreatest_spec hn ht
    have hsize : n ≤ size t := Nat.le_findGreatest hn ht
    have hw : sat (a t) (size t) (b t) := by
      simp only [b, dite_eq_left win]
      exact win.choose_spec
    exact ⟨hw.1, hw.2 n hsize⟩
  exact ⟨g s b, geq.mpr ((good 0).mono fun _ u => u.1), fun n =>
    law_ev_g.mpr ((good n).mono fun _ u => u.2)⟩

end ArenaTransport.R

end

/-!
For an input x from the issued arena, Push x P means that countably many
standard tests true at x guarantee P at every scalar input passing them.
This is stable under countable conjunctions and the introduction of new
internal witnesses. In the latter case project the finite test systems and
then apply the diagonal lemma.
-/

noncomputable section
namespace ArenaTransport
open Filter
abbrev LG := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.G
abbrev RG := OAI.NumberTheory.RankCircuits.NSA.GermKit.G
abbrev lm {α β : Type*} (f : α → β) (x : LG α) := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.G.map f x
abbrev rm {α β : Type*} (f : α → β) (x : RG α) := OAI.NumberTheory.RankCircuits.NSA.GermKit.G.map f x

variable {I J : Type}

def Push (x : LG I) (P : RG I → Prop) : Prop :=
  ∃ p : ℕ → I → Prop, (∀ n, ∀ᶠ i in (L.law x : Filter I), p n i) ∧
    ∀ y : RG I, (∀ n, ∀ᶠ i in (R.law y : Filter I), p n i) → P y

namespace Push
variable {x : LG I} {P Q : RG I → Prop}

theorem use (h : Push x P) {y : RG I} (eq : L.law x = R.law y) : P y := by
  obtain ⟨p,hp,h⟩ := h
  exact h y (eq ▸ hp)

theorem mono (h : Push x P) (k : ∀ y, P y → Q y) : Push x Q :=
  let ⟨p,hp,g⟩ := h
  ⟨p,hp,fun y hy => k y (g y hy)⟩

theorem pure (g : ∀ y, P y) : Push x P :=
  ⟨fun _ _ => True, fun _ => .of_forall fun _ => trivial, fun y _ => g y⟩

theorem test {p : I → Prop} (h : ∀ᶠ i in (L.law x : Filter I), p i) :
    Push x (fun y => ∀ᶠ i in (R.law y : Filter I), p i) :=
  ⟨fun _ => p, fun _ => h, fun _ u => u 0⟩

theorem both (h : Push x P) (g : Push x Q) : Push x (fun y => P y ∧ Q y) := by
  obtain ⟨p,hp,k⟩ := h
  obtain ⟨q,hq,l⟩ := g
  refine ⟨fun n i => p n i ∧ q n i, fun n => (hp n).and (hq n), fun y hy => ?_⟩
  exact ⟨k y fun n => (hy n).mono fun _ b => b.1, l y fun n => (hy n).mono fun _ b => b.2⟩

theorem all {A : Type*} [Countable A] {U : A → RG I → Prop}
    (h : ∀ a, Push x (U a)) : Push x (fun y => ∀ a, U a y) := by
  classical
  choose p hp k using h
  by_cases hA : Nonempty A
  · obtain ⟨f,hf⟩ := Countable.exists_injective_nat (A × ℕ)
    let d := Function.invFun f
    refine ⟨fun n => p (d n).1 (d n).2, fun n => hp _ _, ?_⟩
    intro y hy a
    apply k a y
    intro n
    have ex : d (f (a,n)) = (a,n) := Function.leftInverse_invFun hf _
    simpa only [ex] using hy (f (a,n))
  exact pure fun _ a => (hA ⟨a⟩).elim

theorem extend {f : J → I} {z : LG J} {U : RG J → Prop}
    (eq : lm f z = x) (h : Push z U) :
    Push x (fun y => ∃ t : RG J, rm f t = y ∧ U t) := by
  obtain ⟨p,hp,k⟩ := h
  let q (n : ℕ) (i : I) := ∃ j, f j = i ∧ ∀ m ≤ n, p m j
  refine ⟨q, ?_, ?_⟩
  · intro n
    have hs : ∀ᶠ j in (L.law z : Filter J), ∀ m ∈ Finset.range (n+1), p m j :=
      (eventually_all_finset _).mpr fun m _ => hp m
    subst x
    exact L.law_ev_map.mpr (hs.mono fun j hj =>
      ⟨j, rfl, fun m hm => hj m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩)
  · intro y hy
    obtain ⟨t,e,ht⟩ := R.extend y f p hy
    exact ⟨t,e,k t ht⟩

end Push
end ArenaTransport

end

/-!
A realization records a dependent value, including its token. All
arguments of an operation can therefore be evaluated on the same
ordinary state space I, regardless of their supporting stages.
-/

noncomputable section
namespace ArenaTransport
open Filter
universe u

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel GermKit

variable {I J : Type} {x : G I} {y : G J} {A : Obj.{0}} {T : I → Type}

def Typed (x : G I) (A : Obj.{0}) (T : I → Type) : Prop := A.token = G.map T x

def Val (x : G I) {A : Obj.{0}} (a : A) {T : I → Type} (v : ∀ i, T i) : Prop :=
  payload a = G.map (fun i => D.mk (T i) (v i)) x

def Scalar (x : G I) {α : Type} (a : Hy α) (v : I → α) : Prop :=
  germEquiv α a = G.map v x

theorem Val.typed {a : A} {v : ∀ i, T i} (h : Val x a v) : Typed x A T := by
  change A.token = _
  change payload a = _ at h
  rw [← tok_payload a, h, tok, map_comp]

theorem Typed.refine {f : J → I} (h : Typed x A T) (e : G.map f y = x) :
    Typed y A (fun j => T (f j)) :=
  Eq.trans h (refine_var e T)

theorem Val.refine {a : A} {v : ∀ i, T i} {f : J → I} (h : Val x a v) (e : G.map f y = x) :
    Val y a (T := fun j => T (f j)) (fun j => v (f j)) :=
  Eq.trans h (refine_var e _)

theorem Scalar.refine {α : Type} {a : Hy α} {v : I → α} {f : J → I}
    (h : Scalar x a v) (e : G.map f y = x) : Scalar y a (fun j => v (f j)) :=
  Eq.trans h (refine_var e _)

theorem Typed.realize (h : Typed x A T) (v : ∀ i, T i) : ∃ a : A, Val x a v := by
  let d := G.map (fun i => D.mk (T i) (v i)) x
  have hd : tok d = A.token := by rw [tok, show A.token = _ from h]; exact map_comp ..
  exact ⟨fromPayload _ d hd, congrArg Subtype.val (A.store.apply_symm_apply ⟨d,hd⟩)⟩

theorem Typed.collect (h : Typed x A T) (a : A) :
    ∃ z : G (Σ i, T i), G.map Sigma.fst z = x ∧
      Val z a (T := fun j => T j.1) (fun j => j.2) := by
  obtain ⟨s,u,rfl⟩ := g_surj _ x
  have ht : tok (payload a) = g s (fun t => T (u t)) := (tok_payload a).trans h
  obtain ⟨r,v,hv⟩ := exists_pay ht
  refine ⟨g r.stage (fun t => ⟨u (r t), v t⟩), ?_, ?_⟩
  · exact g_reidx r u
  · exact hv.symm

theorem Val.eq {a b : A} {v w : ∀ i, T i} (h : Val x a v) (k : Val x b w) :
    a = b ↔ ∀ᶠ i in (law x : Filter I), v i = w i := by
  unfold Val at h k
  rw [← payload_inj.eq_iff, h, k, map_eq]
  exact ⟨fun e => e.mono fun _ hi => dyn_inj hi, fun e => e.mono fun _ hi => congrArg _ hi⟩

theorem Val.change {a : A} {v w : ∀ i, T i} (h : Val x a v)
    (e : ∀ᶠ i in (law x : Filter I), v i = w i) : Val x a w :=
  Eq.trans h (map_eq.mpr (e.mono fun _ h' => congrArg _ h'))

theorem Scalar.eq {α : Type} {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a = b ↔ ∀ᶠ i in (law x : Filter I), v i = w i := by
  unfold Scalar at h k
  rw [← (germEquiv α).injective.eq_iff, h, k, map_eq]

theorem Scalar.fixed {α : Type} (x : G I) (a : α) :
    Scalar x (std a) (fun _ => a) :=
  (map_const x a).symm

theorem Scalar.val {α : Type} {a : Hy α} {v : I → α} (h : Scalar x a v) :
    Val x a (T := fun _ => α) v := by
  change G.map (D.mk α) (germEquiv α a) = _
  rw [show germEquiv α a = _ from h]
  exact map_comp ..

theorem scalar_val {α : Type} {a : Hy α} {v : I → α} (h : Val x a (T := fun _ => α) v) :
    Scalar x a v := by
  let b := (germEquiv α).symm (G.map v x)
  have hb : Scalar x b v := (germEquiv α).apply_symm_apply _
  have e : a = b := (h.eq hb.val).mpr (.of_forall fun _ => rfl)
  exact e.symm ▸ hb

theorem fixed_typed (x : G I) (α : Type) : Typed x (fixed α) (fun _ => α) :=
  (map_const x α).symm

theorem scalar_realize {α : Type} (x : G I) (v : I → α) : ∃ a : Hy α, Scalar x a v :=
  ⟨(germEquiv α).symm (G.map v x), (germEquiv α).apply_symm_apply _⟩

theorem scalar_collect {α : Type} (x : G I) (a : Hy α) :
    ∃ z : G (I × α), G.map Prod.fst z = x ∧ Scalar z a Prod.snd := by
  obtain ⟨z, hz, e⟩ := pair x (germEquiv α a)
  exact ⟨z,hz,e.symm⟩

end L

namespace R
open OAI.NumberTheory.RankCircuits NSA ShelfModel GermKit

variable {I J : Type} {x : G I} {y : G J} {A : Obj.{0}} {T : I → Type}

def Typed (x : G I) (A : Obj.{0}) (T : I → Type) : Prop := A.token = G.map T x

def Val (x : G I) {A : Obj.{0}} (a : A) {T : I → Type} (v : ∀ i, T i) : Prop :=
  payload a = G.map (fun i => D.mk (T i) (v i)) x

def Scalar (x : G I) {α : Type} (a : Hy α) (v : I → α) : Prop :=
  germEquiv α a = G.map v x

theorem Val.typed {a : A} {v : ∀ i, T i} (h : Val x a v) : Typed x A T := by
  change A.token = _
  change payload a = _ at h
  rw [← tok_payload a, h, tok, map_comp]

theorem Typed.refine {f : J → I} (h : Typed x A T) (e : G.map f y = x) :
    Typed y A (fun j => T (f j)) :=
  Eq.trans h (refine_var e T)

theorem Val.refine {a : A} {v : ∀ i, T i} {f : J → I} (h : Val x a v) (e : G.map f y = x) :
    Val y a (T := fun j => T (f j)) (fun j => v (f j)) :=
  Eq.trans h (refine_var e _)

theorem Scalar.refine {α : Type} {a : Hy α} {v : I → α} {f : J → I}
    (h : Scalar x a v) (e : G.map f y = x) : Scalar y a (fun j => v (f j)) :=
  Eq.trans h (refine_var e _)

theorem Typed.realize (h : Typed x A T) (v : ∀ i, T i) : ∃ a : A, Val x a v := by
  let d := G.map (fun i => D.mk (T i) (v i)) x
  have hd : tok d = A.token := by rw [tok, show A.token = _ from h]; exact map_comp ..
  exact ⟨fromPayload _ d hd, congrArg Subtype.val (A.store.apply_symm_apply ⟨d,hd⟩)⟩

theorem Typed.collect (h : Typed x A T) (a : A) :
    ∃ z : G (Σ i, T i), G.map Sigma.fst z = x ∧
      Val z a (T := fun j => T j.1) (fun j => j.2) := by
  obtain ⟨s,u,rfl⟩ := g_surj _ x
  have ht : tok (payload a) = g s (fun t => T (u t)) := (tok_payload a).trans h
  obtain ⟨r,v,hv⟩ := exists_pay ht
  refine ⟨g r.stage (fun t => ⟨u (r t), v t⟩), ?_, ?_⟩
  · exact g_reidx r u
  · exact hv.symm

theorem Val.eq {a b : A} {v w : ∀ i, T i} (h : Val x a v) (k : Val x b w) :
    a = b ↔ ∀ᶠ i in (law x : Filter I), v i = w i := by
  unfold Val at h k
  rw [← payload_inj.eq_iff, h, k, map_eq]
  exact ⟨fun e => e.mono fun _ hi => dyn_inj hi, fun e => e.mono fun _ hi => congrArg _ hi⟩

theorem Val.change {a : A} {v w : ∀ i, T i} (h : Val x a v)
    (e : ∀ᶠ i in (law x : Filter I), v i = w i) : Val x a w :=
  Eq.trans h (map_eq.mpr (e.mono fun _ h' => congrArg _ h'))

theorem Scalar.eq {α : Type} {a b : Hy α} {v w : I → α}
    (h : Scalar x a v) (k : Scalar x b w) :
    a = b ↔ ∀ᶠ i in (law x : Filter I), v i = w i := by
  unfold Scalar at h k
  rw [← (germEquiv α).injective.eq_iff, h, k, map_eq]

theorem Scalar.fixed {α : Type} (x : G I) (a : α) :
    Scalar x (std a) (fun _ => a) :=
  (map_const x a).symm

theorem Scalar.val {α : Type} {a : Hy α} {v : I → α} (h : Scalar x a v) :
    Val x a (T := fun _ => α) v := by
  change G.map (D.mk α) (germEquiv α a) = _
  rw [show germEquiv α a = _ from h]
  exact map_comp ..

theorem scalar_val {α : Type} {a : Hy α} {v : I → α} (h : Val x a (T := fun _ => α) v) :
    Scalar x a v := by
  let b := (germEquiv α).symm (G.map v x)
  have hb : Scalar x b v := (germEquiv α).apply_symm_apply _
  have e : a = b := (h.eq hb.val).mpr (.of_forall fun _ => rfl)
  exact e.symm ▸ hb

theorem fixed_typed (x : G I) (α : Type) : Typed x (fixed α) (fun _ => α) :=
  (map_const x α).symm

theorem scalar_realize {α : Type} (x : G I) (v : I → α) : ∃ a : Hy α, Scalar x a v :=
  ⟨(germEquiv α).symm (G.map v x), (germEquiv α).apply_symm_apply _⟩

theorem scalar_collect {α : Type} (x : G I) (a : Hy α) :
    ∃ z : G (I × α), G.map Prod.fst z = x ∧ Scalar z a Prod.snd := by
  obtain ⟨z, hz, e⟩ := pair x (germEquiv α a)
  exact ⟨z,hz,e.symm⟩

end R

end ArenaTransport

end

noncomputable section
namespace ArenaTransport
open Filter

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA ShelfModel GermKit

variable {I J : Type} {x : G I} {y : G J} {A : Obj.{0}} {T : I → Type}

theorem Typed.onlyVal (h : Typed x A T) [∀ i, Subsingleton (T i)]
    (a : A) (v : ∀ i, T i) : Val x a v := by
  obtain ⟨b, hb⟩ := h.realize v
  obtain ⟨z,e,r⟩ := h.collect a
  have eq := (r.eq (hb.refine e)).mpr (.of_forall fun _ => Subsingleton.elim ..)
  exact eq.symm ▸ hb

theorem Typed.germ {s : Stage} {u : Sample → I} (h : Typed (g s u) A T) :
    A.token = g s (fun t => T (u t)) := h

theorem Val.pay {s : Stage} {u : Sample → I} {a : A} {v : ∀ i, T i}
    (h : Val (g s u) a v) :
    payload a = GermKit.pay s (α := fun t => T (u t)) (fun t => v (u t)) := h

theorem Scalar.germ {s : Stage} {u : Sample → I} {α : Type} {a : Hy α} {v : I → α}
    (h : Scalar (g s u) a v) :
    germEquiv α a = g s (fun t => v (u t)) := h

theorem Scalar.of_germ {s : Stage} {u : Sample → I} {α : Type} {a : Hy α} {v : I → α}
    (h : a = NSA.germ s (fun t => v (u t))) : Scalar (g s u) a v := by
  subst a
  exact (germEquiv α).apply_symm_apply _

theorem Typed.realizeAll (h : Typed x A T) {δ : Type} (v : ∀ i, δ → T i) :
    ∃ a : δ → A, ∀ d, Val x (a d) (T := T) (fun i => v i d) :=
  by
    choose a ha using fun d => h.realize (fun i => v i d)
    exact ⟨a,ha⟩

theorem Typed.collectFinset (h : Typed x A T) (baseVal : ∀ i, T i)
    {δ : Type} (a : δ → A) (s : Finset δ) :
    ∃ z : G (Σ i, δ → T i), G.map Sigma.fst z = x ∧
      ∀ d ∈ s, Val z (a d) (T := fun j => T j.1) (fun j => j.2 d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨G.map (fun i => ⟨i,fun _ => baseVal i⟩) x, ?_, by simp⟩
    rw [map_comp]
    exact map_id x
  | @insert d s hd ih =>
    obtain ⟨z,e,k⟩ := ih
    obtain ⟨w, ew, r⟩ := (h.refine e).collect (a d)
    let join : (Σ j : Σ i, δ → T i, T j.1) → (Σ i, δ → T i) :=
      fun p => ⟨p.1.1, Function.update p.1.2 d p.2⟩
    refine ⟨G.map join w, ?_, fun b hb => ?_⟩
    · rw [map_comp, ← e, ← ew, map_comp]
    · unfold Val
      rw [map_comp]
      rcases Finset.mem_insert.mp hb with rfl | mem
      · simp only [join, Function.update_self]
        exact r
      · have ne : b ≠ d := fun eq => hd (eq ▸ mem)
        simp only [join, Function.update_of_ne ne]
        exact (k b mem).refine ew

theorem Typed.collectAll (h : Typed x A T) (baseVal : ∀ i, T i)
    {δ : Type} [Finite δ] (a : δ → A) :
    ∃ z : G (Σ i, δ → T i), G.map Sigma.fst z = x ∧
      ∀ d, Val z (a d) (T := fun j => T j.1) (fun j => j.2 d) := by
  let _ := Fintype.ofFinite δ
  obtain ⟨z,e,k⟩ := h.collectFinset baseVal a Finset.univ
  exact ⟨z,e,fun d => k d (Finset.mem_univ _)⟩

end L

namespace R
open OAI.NumberTheory.RankCircuits NSA ShelfModel GermKit

variable {I J : Type} {x : G I} {y : G J} {A : Obj.{0}} {T : I → Type}

theorem Typed.onlyVal (h : Typed x A T) [∀ i, Subsingleton (T i)]
    (a : A) (v : ∀ i, T i) : Val x a v := by
  obtain ⟨b, hb⟩ := h.realize v
  obtain ⟨z,e,r⟩ := h.collect a
  have eq := (r.eq (hb.refine e)).mpr (.of_forall fun _ => Subsingleton.elim ..)
  exact eq.symm ▸ hb

theorem Typed.germ {s : Stage} {u : Sample → I} (h : Typed (g s u) A T) :
    A.token = g s (fun t => T (u t)) := h

theorem Val.pay {s : Stage} {u : Sample → I} {a : A} {v : ∀ i, T i}
    (h : Val (g s u) a v) :
    payload a = GermKit.pay s (α := fun t => T (u t)) (fun t => v (u t)) := h

theorem Scalar.germ {s : Stage} {u : Sample → I} {α : Type} {a : Hy α} {v : I → α}
    (h : Scalar (g s u) a v) :
    germEquiv α a = g s (fun t => v (u t)) := h

theorem Scalar.of_germ {s : Stage} {u : Sample → I} {α : Type} {a : Hy α} {v : I → α}
    (h : a = NSA.germ s (fun t => v (u t))) : Scalar (g s u) a v := by
  subst a
  exact (germEquiv α).apply_symm_apply _

theorem Typed.realizeAll (h : Typed x A T) {δ : Type} (v : ∀ i, δ → T i) :
    ∃ a : δ → A, ∀ d, Val x (a d) (T := T) (fun i => v i d) :=
  by
    choose a ha using fun d => h.realize (fun i => v i d)
    exact ⟨a,ha⟩

theorem Typed.collectFinset (h : Typed x A T) (baseVal : ∀ i, T i)
    {δ : Type} (a : δ → A) (s : Finset δ) :
    ∃ z : G (Σ i, δ → T i), G.map Sigma.fst z = x ∧
      ∀ d ∈ s, Val z (a d) (T := fun j => T j.1) (fun j => j.2 d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨G.map (fun i => ⟨i,fun _ => baseVal i⟩) x, ?_, by simp⟩
    rw [map_comp]
    exact map_id x
  | @insert d s hd ih =>
    obtain ⟨z,e,k⟩ := ih
    obtain ⟨w, ew, r⟩ := (h.refine e).collect (a d)
    let join : (Σ j : Σ i, δ → T i, T j.1) → (Σ i, δ → T i) :=
      fun p => ⟨p.1.1, Function.update p.1.2 d p.2⟩
    refine ⟨G.map join w, ?_, fun b hb => ?_⟩
    · rw [map_comp, ← e, ← ew, map_comp]
    · unfold Val
      rw [map_comp]
      rcases Finset.mem_insert.mp hb with rfl | mem
      · simp only [join, Function.update_self]
        exact r
      · have ne : b ≠ d := fun eq => hd (eq ▸ mem)
        simp only [join, Function.update_of_ne ne]
        exact (k b mem).refine ew

theorem Typed.collectAll (h : Typed x A T) (baseVal : ∀ i, T i)
    {δ : Type} [Finite δ] (a : δ → A) :
    ∃ z : G (Σ i, δ → T i), G.map Sigma.fst z = x ∧
      ∀ d, Val z (a d) (T := fun j => T j.1) (fun j => j.2 d) := by
  let _ := Fintype.ofFinite δ
  obtain ⟨z,e,k⟩ := h.collectFinset baseVal a Finset.univ
  exact ⟨z,e,fun d => k d (Finset.mem_univ _)⟩

end R

end ArenaTransport

end
