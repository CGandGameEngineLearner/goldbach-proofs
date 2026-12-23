import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book044
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book046
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
open Sphere Surface Finset
open SphereScale (Scales chunks budget q)
open Sphere.Layout (Key Sharing Alphabet Place item)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {H D T b d g r t ℓ m : ℕ} {W : ℝ}
  {P : Input F x y H D T (d * b) g W} {Y : Alphabet P.Occupied}

section Chunked
variable {z : Stage F (chunks ℓ D * r) (chunks ℓ D * t) Z P.Occupied P.grid.Seam X}
  {A : Key.Source Y x y z} (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)

abbrev geometry : (Key.share z A).Geo P (Sharing.allocation g ℓ) where
  site := Function.Embedding.subtype _
  near e := ⟨(h.near e).1.symm, (h.near e).2⟩
  count v := (h.positions v).trans sc.room_le
  chunks := sc.chunks_le
  degree := (Sharing.Geo.Raw.slots_fit sc le_rfl).2.2
  frozen := P.fixed (z := z)
  left := h.left
  right := h.right

omit [Field F] in
theorem raw (ht : chunks ℓ D * t = d) :
    (geometry h sc).Raw ℓ m b d z.scene.level
      (fun i => thinStation (item z.scene.cell i)) (fun k => k.isLeft) := by
  have hex (i : Place z.scene.cell) : (Key.share z A).exteriorLoad i = P.exterior A i := by
    unfold Sharing.exteriorLoad exterior
    congr!
  refine ⟨?_, h.seams, h.seamEnergy, h.energy, h.collected, h.collectors, ?_, ?_,
    h.light, h.heavy, h.aux, h.residue, ?_, ?_, ?_, ?_⟩
  · simpa only [Occupied, Fintype.card_coe] using P.occupied
  · simpa only [hex] using h.extMax
  · simpa only [hex] using h.extSquare
  · exact fun v => (Key.card_filter _ _).trans (h.keys v)
  · apply Key.width_le
    · intro i
      refine (h.selector i).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast (Nat.le_mul_of_pos_right (d * b) sc.apos).trans sc.lower
    · intro j hj
      rw [ht]
      exact sc.hidden_width j (h.hidden j hj)
  · rintro (v | j) hj
    · exact h.selector v
    · contradiction
  · intro i hi j hj
    have hh := hi.2 _ (Key.mem_filter.mp hj)
    cases j <;> exact hh

end Chunked

variable {z : Stage F r t Z P.Occupied P.grid.Seam X} {A : Key.Source Y x y z}

abbrev profileType {E V : Type} [Fintype E] [Fintype V] {M r t : ℕ}
    (C : V → Surface.Cell F (M * r) (M * t) Z E X) (e : E → ℕ) :
    Fintype (Layout.Profile C e) := inferInstance

theorem emit (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)
    {r' t' a u : ℕ} (hr : r = chunks ℓ D * r') (ht : t = chunks ℓ D * t')
    (ha : r = d * b) (hb : t = d) (hD : D = 2 ^ a) (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y H u) (c : I → F),
      Fintype.card I ≤ P.termsBound ℓ m ∧
      (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m (A.init x y j)) ∧
      ∀ i, Concentrated P (Q i) (terminalExponent g ℓ) a ℓ := by
  subst r t
  have hD' : 4 ≤ D := le_trans (by decide) sc.bound
  let G := geometry h sc
  have hraw := raw h sc hb
  have hc := hraw.budgets sc ha hb rfl le_rfl a
  let I := Layout.Profile z.scene.cell z.scene.level
  refine ⟨I, profileType _ _, fun p => G.output hD hD' p m hu, Layout.Profile.sign,
    hraw.term_count sc rfl h.positions, ?_, ?_⟩
  · intro x y
    have he := G.sum_output hD hD' (e := z.scene.level) m hu x y
    refine he.trans ?_
    have ht := Key.sum_stack Y (chunks ℓ D * t') z.hidden (A.init x y) (z.scene.value m)
    refine Eq.trans ?_ (ht.trans ?_)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
  · exact fun p => G.concentrated hD hD' hc p m hu le_rfl hu'

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Sphere Surface SphereScale Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (sc : Scales g ℓ D T m b d)

theorem final_bounds (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
    (z : P.Configuration p)
    (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)
    (hs : z.Stopped) : P.FinalBounds (P.shared p s hz sc.Rpos) ℓ m := by
  let A := P.shared p s hz sc.Rpos
  have hlarge : 100 ≤ budget g := (by have := budget_large g; omega)
  have hW : 0 ≤ W := le_trans (by positivity) P.occupied
  have hb : P.FinalBounds A ℓ m := by
    refine P.reached_bounds p s sc hz hs A (fun _ => rfl) (fun _ => rfl)
      (fun i => P.draw_collector p s hz (.inl i)) (fun i => P.draw_collector p s hz (.inr i))
      ?_ ?_ (P.selector_le p sc)
    · intro i _
      have he : P.drawLoad p s hz i ≤ 100 * D * T := by exact_mod_cast P.draw_max p s hz i
      exact he.trans (by gcongr)
    · have he := P.draw_fixed_squares p s hz
      refine le_trans ?_ (show W * T ≤ budget g * W * T by
        gcongr
        exact le_mul_of_one_le_left hW (by exact_mod_cast (show 1 ≤ budget g by omega)))
      refine le_trans (le_of_eq ?_) he
      let e : {i : Layout.Place z.scene.cell // P.fixed i} ≃
          {i : Layout.Place z.scene.cell // (Layout.item z.scene.cell i).label.role = .collector} :=
        Equiv.refl _
      exact Fintype.sum_equiv e (fun i => (P.exterior A i.val : ℝ) ^ 2)
        (fun i => (P.drawLoad p s hz i.val : ℝ) ^ 2) (fun _ => rfl)
  exact hb

include sc in
theorem terminal {a : ℕ} (hD : D = 2 ^ a) {u : ℕ} (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∀ s (z : P.Configuration p),
      (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z →
      z.Valid (D ^ 5) → z.Stopped → P.Emitted p z u (terminalExponent g ℓ) a := by
  intro s z hz _ hs
  have hb := P.final_bounds p sc s z hz hs
  obtain ⟨j, hj⟩ := sc.divides
  have hdb : d * b = chunks ℓ D * (j * b) := by rw [hj, mul_assoc]
  exact hb.emit sc hdb hj rfl rfl hD hu hu'

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Filter

theorem local_law {k : Type} [Field k] [Finite k]
    (sync : Prices.SharedPrice (AlgebraicClosure k)) (ℓ : ℕ) : LocalLaw k ℓ := by
  intro g _
  refine ⟨Input.terminalExponent g ℓ, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * SphereScale.budget g)] with a ha
  let D := 2 ^ a
  have hD : 2 * SphereScale.budget g ≤ D := ha.trans Nat.lt_two_pow_self.le
  obtain ⟨K, _, _, _, p, l, b, _, _, hc⟩ := SphereScale.choose (ℓ := ℓ) k sync hD
  obtain ⟨A, hA⟩ := SphereScale.stack g ℓ D (p ^ l) b
  refine ⟨A, K, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hc] with T hT
  obtain ⟨d, sc, hK⟩ := hT
  refine ⟨d * b, sc.Rpos, sc.smallR, ?_⟩
  intro F _ _ _ hF u hu hu' x y h W P
  have : CharP F p := charP_of_injective_algebraMap' K p
  obtain ⟨kit⟩ := P.tools_exist sc hK
  exact hA sc F K p l rfl hF P kit u _ a (P.terminal kit sc rfl hu hu')

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset Function
open scoped Classical

variable {V : Type} [Fintype V]

theorem distinguish (B : V → Finset V) (d : ℕ) (hd : ∀ i, (B i).card ≤ d)
    (sym : ∀ i j, j ∈ B i → i ∈ B j) :
    ∃ color : V → Fin (d + 1), ∀ i j, j ∈ B i → color i = color j → i = j := by
  have h (s : Finset V) : ∃ color : V → Fin (d + 1),
      ∀ i ∈ s, ∀ j ∈ s, j ∈ B i → color i = color j → i = j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have bound : ((B a).image f).card < (univ : Finset (Fin (d + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (hd a))
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card bound
      refine ⟨update f a c, fun i hi j hj hm h => ?_⟩
      by_cases h₁ : i = a
      · subst i
        by_contra ne
        rw [update_self, update_of_ne (Ne.symm ne)] at h
        exact hc (h.symm ▸ mem_image_of_mem f hm)
      by_cases h₂ : j = a
      · subst j
        rw [update_self, update_of_ne h₁] at h
        exact (hc (h ▸ mem_image_of_mem f (sym i a hm))).elim
      rw [update_of_ne h₁, update_of_ne h₂] at h
      exact hf i ((mem_insert.mp hi).resolve_left h₁) j ((mem_insert.mp hj).resolve_left h₂) hm h
  obtain ⟨f, hf⟩ := h univ
  exact ⟨f, fun i j => hf i (mem_univ i) j (mem_univ j)⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring Finset
open scoped Classical
variable {m d : ℕ} (g : B m → B d → B m)

def ball (r : ℕ) (x : B m) := univ.image (expand r g x)

theorem mem_ball (r : ℕ) (x y : B m) : y ∈ ball g r x ↔ Reach g r x y := by
  simp only [ball, mem_image, mem_univ, true_and, mem]

theorem card_ball (r : ℕ) (x : B m) : (ball g r x).card ≤ 2 ^ ((d + 1) * r) := by
  exact card_image_le.trans_eq (by simp)

theorem color (r : ℕ) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    ∃ c : B m → Fin (2 ^ ((d + 1) * r) + 1), ∀ i j, Reach g r i j → c i = c j → i = j := by
  have h := Sphere.Surface.Local.distinguish (ball g r) _ (card_ball g r)
    (fun i j h => (mem_ball _ _ _ _).mpr (((mem_ball _ _ _ _).mp h).symm hg))
  simpa only [mem_ball] using h

theorem Reach.join {g : B m → B d → B m} {x y z : B m} {r t : ℕ}
    (h : Reach g r x y) (h' : Reach g t y z) : Reach g (r + t) x z := by
  induction r generalizing x with
  | zero => simpa [show x = y from h] using h'
  | succ r ih =>
    obtain ⟨u, hx, hu⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, hx, ih hu⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Coloring Assembly

structure Atlas (V E : Type) (m d h : ℕ) where
  coord : V ↪ B m × B h
  graph : B m → B d → B m
  reciprocal : ∀ i j, graph i j ≠ i → ∃ l, graph (graph i j) l = i
  src : E → V
  dst : E → V
  links : Function.Injective (fun i => (src i, dst i))
  adjacent : ∀ i, (coord (src i)).2 = (coord (dst i)).2 ∧
    ∃ j, graph (coord (src i)).1 j = (coord (dst i)).1

variable {V E : Type} {m d h q R : ℕ}

namespace Atlas

variable (a : Atlas V E m d h)

def near (R : ℕ) (x y : V) : Prop :=
  (a.coord x).2 = (a.coord y).2 ∧ Neighborhood.Reach a.graph R (a.coord x).1 (a.coord y).1

theorem near.refl (R : ℕ) (x : V) : a.near R x x :=
  ⟨rfl, Neighborhood.Reach.refl _ _ _⟩

theorem near_edge (i : E) : a.near 1 (a.src i) (a.dst i) :=
  ⟨(a.adjacent i).1, _, .inr (a.adjacent i).2, rfl⟩

variable {a} {x y z : V} {r s : ℕ}

theorem near.symm (e : a.near r x y) : a.near r y x :=
  ⟨e.1.symm, e.2.symm a.reciprocal⟩

theorem near.join (e : a.near r x y) (f : a.near s y z) : a.near (r + s) x z :=
  ⟨e.1.trans f.1, e.2.join f.2⟩

theorem near.mono (e : a.near r x y) (h : r ≤ s) : a.near s x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact e.join (.refl a k y)

end Atlas

structure Palette (a : Atlas V E m d h) (R q : ℕ) where
  color : B m → Fin q
  valid : ∀ x y, Neighborhood.Reach a.graph R x y → color x = color y → x = y

theorem Atlas.palette (a : Atlas V E m d h) (R : ℕ) :
    Nonempty (Palette a R (2 ^ ((d + 1) * R) + 1)) := by
  obtain ⟨c, h⟩ := Neighborhood.color a.graph R a.reciprocal
  exact ⟨c, h⟩

namespace Palette
variable {a : Atlas V E m d h} (c : Palette a R q)

def mark (v : V) := c.color (a.coord v).1

def edge (i : E) := (c.mark (a.src i), c.mark (a.dst i))

theorem distinguish {x y : V} (h : a.near R x y) (e : c.mark x = c.mark y) : x = y :=
  a.coord.injective (Prod.ext (c.valid _ _ h.2 e) h.1)

theorem injective_at {x u v : V} {r : ℕ} (h : r + r ≤ R)
    (hu : a.near r x u) (hv : a.near r x v) (e : c.mark u = c.mark v) : u = v :=
  c.distinguish ((hu.symm.join hv).mono h) e

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood

open Finset Coloring

variable {m d q : ℕ}

private theorem free (f : B q → Option (B (q + 1))) : ∃ c, ∀ j, f j ≠ some c := by
  let v j := (f j).getD 0
  have bound : (univ.image v).card < (univ : Finset (B (q + 1))).card := by
    apply card_image_le.trans_lt
    simp [pow_succ]
  obtain ⟨c, _, h⟩ := exists_mem_notMem_of_card_lt_card bound
  refine ⟨c, fun j e => h (mem_image.mpr ⟨j, mem_univ _, ?_⟩)⟩
  simp only [v, e, Option.getD_some]

def choose (f : B q → Option (B (q + 1))) : B (q + 1) := (free f).choose

abbrev paletteSize (d r : ℕ) := 2 ^ ((d + 1) * r + 1)

variable (g : B m → B d → B m) (r : ℕ)

def tone (i : B m) : Fin (paletteSize d r) :=
  choose fun j => if _h : expand r g i j < i then some (tone (expand r g i j)) else none
termination_by i.val

def correct (t : B m → Fin (paletteSize d r)) (i : B m) : Prop :=
  t i = choose fun j => if expand r g i j < i then some (t (expand r g i j)) else none

theorem tone_correct (i : B m) : correct g r (tone g r) i := by
  unfold correct
  conv_lhs => rw [tone]
  rfl

theorem correct_iff (t : B m → Fin (paletteSize d r)) :
    (∀ i, correct g r t i) ↔ t = tone g r := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [show t i = _ from h i, show tone g r i = _ from tone_correct g r i]
      congr 1
      funext j
      split_ifs with he
      · rw [ih _ he]
      · rfl
  · rintro rfl; exact tone_correct g r

theorem tone_separates (reciprocal : ∀ i j, g i j ≠ i → ∃ k, g (g i j) k = i) (i j : B m)
    (edge : Reach g r i j) (he : tone g r i = tone g r j) : i = j := by
  have diff (i j : B m) (h : Reach g r i j) (lt : j < i) : tone g r i ≠ tone g r j := by
    obtain ⟨k, hk⟩ := mem.mpr h
    let f l := if expand r g i l < i then some (tone g r (expand r g i l)) else none
    intro eq
    have bad := (free f).choose_spec k
    change f k ≠ some (choose f) at bad
    apply bad
    rw [show choose f = tone g r i from (tone_correct g r i).symm, eq]
    simp [f, hk, lt]
  rcases lt_trichotomy i j with h|h|h
  · exact (diff j i (edge.symm reciprocal) h he.symm).elim
  · exact h
  · exact (diff i j edge h he).elim

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring
variable {m q d t : ℕ} (F : Type) [Field F]

abbrev Colors (m q : ℕ) := Format.vec m (.addr (q + 1))
abbrev Entry (q : ℕ) := Format.pair .bit (.addr (q + 1))
abbrev Check (q : ℕ) := Format.vec q (Entry q)
abbrev Checks (m q : ℕ) := Format.vec m (Check q)

def previous (x : (Rows m q).obj × (Colors m q).obj) : (Checks m q).obj :=
  fun i j => (decide (x.1 i j < x.1 i 0), x.2 (x.1 i j))

private theorem cheap_previous (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Rows m q) (Colors m q)) (Checks m q) previous 22 := by
  let A := Format.pair (Rows m q) (Colors m q)
  have hq' : q + 1 ≤ t := Nat.lt_two_pow_self.trans_le hq
  have hw : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hq hm) hq').trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have get := Cheap.lookup F m t (.addr (q + 1)) hm (by rw [Format.width_addr]; exact hq')
  have lt : Cheap F 0 t (.pair (.addr m) (.addr m)) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    rw [Format.width_pair, Format.width_addr, Format.width_bit]
    ring_nf; omega
  have bit (i : B q) : Cheap F m t A (.vec m (Entry q)) (fun x j => previous x j i) 16 := by
    have read := (base.snd.pair (col i)).comp get
    have test := ((col i).pair (col 0)).zip.comp (Cheap.map _ fun _ => lt)
    exact (test.pair read).zip.mono (by decide)
  have all := Cheap.share _ bit hq
  let B := Format.vec q (.vec m (Entry q))
  have bounds : (Checks m q).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Checks, Check, Entry, Format.width_vec, Format.width_pair]
    rw [Format.width_bit, Format.width_addr]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul hq (Nat.add_le_add_left hq' 1)).trans ?_
    ring_nf; omega
  have hb : B.width = (Checks m q).width := by simp only [B, Checks, Check, Format.width_vec]; ring
  have flip : Cheap F m t B (Checks m q) (fun a i j => a j i) 4 :=
    Cheap.project F (hb.le.trans bounds) bounds (fun z => (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  exact (all.comp flip).mono (by decide)

def prepareColor (r : ℕ) (x : (Rows m d).obj × (Colors m ((d + 1) * r)).obj) :=
  previous (expand r x.1, x.2)

theorem cheap_color (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (.pair (Rows m d) (Colors m ((d + 1) * r)))
      (Checks m ((d + 1) * r)) (prepareColor r) 210 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have hw : (Format.pair (Rows m d) (Colors m q)).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hd hm) (Nat.lt_two_pow_self.trans_le hq)).trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have h := ((base.fst.comp (cheap F m d r hr)).pair base.snd).comp (cheap_previous F hm hq)
  exact h.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u m d q r : ℕ} {L : Set (Table F)}

private def colorOf (a : (Check q).obj) : (Format.addr (q + 1)).obj := (a 0).2

private def weight (a : (Check q).obj) : F :=
  if colorOf a = choose (fun i => if (a i).1 then some (a i).2 else none) then 1 else 0

private theorem weight_spec (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) (i : B m) :
    weight (F := F) (prepareColor r (g, t) i) = if correct g r t i then 1 else 0 := by
  by_cases h : correct g r t i
  · rw [ite_eq_left h, weight, ite_eq_left]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h
  · rw [ite_eq_right h, weight, ite_eq_right]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h

private theorem weights (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) :
    ∏ i, weight (F := F) (prepareColor r (g, t) i) = if t = tone g r then 1 else 0 := by
  simp only [weight_spec (F := F) g t]
  by_cases h : t = tone g r
  · simp [h, tone_correct]
  rw [ite_eq_right h, ← correct_iff] at *
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem small {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj → F) :
    Kernel F u L A B f (32 * 2 ^ (A.width + B.width)) := by
  intro a b i j
  obtain ⟨v, h, hv⟩ := Net.dense a b (fun x y => f (view A i x) (view B j y))
  obtain ⟨s, hs, h⟩ := h.includeWide (L := L) hu
  have ha := (Fintype.card_congr i).trans (card_slots a)
  have hb := (Fintype.card_congr j).trans (card_slots b)
  exact ⟨s, by rw [← ha, ← hb] at hv; unfold Format.width; omega, h⟩

private theorem small_action {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj) (w : A.obj → F) :
    Action F u L A B f w (32 * 2 ^ (A.width + B.width)) := small hu _

private theorem collapse {A C : Format} (hu : 3 ≤ u) (f : A.obj → C.obj)
    {a : (A.pair C).obj → C.obj} {w : (A.pair C).obj → F} {n : ℕ}
    (h : Action F u L (A.pair C) C a w n)
    (ha : ∀ x y, a (x, y) = y) (hw : ∀ x y, w (x, y) = if y = f x then 1 else 0) :
    Map F u L A C f (n + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  have hs := Kernel.sum_hidden hu h
  simp only [ha, hw, sum_ite_eq', mem_univ, ite_true] at hs
  simpa only [Map, eq_comm] using hs

def paintCost (m d r : ℕ) :=
  let q := (d + 1) * r
  4 * (2 ^ m * (100 + (m + 2 ^ q)) ^ 210) + 2 ^ m * (32 * 2 ^ ((Check q).width + q + 1)) + 4 * (Colors m q).width

theorem paint (m d r : ℕ) (hr : 0 < r) (hu : 3 ≤ u) :
    Map F u L (Rows m d) (Colors m ((d + 1) * r)) (fun g => tone g r) (paintCost m d r) := by
  let q := (d + 1) * r
  let A := Rows m d
  let C := Colors m q
  let D := Format.addr (q + 1)
  let B := Check q
  obtain ⟨n, h, hn⟩ := cheap_color F m d r hr
  have step : Action F u L B D colorOf weight (32 * 2 ^ (B.width + q + 1)) := by
    rw [Nat.add_assoc, ← show D.width = q + 1 from Format.width_addr _]
    exact small_action hu _ _
  have cells := Action.vec (A := B) (B := D) (fun _ : Coloring.B m => colorOf)
    (fun _ => weight) (fun _ => step)
  have both := cells.pre (Map.circuit (L := L) hu h)

  have size : 4 * n + 2 ^ m * (32 * 2 ^ (B.width + q + 1)) + 4 * C.width ≤ paintCost m d r := by
    unfold paintCost; dsimp only [B, C, q]; omega
  apply Map.mono (collapse (A := A) (C := C) hu (fun g => tone g r) both ?_ ?_) size
  · intro g t
    funext i
    simp only [Function.comp_apply, colorOf, prepareColor, previous, origin]
  · intro g t
    simp only [Function.comp_apply, weights]
    by_cases h : t = tone g r
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {V E : Type} {m d h q R U : ℕ} {a : Atlas V E m d h}

def Atlas.touches (a : Atlas V E m d h) (U : ℕ) (v : V) (i : E) :=
  a.near U v (a.src i) ∨ a.near U v (a.dst i)

theorem Atlas.touches.near {v : V} {i : E} (h : a.touches U v i) :
    a.near (U + 1) v (a.src i) ∧ a.near (U + 1) v (a.dst i) := by
  rcases h with h | h
  · exact ⟨h.mono (by omega), h.join (a.near_edge i)⟩
  · exact ⟨h.join (a.near_edge i).symm, h.mono (by omega)⟩

variable [Fintype V] [Fintype E]

private def names {B : Type} (f : V → B) (p : V → Prop) := (univ.filter p).image f

private theorem mem_names {B : Type} {f : V → B} {p : V → Prop} {b : B} :
    b ∈ names f p ↔ ∃ x, p x ∧ f x = b := by simp [names]

private def address {B : Type} (f : V → B) (p : V → Prop) : ↥(names f p) ↪ V where
  toFun i := (mem_names.mp i.property).choose
  inj' i j h := Subtype.ext ((mem_names.mp i.property).choose_spec.2.symm.trans
    ((congrArg f h).trans (mem_names.mp j.property).choose_spec.2))

private theorem addr_spec {B : Type} (f : V → B) (p : V → Prop) (i : names f p) :
    p (address f p i) ∧ f (address f p i) = i.val := (mem_names.mp i.property).choose_spec

namespace Palette

variable (c : Palette a R q) (U : ℕ) (v : V)

def vertices := names c.mark (a.near U v)
def labels := names c.edge (a.touches U v)
def vertex : ↥(c.vertices U v) ↪ V := address c.mark (a.near U v)
def seam : ↥(c.labels U v) ↪ E := address c.edge (a.touches U v)

def center : c.vertices U v := ⟨c.mark v, mem_names.mpr ⟨v, .refl _ _ _, rfl⟩⟩

omit [Fintype E] in
theorem vertex_spec (j : c.vertices U v) :
    a.near U v (c.vertex U v j) ∧ c.mark (c.vertex U v j) = j.val := addr_spec _ _ j

omit [Fintype V] in
theorem seam_spec (j : c.labels U v) :
    a.touches U v (c.seam U v j) ∧ c.edge (c.seam U v j) = j.val := addr_spec _ _ j

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype E] in
theorem center_eq : c.vertex U v (c.center U v) = v :=
  c.injective_at (by omega) (c.vertex_spec ..).1 (.refl _ _ _) (c.vertex_spec ..).2

omit [Fintype E] in
theorem vertex_range {w : V} : w ∈ Set.range (c.vertex U v) ↔ a.near U v w := by
  constructor
  · rintro ⟨i, rfl⟩; exact (c.vertex_spec ..).1
  · intro hw
    let j : c.vertices U v := ⟨c.mark w, mem_names.mpr ⟨w, hw, rfl⟩⟩
    exact ⟨j, c.injective_at (by omega) (c.vertex_spec ..).1 hw (c.vertex_spec ..).2⟩

omit [Fintype V] in
theorem seam_range {i : E} : i ∈ Set.range (c.seam U v) ↔ a.touches U v i := by
  constructor
  · rintro ⟨j, rfl⟩; exact (c.seam_spec ..).1
  · intro hi
    let j : c.labels U v := ⟨c.edge i, mem_names.mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨hj, he⟩ := c.seam_spec U v j
    refine ⟨j, a.links (Prod.ext ?_ ?_)⟩
    · exact c.injective_at (by omega) hj.near.1 hi.near.1 (congrArg Prod.fst he)
    · exact c.injective_at (by omega) hj.near.2 hi.near.2 (congrArg Prod.snd he)

theorem separate {w : V} (hn : v ≠ w) (he : c.mark v = c.mark w) :
    Disjoint (Set.range (c.vertex U v)) (Set.range (c.vertex U w)) ∧
      Disjoint (Set.range (c.seam U v)) (Set.range (c.seam U w)) := by
  have no (z : V) (h : a.near (U + 1) v z) (k : a.near (U + 1) w z) : False :=
    hn (c.distinguish ((h.join k.symm).mono (by omega)) he)
  refine ⟨Set.disjoint_left.mpr (fun z h k => ?_), Set.disjoint_left.mpr (fun j h k => ?_)⟩
  · exact no z (((c.vertex_range hr).mp h).mono (by omega)) (((c.vertex_range hr).mp k).mono (by omega))
  · exact no _ ((c.seam_range hr).mp h).near.1 ((c.seam_range hr).mp k).near.1

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F V E K N T X J L : Type} {r t m d h q R U g : ℕ}
  {a : Atlas V E m d h}

structure Incident (G : Record F r t V E K N) (a : Atlas V E m d h) : Prop where
  loopless : ∀ e, a.src e ≠ a.dst e
  endpoints : ∀ v e, e ∈ (G.ports v).map Prod.fst ↔ a.src e = v ∨ a.dst e = v

theorem Matches.incident {G : Record F r t V E K N} {ref : Reference J L N V E T X}
    {β : V ⊕ ℕ → K} {s : Stage F r t T V E X} (h : Matches ref.world β s G)
    (hl : s.Layout a.src a.dst g) : Incident G a := by
  refine ⟨hl.loopless, fun v e => ?_⟩
  have he := h.ports v
  change s.ports v = (G.ports v).map id at he
  rw [List.map_id] at he
  rw [← he]
  exact hl.incident v e

namespace Palette

variable [Fintype V] [Fintype E] (c : Palette a R q) (U : ℕ) (v : V)

abbrev Region (F : Type) (r t : ℕ) (K N : Type) :=
  Record F r t ↥(c.vertices U v) ↥(c.labels U v) K N

def localPorts (l : List (E × F)) : List (↥(c.labels U v) × F) :=
  l.filterMap (fun y => if h : c.edge y.1 ∈ c.labels U v then some (⟨c.edge y.1, h⟩, y.2) else none)

def extract (G : Record F r t V E K N) : c.Region U v F r t K N where
  rows i := G.rows (c.vertex U v i)
  ports i := c.localPorts U v (G.ports (c.vertex U v i))
  level i := G.level (c.seam U v i)
  footprint i := G.footprint (c.vertex U v i)

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype V] in
private theorem ports_eq (l : List (E × F)) (hl : ∀ x ∈ l, a.touches U v x.1) :
    (c.localPorts U v l).map (Prod.map (c.seam U v) id) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i, hi⟩ := (c.seam_range hr).mpr (hl x (by simp))
    have e : c.edge x.1 = i.val := by rw [← hi, (c.seam_spec U v i).2]
    rw [localPorts, List.filterMap_cons]
    simp only [e, i.property, ↓reduceDIte, List.map_cons]
    change (c.seam U v i, x.2) :: (c.localPorts U v l).map _ = x :: l
    rw [hi, ih (fun y hy => hl y (.tail _ hy))]

variable {G : Record F r t V E K N}

theorem view (hl : Incident G a) : View G (c.vertex U v) (c.seam U v) (c.extract U v G) := by
  refine ⟨fun _ => rfl, fun i => ?_, fun _ => rfl, fun _ => rfl⟩
  symm
  apply c.ports_eq hr
  intro x hx
  have near := (c.vertex_spec U v i).1
  rcases (hl.endpoints _ _).mp (List.mem_map_of_mem hx) with e|e
  · exact .inl (e.symm ▸ near)
  · exact .inr (e.symm ▸ near)

theorem covers (hl : Incident G a) : Covers (c.extract U v G).ports (c.center U v) U := by
  let f := c.vertex U v
  let k := c.seam U v
  let H := c.extract U v G
  have e := c.view hr (v := v) hl
  have go (n b : ℕ) (i : c.vertices U v) (hb : b + n ≤ U) (hi : a.near b v (f i)) :
      Covers H.ports i n := by
    induction n generalizing b i with
    | zero => trivial
    | succ n ih =>
      intro x hx
      have h' : (k x.1, x.2) ∈ G.ports (f i) := by
        rw [e.ports]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨w, ne, edge, other⟩ : ∃ w, w ≠ f i ∧ a.near 1 (f i) w ∧
          k x.1 ∈ (G.ports w).map Prod.fst := by
        let j := k x.1
        rcases (hl.endpoints _ _).mp (List.mem_map.mpr ⟨_, h', rfl⟩) with hp|hp
        · rw [← hp]
          exact ⟨a.dst j, (hl.loopless j).symm, a.near_edge j, (hl.endpoints _ _).mpr (.inr rfl)⟩
        · rw [← hp]
          exact ⟨a.src j, hl.loopless j, (a.near_edge j).symm, (hl.endpoints _ _).mpr (.inl rfl)⟩
      obtain ⟨i', he⟩ := (c.vertex_range hr).mpr ((hi.join edge).mono (by omega : b + 1 ≤ U))
      subst w
      rw [e.ports] at other
      obtain ⟨_, hmem, he⟩ := List.mem_map.mp other
      obtain ⟨⟨u, y⟩, hmem', rfl⟩ := List.mem_map.mp hmem
      have hsame := k.injective he
      subst u
      exact ⟨i', y, fun eq => ne (congrArg f eq), hmem', ih (b + 1) i' (by omega) (hi.join edge)⟩
  exact go U 0 (c.center U v) (by omega) (by unfold f; rw [c.center_eq hr]; exact .refl a 0 v)

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open scoped Classical
variable {F V E X T J L K N : Type} {m d h q R U r t n : ℕ}

structure Panel (F : Type) (r t q U : ℕ) (K N : Type) where
  vertices : Finset (Fin q)
  edges : Finset (Fin q × Fin q)
  center : vertices
  input : Record F r t vertices edges K N
  pos : F
  fresh : Fin (U + 1) → K

namespace Panel

variable (a : Panel F r t q U K N)

def key (j : ℕ) := a.fresh ⟨min j U, by omega⟩
def safe := Covers a.input.ports a.center U

variable [Field F] [Fintype F] (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)

def action : Script F r t a.vertices a.edges K N :=
  if e : a.safe then (a.input.run p l g H U M D hF a.center a.pos a.key e).choose
    else Script.pure a.input

theorem spec (e : a.safe) :
    let s := a.action p l g H M D hF
    s.Ordered a.key 0 U ∧ s.Runs a.input (p ^ l) g H U M D a.center a.pos ∧
      Fintype.card s.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  rw [action, dite_eq_left e]
  exact (a.input.run p l g H U M D hF a.center a.pos a.key e).choose_spec

abbrev Kernel (F : Type) (r t q : ℕ) (K N : Type) :=
  Σ (v : Finset (Fin q)) (e : Finset (Fin q × Fin q)), Script F r t v e K N

def kernel : Kernel F r t q K N :=
  ⟨a.vertices, a.edges, a.action p l g H M D hF⟩

end Panel

namespace Palette
variable [Fintype V] [Fintype E] {a : Atlas V E m d h} (c : Palette a R q)

def panel (U : ℕ) (G : Record F r t V E K N) (v : V) (z : F) (ν : ℕ → K) : Panel F r t q U K N :=
  ⟨c.vertices U v, c.labels U v, c.center U v, c.extract U v G, z, fun i => ν i.val⟩

variable [Field F] [Fintype F] (hr : 2 * U + 2 ≤ R) (G : Record F r t V E K N) (hG : Incident G a)
  (ref : Reference J L N V E T X) (p l g H M D : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (v : Fin n ↪ V) (z : Fin n → F) (ν : V → ℕ → K)

def wave (i : Fin n) : Command F r t T V E X K N (p ^ l) g H U M D ref.key where
  vertices := c.vertices U (v i)
  edges := c.labels U (v i)
  ref := ref.region (c.vertex U (v i)) (c.seam U (v i))
  shared := rfl
  input := c.extract U (v i) G
  action := (c.panel U G (v i) (z i) (ν (v i))).action p l g H M D hF
  start := c.center U (v i)
  pos := z i
  runs := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.1

theorem prepared (color : ∀ i j, c.mark (v i) = c.mark (v j)) : Wave.Prepared (c.wave hr G hG ref p l g H M D hF v z ν) G ref :=
  ⟨⟨fun i j h => (c.separate hr (v.injective.ne h) (color i j)).1,
    fun i j h => (c.separate hr (v.injective.ne h) (color i j)).2⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun i => c.view hr (v := v i) hG⟩

theorem wave_target (i : Fin n) : ((c.wave hr G hG ref p l g H M D hF v z ν) i).target = (v i, z i) := by
  exact Prod.ext (c.center_eq hr) rfl

theorem wave_ordered (i : Fin n) : ((c.wave hr G hG ref p l g H M D hF v z ν) i).action.Ordered (ν (v i)) 0 U := by
  have hh := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).1
  intro j
  obtain ⟨bound, h⟩ := hh j
  refine ⟨bound, fun k => ?_⟩
  rw [zero_add] at bound
  have hk : k.val ≤ U := k.isLt.le.trans bound
  have e := h k
  simp only [Panel.key, panel, zero_add, min_eq_left hk] at e
  rw [zero_add]
  exact e

theorem wave_bound (i : Fin n) : Fintype.card ((c.wave hr G hG ref p l g H M D hF v z ν) i).action.I ≤
    breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) :=
  ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.2

theorem wave_kernel (i : Fin n) :
    (⟨c.vertices U (v i), c.labels U (v i), ((c.wave hr G hG ref p l g H M D hF v z ν) i).action⟩ : Panel.Kernel F r t q K N) =
      (c.panel U G (v i) (z i) (ν (v i))).kernel p l g H M D hF := rfl

end Palette
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout

variable {V : Type} {d : ℕ}

private abbrev shape (x : Node V d) := lift (fun _ => ()) x

private abbrev tip (v : V) (c : Address d) : Node V d := .inr (v, Fin.last d, c)

private def prev (f : Prop) (j : Fin (d + 1)) (c : Address d) : Node Unit d :=
  Fin.cases (.inl ()) (fun i => .inr ((), i.castSucc, if f then c else Trie.mask c i)) j

private def internal (f : Prop) : Node Unit d → Node Unit d → Prop
  | .inl _, y => ∃ c, y = .inr ((), 0, c) ∧ (f ∨ c = fun _ => false)
  | .inr (_, j, c), y => y = prev f j c ∨
      ∃ (i : Fin d) (b : Bool), j = i.castSucc ∧
        y = .inr ((), i.succ, if f then c else Function.update c i b)

def traceAdj (same fx fy : Prop) (xy yx : Address d) (x y : Node Unit d) : Prop :=
  (same ∧ internal fx x y ∧ internal fy y x) ∨ (x = tip () xy ∧ y = tip () yx)

private theorem split_node (x y : Node V d) :
    x = y ↔ root y = root x ∧ shape x = shape y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, k⟩ => lift_eq (fun _ => h.symm) k⟩

private theorem tip_eq (x : Node V d) {c : Address d} (h : shape x = tip () c) :
    x = tip (root x) c :=
  (split_node _ _).mpr ⟨rfl, h⟩

private theorem no_tip (f : Prop) (c e : Address d) :
    ¬ internal f (tip () c) (tip () e) := by
  rintro (h | ⟨i, b, h, _⟩)
  · have aux (j : Fin (d + 1)) : tip () e ≠ prev f j c := by
      induction j using Fin.cases with
      | zero => simp [prev, tip]
      | succ i =>
        intro h
        simp only [prev, Fin.cases_succ] at h
        exact Fin.castSucc_ne_last i (congrArg (fun t => t.2.1) (Sum.inr.inj h)).symm
    exact aux _ h
  · exact Fin.castSucc_ne_last i h.symm

variable (T : Trie V d)

private theorem eq_up (v : V) (j : Fin (d + 1)) (c : Address d) (y : Node V d) :
    y = Trie.up T v j c ↔ v = root y ∧ shape y = prev (T.frozen v) j c := by
  rw [split_node]
  induction j using Fin.cases with
  | zero => rfl
  | succ i => simp only [Trie.up, prev, Fin.cases_succ]; rfl

private theorem at_root (v : V) (y : Node V d) :
    y ∈ Trie.possible T (.inl v) ↔ v = root y ∧ internal (T.frozen v) (.inl ()) (shape y) := by
  have he (c : Address d) :
      y = .inr (v, 0, c) ↔ v = root y ∧ shape y = .inr ((), 0, c) := split_node _ _
  by_cases hf : T.frozen v
  · simp only [Trie.possible, hf, ite_true, Finset.mem_image, Finset.mem_univ, true_and,
      internal, true_or, and_true, eq_comm (b := y), he, exists_and_left]
  · simp only [Trie.possible, hf, ite_false, Finset.mem_singleton, he, internal, false_or,
      exists_eq_right]

private theorem of_internal {x y : Node V d} (h : root x = root y)
    (hi : internal (T.frozen (root x)) (shape x) (shape y)) : y ∈ Trie.possible T x := by
  rcases x with v | ⟨v, j, c⟩
  · exact (at_root T v y).mpr ⟨h, hi⟩
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton]
  rcases hi with hu | ⟨i, b, rfl, he⟩
  · exact .inl ((eq_up T _ _ _ _).mpr ⟨h, hu⟩)
  have hd : y = Trie.down T v i.castSucc c b := by
    rw [Trie.down, Fin.lastCases_castSucc, split_node]
    exact ⟨h, he⟩
  cases b
  · exact .inr (.inl hd)
  · exact .inr (.inr hd)

private theorem cases_possible {x y : Node V d} (h : y ∈ Trie.possible T x) :
    (root x = root y ∧ internal (T.frozen (root x)) (shape x) (shape y)) ∨
    ∃ c, shape x = tip () c ∧ shape y = tip () (T.code (root y) (root x)) ∧
      root y = T.peer (root x) c := by
  rcases x with v | ⟨v, j, c⟩
  · exact .inl ((at_root T v y).mp h)
  simp only [Trie.possible, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with hu | hd
  · obtain ⟨hr, he⟩ := (eq_up T _ _ _ _).mp hu
    exact .inl ⟨hr, .inl he⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = Trie.down T v j c b := hd.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
  induction j using Fin.lastCases with
  | last =>
    simp only [Trie.down, Fin.lastCases_last, Trie.branch, Trie.address_last]
    exact .inr ⟨c, rfl, rfl, rfl⟩
  | cast i =>
    simp only [Trie.down, Fin.lastCases_castSucc]
    exact .inl ⟨rfl, .inr ⟨i, b, rfl, rfl⟩⟩

theorem adj_near (hs : ∀ v, v ∈ T.near v) {x y : Node V d} (h : y ∈ T.adj x) :
    root y ∈ T.near (root x) := by
  rcases cases_possible T (Finset.mem_filter.mp h).1 with ⟨hr, _⟩ | ⟨c, _, _, he⟩
  · rw [hr]; exact hs _
  · rw [he, Trie.peer]
    split
    · rename_i he
      exact he.choose_spec.1
    · exact hs _

theorem adj_iff {x y : Node V d} (h : root y ∈ T.near (root x)) :
    y ∈ T.adj x ↔ traceAdj (root x = root y) (T.frozen (root x)) (T.frozen (root y))
      (T.code (root x) (root y)) (T.code (root y) (root x))
      (lift (fun _ => ()) x) (lift (fun _ => ()) y) := by
  constructor
  · intro he
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp he
    rcases cases_possible T hx with ⟨e, hx⟩ | ⟨c, hx, hy', _⟩ <;>
      rcases cases_possible T hy with ⟨_, hy⟩ | ⟨b, hy, hx', _⟩
    · exact .inl ⟨e, hx, hy⟩
    · rw [hx', hy] at hx
      exact (no_tip _ _ _ hx).elim
    · rw [hy', hx] at hy
      exact (no_tip _ _ _ hy).elim
    · exact .inr ⟨hx', hy'⟩
  · rintro (⟨e, hx, hy⟩ | ⟨hx, hy⟩)
    · exact Finset.mem_filter.mpr ⟨of_internal T e hx, of_internal T e.symm hy⟩
    · have he := T.join h
      simp only [Trie.branch, Trie.address_last] at he
      exact (tip_eq x hx).symm ▸ (tip_eq y hy).symm ▸ he

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Children
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order (Rules Signal)

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

def uses (v : V) (e : E) := S.src e = v ∨ S.dst e = v

structure Marking (J Z A : Type) where
  mark : V → J
  number : Place C → Z
  key : K → A
  atCell : ∀ i j, i.1 = j.1 → number i = number j → i = j
  atKey : ∀ v, Set.InjOn key (S.seen v)
  across : ∀ e i j, i ∈ S.seen (S.src e) → j ∈ S.seen (S.dst e) → key i = key j → i = j
  marks : ∀ e, mark (S.src e) = mark (S.dst e) → S.src e = S.dst e
  seams : ∀ v e f, uses S v e → uses S v f →
    (mark (S.src e), mark (S.dst e)) = (mark (S.src f), mark (S.dst f)) → e = f
  ports : ∀ v e, uses S v e → ∃ z, (e, z) ∈ (C v).ports

abbrev Spot (J Z : Type) (M : ℕ) := J × (Z ⊕ (Bool ⊕ (Fin M ⊕ Fin M)))
abbrev Lane (J Z A : Type) (M : ℕ) :=
  (A × (J ⊕ (J × J) ⊕ (J × Z))) ⊕ ((J × J) × Fin M) ⊕ Layout.Grid M (J × Z)

namespace Marking
variable {S} (m : Marking S J Z A)

def edge (e : E) := (m.mark (S.src e), m.mark (S.dst e))
def row (i : Place C) := (m.mark i.1, m.number i)

def spot : S.Position → Spot J Z M
  | .inl (.inl i) => (m.mark i.1, .inl (m.number i))
  | .inl (.inr (.inl v)) => (m.mark v, .inr (.inl false))
  | .inl (.inr (.inr v)) => (m.mark v, .inr (.inl true))
  | .inr (.inl (v, j)) => (m.mark v, .inr (.inr (.inl j)))
  | .inr (.inr (v, j)) => (m.mark v, .inr (.inr (.inr j)))

def ordinary {k : K} : S.Line k → J ⊕ (J × J) ⊕ (J × Z)
  | .inl v => .inl (m.mark v.val)
  | .inr (.inl e) => .inr (.inl (m.edge e.val))
  | .inr (.inr i) => .inr (.inr (m.row i.val))

def lane : Rules.Line S → Lane J Z A M
  | .inl ⟨k, v⟩ => .inl (m.key k, m.ordinary v)
  | .inr (.inl (e, j)) => .inr (.inl (m.edge e, j))
  | .inr (.inr i) => .inr (.inr (Layout.Grid.map m.row i))

def contains (v : V) : Rules.Line S → Prop
  | .inl ⟨_, .inl i⟩ => i.val = v
  | .inl ⟨_, .inr (.inl i)⟩ => uses S v i.val
  | .inl ⟨_, .inr (.inr i)⟩ => i.val.1 = v
  | .inr (.inl (e, _)) => uses S v e
  | .inr (.inr i) => (Layout.Grid.point i).1 = v

theorem known (v : V) (k : K) (i : S.Line k) (h : contains v (.inl ⟨k, i⟩)) : k ∈ S.seen v := by
  rcases i with i|i|i
  · exact h ▸ i.property
  · rcases h with h|h
    · exact h ▸ i.property.1
    · exact h ▸ i.property.2
  · exact h ▸ S.within i.val i.property

private theorem same_row {v : V} {i j : Place C} (hi : i.1 = v) (hj : j.1 = v)
    (h : m.row i = m.row j) : i = j :=
  m.atCell _ _ (hi.trans hj.symm) (congrArg Prod.snd h)

theorem lane_inj (v : V) (e f : Rules.Line S) (he : contains v e) (hf : contains v f)
    (eq : m.lane e = m.lane f) : e = f := by
  rcases e with ⟨k, e⟩|⟨i, j⟩|i <;> rcases f with ⟨l, f⟩|⟨u, v'⟩|u
  all_goals simp only [lane, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at eq
  · have hk : k = l := m.atKey v (known v k e he) (known v l f hf) eq.1
    subst l
    have h := eq.2
    rcases e with i|i|i <;> rcases f with j|j|j
    all_goals simp only [ordinary, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [Subtype.ext (he.trans hf.symm)]
    · rw [Subtype.ext (m.seams v _ _ he hf h)]
    · rw [Subtype.ext (m.same_row he hf h)]
  · rw [m.seams v _ _ he hf eq.1, eq.2]
  · rcases i with ⟨i, j⟩|⟨i, j⟩ <;> rcases u with ⟨u, w⟩|⟨u, w⟩
    all_goals simp [Layout.Grid.map] at eq
    all_goals rw [m.same_row (i := i) (j := u) he hf eq.1, eq.2]

theorem home_mark (v : S.Position) : (m.spot v).1 = m.mark (S.home v) := by
  rcases v with ((i|i|i)|(i|i)) <;> rfl

theorem spot_inj {v w : S.Position} (hv : S.home v = S.home w) (he : m.spot v = m.spot w) : v = w := by
  rcases v with ((v|v|v)|(⟨v, i⟩|⟨v, i⟩)) <;> rcases w with ((w|w|w)|(⟨w, j⟩|⟨w, j⟩))
  all_goals simp only [spot, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at he
  · rw [m.atCell _ _ hv he.2]
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inl z))) hv
  · exact congrArg (fun z => Sum.inl (Sum.inr (Sum.inr z))) hv
  · change v = w at hv
    rw [hv, he.2]
  · change v = w at hv
    rw [hv, he.2]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] {e : E → ℕ} (p : Profile C e) (P : ℕ)

theorem contains_iff (v : V) (i : Rules.Line S) :
    contains v i ↔ S.home ((S.backdrop.emitted p P).src i) = v ∨
      S.home ((S.backdrop.emitted p P).dst i) = v := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · rfl
  · exact ⟨Or.inl, fun h => h.elim id id⟩
  · exact ⟨Or.inl, fun h => h.elim id id⟩

theorem of_touch (v : S.Position) (i : Rules.Line S) (h : touches (S.backdrop.emitted p P) v i) :
    contains (S.home v) i :=
  (contains_iff p P _ _).mpr (h.imp (congrArg S.home) (congrArg S.home))

theorem unique : Unique (S.backdrop.emitted p P) m.lane :=
  fun v i j hi hj => m.lane_inj (S.home v) i j (of_touch p P v i hi) (of_touch p P v j hj)

private theorem ends_mark (i : Rules.Line S) :
    m.mark (S.home ((S.backdrop.emitted p P).src i)) = m.mark (S.home ((S.backdrop.emitted p P).dst i)) →
      S.home ((S.backdrop.emitted p P).src i) = S.home ((S.backdrop.emitted p P).dst i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact m.marks _
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem reflect (v : S.Position) (i : Rules.Line S) (hi : contains (S.home v) i) (s : Bool)
    (he : m.spot (side (S.backdrop.emitted p P) s i) = m.spot v) :
    side (S.backdrop.emitted p P) s i = v := by
  refine m.spot_inj ?_ he
  have hh := congrArg Prod.fst he
  rw [home_mark, home_mark] at hh
  rcases (contains_iff p P _ _).mp hi with hi|hi <;> cases s
  · exact hi
  · exact (m.ends_mark p P i ((congrArg m.mark hi).trans hh.symm)).symm.trans hi
  · exact (m.ends_mark p P i (hh.trans (congrArg m.mark hi).symm)).trans hi
  · exact hi

theorem same (v : S.Position) : Same (G := S.backdrop.emitted p P) m.spot v :=
  fun i hi => m.reflect p P v i (of_touch p P v i hi)

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}

namespace Spot
def station (j : J) (z : Z) : Spot J Z M := (j, .inl z)
def hub (j : J) : Spot J Z M := (j, .inr (.inl false))
def storage (j : J) : Spot J Z M := (j, .inr (.inl true))
def first (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inl k)))
def second (j : J) (k : Fin M) : Spot J Z M := (j, .inr (.inr (.inr k)))
end Spot

namespace Lane
def store (k : A) (v : J) : Lane J Z A M := .inl (k, .inl v)
def relay (k : A) (e : J × J) : Lane J Z A M := .inl (k, .inr (.inl e))
def reader (k : A) (v : J) (i : Z) : Lane J Z A M := .inl (k, .inr (.inr (v, i)))
def seam (e : J × J) (j : Fin M) : Lane J Z A M := .inr (.inl (e, j))
def left (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inl ((v, i), j)))
def right (v : J) (i : Z) (j : Fin M) : Lane J Z A M := .inr (.inr (.inr ((v, i), j)))

def ends : Lane J Z A M → Spot J Z M × Spot J Z M
  | .inl (_, .inl v) => (.hub v, .storage v)
  | .inl (_, .inr (.inl (v, w))) => (.hub v, .hub w)
  | .inl (_, .inr (.inr (v, i))) => (.hub v, .station v i)
  | .inr (.inl ((v, w), j)) => (.first v j, .first w j)
  | .inr (.inr (.inl ((v, i), j))) => (.station v i, .first v j)
  | .inr (.inr (.inr ((v, i), j))) => (.station v i, .second v j)

def side (l : Lane J Z A M) (b : Bool) := cond b l.ends.2 l.ends.1

end Lane

abbrev Details (α : Type) := ℕ × Decoder α
abbrev Item (M r t : ℕ) (J Z A : Type) := Lane J Z A M × Details (Signal M r t)

def Item.arc (i : Item M r t J Z A) : Arc (Signal M r t) (Lane J Z A M) (Spot J Z M) :=
  ⟨i.1, i.1.side, i.2.1, i.2.2⟩

def keyInfo (k : Details (Surface.Stage.Symbol (M * t))) : Details (Signal M r t) :=
  (k.1, k.2.map Signal.key)

def frontInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width r e, frontDecode M r t e)
def backInfo (e : ℕ) : Details (Signal M r t) := (Chunk.width t e, backDecode M r t e)

namespace Marking
variable {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e) (P : ℕ)

def info : Rules.Line S → Details (Signal M r t)
  | .inl i => keyInfo (Y.width i.1, L.signal i.1)
  | .inr (.inl (i, j)) => frontInfo ((p.1 (.inl i)).val j)
  | .inr (.inr (.inl (i, j))) => frontInfo ((p.1 (.inr i)).val j)
  | .inr (.inr (.inr (i, j))) => backInfo ((p.2 i).val j)

def record (i : Rules.Line S) : Item M r t J Z A := (m.lane i, info L p i)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem side_eq (i : Rules.Line S) (b : Bool) :
    (m.lane i).side b = m.spot (side (S.backdrop.emitted p P) b i) := by
  rcases i with ⟨k, j|j|j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ <;> cases b <;> rfl

theorem arc_eq (i : Rules.Line S) :
    (m.record L p i).arc = arc (L.script p P) m.lane m.spot i := by
  have h : info L p i = ((S.backdrop.emitted p P).width i, (L.script p P).signal i) := by
    rcases i with i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    · exact Prod.ext rfl (decode_comp (Y.code i.1) (L.tag i.1) Signal.key).symm
    all_goals rfl
  unfold record Item.arc
  rw [h]
  exact congrArg (fun f => Arc.mk _ f _ _) (funext (m.side_eq p P i))

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

structure Row (F Z A : Type) (M r t : ℕ) where
  number : Z
  point : F
  ext : Bool → ℕ
  reads : List A
  visible : Finset A
  label : Surface.Stage.Label F (M * r) (M * t)
  first : Fin M → ℕ
  second : Fin M → ℕ

structure Port (F J : Type) (M : ℕ) where
  edge : J × J
  point : F
  energy : Fin M → ℕ

structure Sheet (F J Z A : Type) (M r t : ℕ) where
  mark : J
  rows : List (Row F Z A M r t)
  ports : List (Port F J M)
  catalog : Finset (A × Details (Surface.Stage.Symbol (M * t)))

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

def rowData (i : Place C) : Row F Z A M r t :=
  ⟨m.number i, (item C i).pos, fun s => cond s (L.right.ports i).length (L.left.ports i).length,
    (L.reads i).map m.key, (S.reads i).image m.key, L.label i,
    fun j => ((p.1 (.inr i)).val j).val, fun j => ((p.2 i).val j).val⟩

def portData (i : E × F) : Port F J M :=
  ⟨m.edge i.1, i.2, fun j => ((p.1 (.inl i.1)).val j).val⟩

def entry (k : K) := (m.key k, Y.width k, L.signal k)

def sheet (v : V) : Sheet F J Z A M r t :=
  ⟨m.mark v, (secondList C v).map (m.rowData L p), (C v).ports.map (m.portData p),
    (S.seen v).image (m.entry L)⟩

theorem row_mem (i : Place C) : m.rowData L p i ∈ (m.sheet L p i.1).rows := by
  apply List.mem_map_of_mem
  exact List.mem_map.mpr ⟨i.2, List.mem_finRange _, rfl⟩

theorem row_spec {v} {i : Row F Z A M r t} (h : i ∈ (m.sheet L p v).rows) :
    ∃ j, j.1 = v ∧ m.rowData L p j = i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨_, rfl, rfl⟩

def Observes (v : V) (known : J → A → Prop) : Prop :=
  ∀ i, uses S v i → ∀ k ∈ S.seen v,
    (known (m.mark (S.src i)) (m.key k) ↔ k ∈ S.seen (S.src i)) ∧
    (known (m.mark (S.dst i)) (m.key k) ↔ k ∈ S.seen (S.dst i))

theorem observes (v : V) (known : J → A → Prop)
    (h : ∀ i, uses S v i → ∀ u, uses S u i → ∀ x, known (m.mark u) x ↔ x ∈ (S.seen u).image m.key) :
    m.Observes v known := by
  intro i hi k hk
  have one (u : V) (hu : uses S u i) : known (m.mark u) (m.key k) ↔ k ∈ S.seen u := by
    rw [h i hi u hu, Finset.mem_image]
    refine ⟨fun ⟨j, hj, he⟩ => ?_, fun h => ⟨k, h, rfl⟩⟩
    have hx : k = j := by
      rcases hi with rfl | rfl <;> rcases hu with rfl | rfl
      · exact m.atKey _ hk hj he.symm
      · exact m.across i _ _ hk hj he.symm
      · exact (m.across i _ _ hj hk he).symm
      · exact m.atKey _ hk hj he.symm
    rwa [hx]
  exact ⟨one _ (.inl rfl), one _ (.inr rfl)⟩

end Marking

namespace Sheet
variable (c : Sheet F J Z A M r t) (known : J → A → Prop)

inductive Holds : Item M r t J Z A → Prop
  | store (k) : k ∈ c.catalog → Holds (.store k.1 c.mark, keyInfo k.2)
  | relay (k z) : k ∈ c.catalog → z ∈ c.ports → known z.edge.1 k.1 → known z.edge.2 k.1 →
      Holds (.relay k.1 z.edge, keyInfo k.2)
  | reader (k i) : k ∈ c.catalog → i ∈ c.rows → k.1 ∈ i.visible →
      Holds (.reader k.1 c.mark i.number, keyInfo k.2)
  | seam (z j) : z ∈ c.ports → Holds (.seam z.edge j, frontInfo (z.energy j))
  | left (i j) : i ∈ c.rows → Holds (.left c.mark i.number j, frontInfo (i.first j))
  | right (i j) : i ∈ c.rows → Holds (.right c.mark i.number j, backInfo (i.second j))

end Sheet
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.lines (c : Sheet F J Z A M r t) (known : J → A → Prop) (s : Spot J Z M) :=
  {w | ∃ i, c.Holds known i ∧ i.arc = w ∧ (w.side false = s ∨ w.side true = s)}

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (known : J → A → Prop) (hk : m.Observes v known)

include hk

private theorem holds_of_contains (i : Rules.Line S) (he : contains v i) :
    (m.sheet L p v).Holds known (m.record L p i) := by
  have km (k : K) (h : k ∈ S.seen v) : m.entry L k ∈ (m.sheet L p v).catalog :=
    Finset.mem_image_of_mem _ h
  have pm (i : E) (h : uses S v i) : ∃ z, m.portData p (i, z) ∈ (m.sheet L p v).ports := by
    obtain ⟨z, hz⟩ := m.ports v i h
    exact ⟨z, List.mem_map_of_mem hz⟩
  rcases i with ⟨k, j⟩ | ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩
  · have hu := Marking.known v k j he
    rcases j with j | j | j
    · change j.val = v at he
      subst v
      exact .store (m.entry L k) (km k hu)
    · obtain ⟨z, hz⟩ := pm _ he
      obtain ⟨hs, ht⟩ := hk _ he k hu
      exact .relay (m.entry L k) (m.portData p (j.val, z)) (km k hu) hz
        (hs.mpr j.property.1) (ht.mpr j.property.2)
    · change j.val.1 = v at he
      subst v
      exact .reader (m.entry L k) (m.rowData L p j.val) (km k hu) (m.row_mem L p j.val)
        (Finset.mem_image_of_mem m.key j.property)
  · obtain ⟨z, hz⟩ := pm _ he
    exact .seam (m.portData p (i, z)) x hz
  · change i.1 = v at he
    subst v
    exact .left (m.rowData L p i) x (m.row_mem L p i)
  · change i.1 = v at he
    subst v
    exact .right (m.rowData L p i) x (m.row_mem L p i)

theorem holds (i : Item M r t J Z A) :
    (m.sheet L p v).Holds known i ↔ ∃ j, contains v j ∧ m.record L p j = i := by
  refine ⟨fun h => ?_, fun ⟨j, hj, he⟩ => he ▸ m.holds_of_contains L p v known hk j hj⟩
  cases h with
  | store k hm =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨.inl ⟨i, .inl ⟨v, hi⟩⟩, rfl, rfl⟩
  | relay k z hm hz h₁ h₂ =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have hs := S.meets v j hj
    obtain ⟨hs', ht'⟩ := hk _ hs i hi
    exact ⟨.inl ⟨i, .inr (.inl ⟨j.1, hs'.mp h₁, ht'.mp h₂⟩)⟩, hs, rfl⟩
  | reader k x hm hx hr =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    obtain ⟨l, hl, hli⟩ := Finset.mem_image.mp hr
    have he : l = i := m.atKey _ (S.within j hl) hi hli
    subst l
    exact ⟨.inl ⟨i, .inr (.inr ⟨j, hl⟩)⟩, rfl, rfl⟩
  | seam z k hz =>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact ⟨.inr (.inl (j.1, k)), S.meets v j hj, rfl⟩
  | left x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inl (j, k))), rfl, rfl⟩
  | right x k hx =>
    obtain ⟨j, rfl, rfl⟩ := m.row_spec L p hx
    exact ⟨.inr (.inr (.inr (j, k))), rfl, rfl⟩

omit hk
variable [Field F] [Fintype E] [Fintype V] [Fintype K]

theorem lines (P : ℕ) (z : S.Position) (hz : m.Observes (S.home z) known) :
    (m.sheet L p (S.home z)).lines known (m.spot z) = cloud (L.script p P) m.lane m.spot z := by
  ext c
  constructor
  · rintro ⟨i, hi, rfl, h⟩
    obtain ⟨j, hj, rfl⟩ := (m.holds L p _ _ hz _).mp hi
    rw [m.arc_eq L p P] at h ⊢
    exact ⟨j, h.imp (m.reflect p P z j hj false) (m.reflect p P z j hj true), rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨_, m.holds_of_contains L p _ _ hz _ (of_touch p P _ _ h), m.arc_eq L p P i,
      h.imp (congrArg m.spot) (congrArg m.spot)⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.hub (c : Sheet F J Z A M r t) (known : J → A → Prop) :
    Set (Lane J Z A M × Lane J Z A M) :=
  {p | ∃ k j data, c.Holds known (.inl (k, j), data) ∧ p = (.inl (k, j), Lane.store k c.mark)}

namespace Marking
variable [Fintype E] [Fintype V] [Fintype K]

private theorem contacts_iff (v : V) (i : S.Edge) :
    i ∈ contacts S v ↔ contains v (.inl i : Rules.Line S) := by
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and]
  have eq : S.source i = .inr (.inl v) ∨ S.target i = .inr (.inl v) ↔
      contains v (.inl i : Rules.Line S) := by
    rcases i with ⟨k, j|j|j⟩ <;> simp [Sharing.source, Sharing.start, Sharing.target, contains, uses]
  rw [eq]
  exact ⟨And.right, fun h => ⟨known v i.1 i.2 h, h⟩⟩

variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)
  (v : V) (seen : J → A → Prop) (hk : m.Observes v seen)

private def keyLane (i : S.Edge) := m.lane (.inl i)

include hk in
private theorem pairs_eq :
    {i | ∃ j ∈ (contacts S v).attach.toList.map (mates S v), Prod.map m.keyLane m.keyLane j = i} =
      (m.sheet L p v).hub seen := by
  ext i
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨⟨⟨k, j⟩, hj⟩, _, rfl⟩ := List.mem_map.mp h
    refine ⟨m.key k, m.ordinary j, keyInfo (Y.width k, L.signal k), ?_, rfl⟩
    exact (m.holds L p _ _ hk _).mpr ⟨.inl ⟨k, j⟩, (contacts_iff v _).mp hj, rfl⟩
  · rintro ⟨k, j, data, he, rfl⟩
    obtain ⟨e, hc, eq⟩ := (m.holds L p _ _ hk _).mp he
    have h : m.lane e = .inl (k, j) := congrArg Prod.fst eq
    rcases e with ⟨a, e⟩ | ⟨i, j'⟩ | i
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
      let t : ↥(contacts S v) := ⟨⟨a, e⟩, (contacts_iff v _).mpr hc⟩
      exact ⟨mates S v t, List.mem_map_of_mem (by simp), rfl⟩
    all_goals cases h

include hk in
theorem hub_eq [Field F] (P : ℕ) :
    policy (L.script p P) m.lane (.inl (.inr (.inl v))) = tests ((m.sheet L p v).hub seen) := by
  change operation checkPairs (((hubReads S v).map Sum.inl).map m.lane) = _
  rw [List.map_map]
  change operation checkPairs ((pairs _).map m.keyLane) = _
  rw [reindex_pairs, m.pairs_eq L p v seen hk]

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Classical

abbrev Axis (J Z : Type) := J ⊕ (Bool × Z)

variable {F U X E V K J Z A I : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

abbrev ShapeID (C : V → Surface.Cell F (M * r) (M * t) U E X) := First C ⊕ Place C

def cost (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) : ShapeID C → ℕ :=
  Sum.elim (firstEnergy C e) (secondEnergy C)

def halves (C : V → Surface.Cell F (M * r) (M * t) U E X) (e : E → ℕ) :
    Layout.Shapes M (cost C e) ≃ Profile C e := Equiv.sumPiEquivProdPi _

namespace Marking
variable (m : Marking S J Z A)

def address : ShapeID C → V × Axis J Z
  | .inl (.inl i) => (S.src i, .inl (m.mark (S.dst i)))
  | .inl (.inr i) => (i.1, .inr (false, m.number i))
  | .inr i => (i.1, .inr (true, m.number i))

theorem address_injective : Function.Injective m.address := by
  rintro ((i|i)|i) ((j|j)|j) h
  all_goals simp only [address, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    true_and, false_and, and_false] at h
  · have := m.seams (S.src j) i j (.inl h.1) (.inl rfl) (Prod.ext (congrArg m.mark h.1) h.2)
    rw [this]
  · rw [m.atCell _ _ h.1 h.2]
  · rw [m.atCell _ _ h.1 h.2]

variable (loc : V ↪ I) (e : E → ℕ) {z : ℕ} (hz : ∀ j, cost C e j < 2 ^ z)

def shapeSeat : ShapeID C ↪ I × Axis J Z :=
  (show ShapeID C ↪ V × Axis J Z from ⟨m.address, m.address_injective⟩).trans
    (loc.prodMap (.refl _))

def select : Transcript.Selector (Profile C e) (I × Axis J Z → Digits M z) where
  write p := Pick.write (m.shapeSeat loc) _ hz ((halves C e).symm p)
  read c := ((Pick.selector (m.shapeSeat loc) _ hz).read c).map (halves C e)
  valid c p := by
    simp only [Option.map_eq_some_iff, Transcript.Selector.valid, ← Equiv.eq_symm_apply]
    simp [Pick.selector]

theorem select_some (c : I × Axis J Z → Digits M z) :
    ((m.select loc e hz).read c).isSome ↔ Pick.accepts (m.shapeSeat loc) (cost C e) c := by
  simp [select, Pick.selector]

theorem select_seam (p : Profile C e) (i : E) (j : Fin M) :
    ((m.select loc e hz).write p (loc (S.src i), .inl (m.mark (S.dst i))) j).val =
      ((p.1 (.inl i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inl i)) j

theorem select_first (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (false, m.number i)) j).val =
      ((p.1 (.inr i)).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inl (.inr i)) j

theorem select_second (p : Profile C e) (i : Place C) (j : Fin M) :
    ((m.select loc e hz).write p (loc i.1, .inr (true, m.number i)) j).val =
      ((p.2 i).val j).val :=
  Pick.write_at (m.shapeSeat loc) _ hz ((halves C e).symm p) (.inr i) j

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

private def applyBits (q : Assembly.Pattern F U.d 0 U.e) (j : B 0) (f : B U.e → ℕ → Bool) :=
  q.value j (fun s i => f s i.val)

private def tape (z : U.scheme.Pin r → Bool) (v : G.V) (s : B U.e) (k : ℕ) :=
  if h : k < U.scheme.width r (H.vertex v, s) then z ⟨(H.vertex v, s), ⟨k, h⟩⟩ else false

private theorem table_output (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      (N.star p v).output U.ix u (H.tape z v) := by
  have h : U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      applyBits (U := U) (U.scheme.pattern r (H.vertex v)) (H.vertex v).2.2 (H.tape z v) := by
    unfold Scheme.table applyBits
    congr 1
    funext s i
    unfold tape
    rw [dite_eq_left (show i.val < U.scheme.width r (H.vertex v, s) from i.isLt)]
    rfl
  rw [h, H.active]
  simp only [applyBits, Star.pattern]
  apply congrArg ((N.star p v).output U.ix u)
  funext s i
  have he : U.scheme.width r (H.vertex v, s) = ((N.star p v).desc U.ix u s).1 := by
    unfold Scheme.width; rw [H.active]; rfl
  unfold tape
  split_ifs <;> first | rfl | omega

theorem left (v : G.V) (j : Fin (p.left.ports v).length) :
    H.ends (.inl (.inl (p.left.enum.get v j))) = H.outer v false j :=
  H.at_end ⟨false, .inl ⟨v, j⟩⟩

theorem right (v : G.V) (j : Fin (p.right.ports v).length) :
    H.ends (.inr (.inl (p.right.enum.get v j))) = H.outer v true j :=
  H.at_end ⟨true, .inl ⟨v, j⟩⟩

theorem lbit (t : G.Bit) : H.ends (.inl (.inr t)) = H.inner false t.1 t.2 :=
  H.at_end ⟨false, .inr t⟩

theorem rbit (t : G.Bit) : H.ends (.inr (.inr t)) = H.inner true t.1 t.2 :=
  H.at_end ⟨true, .inr t⟩

private theorem read_out (z : U.scheme.Pin r → Bool) (v : G.V) (s : Bool) :
    (List.ofFn fun i : Fin ((N.star p v).ext s) => H.tape z v (U.ix (s, none)) i) =
      List.ofFn (fun i => z (H.outer v s i)) := by
  apply congrArg List.ofFn
  funext i
  rw [tape, dite_eq_left (show i.val < U.scheme.width r (H.exterior v s) by
    rw [(H.exterior_info v s).1]; exact i.isLt)]
  rfl

private def contents (z : U.scheme.Pin r → Bool) (v : G.V) :=
  (N.star p v).body U.ix u (H.tape z v)

private theorem contents_at (z : U.scheme.Pin r → Bool) (s : Bool) (e : G.E) :
    H.contents z (side G s e) s (N.lane e) = List.ofFn (fun i => z (H.inner s e i)) := by
  unfold contents Star.body
  rw [N.link_at]
  apply congrArg List.ofFn
  funext i
  rw [dite_eq_left ((H.unit_lt e i).trans_le (H.bound e))]
  change H.tape z _ (H.unit s e (H.unitIndex e i)).2 _ = _
  have hj := (H.inner s e i).2.isLt
  unfold tape
  split_ifs with hh
  swap
  · exact (hh hj).elim
  rfl

private theorem local_congr (s : Order.Script G α) (v : G.V) (x y : List Bool) (f g : G.E → Option α)
    (h : ∀ e, G.src e = v ∨ G.dst e = v → f e = g e) :
    s.localValue v x y f = s.localValue v x y g := by
  have hc : (∀ e, G.src e = v → f e ≠ none) ↔ ∀ e, G.src e = v → g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (.inl he)]
  have hr : (∀ e ∈ s.reads v, f e ≠ none) ↔ ∀ e ∈ s.reads v, g e ≠ none :=
    forall₂_congr fun e he => by rw [h e (s.incident _ _ he)]
  have hv : (s.reads v).filterMap f = (s.reads v).filterMap g :=
    List.filterMap_congr fun e he => h e (s.incident _ _ he)
  simp only [Order.Script.localValue, hc, hr, hv]

theorem value (z : U.scheme.Pin r → Bool) (v : G.V) :
    U.scheme.table r (H.vertex v) (z ∘ U.scheme.port r (H.vertex v)) =
      p.drawing.diagram.weight v ((z ∘ H.ends) ∘ .inl) ((z ∘ H.ends) ∘ .inr) := by
  rw [H.table_output, p.weight_eq]
  unfold Star.output
  simp only [H.read_out]
  have hl : List.ofFn (fun i => z (H.outer v false i)) =
      (p.left.ports v).map (fun i => z (H.ends (.inl (.inl i)))) := by
    rw [← p.left.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.left v i).symm)
  have hr : List.ofFn (fun i => z (H.outer v true i)) =
      (p.right.ports v).map (fun i => z (H.ends (.inr (.inl i)))) := by
    rw [← p.right.values]
    exact congrArg List.ofFn (funext fun i => congrArg z (H.right v i).symm)
  rw [hl, hr]
  apply local_congr
  intro e he
  change p.signal e (H.contents z v (decide (G.src e ≠ v)) (N.lane e)) = _
  by_cases h : G.src e = v
  · subst v
    have hh := H.contents_at z false e
    change H.contents z (G.src e) false _ = _ at hh
    simp only [Order.Script.token, ne_eq, not_true_eq_false, decide_false, ite_true, hh, Function.comp_apply, H.lbit]
  · have hv := he.resolve_left h
    subst v
    have hh := H.contents_at z true e
    change H.contents z (G.dst e) true _ = _ at hh
    simp only [Order.Script.token, ne_eq, h, not_false_eq_true, decide_true, ite_false, hh, Function.comp_apply, H.rbit]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds
open Sphere SphereScale Surface
open Sphere.Layout (Alphabet Key Sharing Place)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {h D T b d g M r t σ j : ℕ} {W : ℝ}
  {P : Input F x y h D T (d * b) g W} {Y : Alphabet P.Occupied}
  {s : Stage F (M * r) (M * t) Z P.Occupied P.grid.Seam X} {Q : Key.Source Y x y s}
  (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b d)

omit [Field F] in
include bound sc in
theorem shape_bound (i : Print.ShapeID s.scene.cell) : Print.cost s.scene.cell s.scene.level i ≤
    depth σ D g j (d * b) := by
  rcases i with ((i|i)|i)
  · exact (bound.seamEnergy i).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ sc.pos))
  · exact ((Nat.le_mul_of_pos_left _ sc.pos).trans (Nat.le_add_right _ _)).trans (bound.energy i)
  · exact (Nat.le_add_left _ _).trans (bound.energy i)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input.FinalBounds

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Rounds
variable {F U X E V K : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k σ j B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  [Fintype E] [Fintype V] [Fintype K]

omit [Fintype K] in
theorem Raw.with_steer (hr : G.Raw σ j B m e thin selector) (s : Steering P.adj (D ^ k)) :
    ({G with steer := s} : S.Geo P k).Raw σ j B m e thin selector :=
  ⟨hr.occupied, hr.seams, hr.seamEnergy, hr.energy, hr.collected, hr.collectors, hr.exterior, hr.square,
    hr.light, hr.heavy, hr.auxiliary, hr.residue, hr.keys, hr.keyWidth, hr.selectorWidth, hr.reads⟩

variable [Field F] {n u A : ℕ} (hD : D = 2 ^ n) (hd : 4 ≤ D) (hu : 0 < u)
  (p : Profile C e) (hs : Concentrated P (G.output hD hd p j hu) A n σ)

include hs in
theorem capacity (hA : 1 ≤ A) {cap : ℕ} (hc : A * D * T ≤ u * cap) (i : (S.backdrop.emitted p j).E) :
    Diagram.padWidth u ((S.backdrop.emitted p j).width i) / u ≤ cap := by
  let H := G.layout hD hd p j
  let B := S.backdrop.emitted p j
  have he := H.arity_max (G.exposed hD hd p j) hu hs (by omega) hA (.inl (B.src i))
  have h₁ := Fanout.source_arity (B.pad u) i
  have h₂ := Routes.old_arity (H.pad u).route (B.src i)
  have hw : Diagram.padWidth u (B.width i) ≤ u * cap := h₁.trans (h₂.ge.trans (he.trans hc))
  exact (Nat.div_le_div_right hw).trans_eq (Nat.mul_div_cancel_left _ hu)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

variable {F α A : Type} [Field F] {a b : Wire} {u : ℕ} {G : Bundled F a b}
  {U : Engine F A} {r : U.scheme.format.obj} {N : Names G A U.d} {p : Order.Script G α}
  (H : Frame U r N p u)

def seating : Seating U.scheme r p.drawing.diagram where
  vertex := H.vertex
  ends := H.ends
  station := H.owner
  value := H.value
  empty v hv t := by
    have he (q : Assembly.Pattern F U.d 0 U.e) (h : q = Star.vacant)
        (x : ∀ s, Fin (q.width v.2.2 s) → Bool) : q.value v.2.2 x = 1 := by subst q; rfl
    exact he _ (H.inactive v hv) _

def presentation : U.scheme.Presentation r p.drawing.diagram where
  toSeating := H.seating.seat
  proper := H.proper
  internal e := by
    rw [H.seating.ends_eq]
    change U.scheme.Joins r (H.ends (.inl (.inr e))) (H.ends (.inr (.inr e)))
    rw [H.lbit, H.rbit]
    exact ⟨(H.unit_info false e.1 _ (H.unit_lt _ e.2)).2.2, rfl⟩
  input i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.left.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inl (.inl (p.left.enum.get v j)))).1 = none
    rw [H.left v j]
    exact (H.exterior_info v false).2.2
  output i := by
    obtain ⟨⟨v, j⟩, rfl⟩ := p.right.enum.full.surjective i
    rw [H.seating.ends_eq]
    change U.scheme.peer r (H.ends (.inr (.inl (p.right.enum.get v j)))).1 = none
    rw [H.right v j]
    exact (H.exterior_info v true).2.2

theorem vertex_eq : H.presentation.vertex = H.vertex := rfl

theorem ends_eq : H.presentation.toSeating.ends = H.ends := H.seating.ends_eq

theorem directed : H.presentation.Directed := by
  intro q
  rw [H.ends_eq]
  exact H.directed_end q

include H in
theorem uniform (i : U.scheme.Span) (hi : (U.scheme.peer r i).isSome) : U.scheme.width r i = u := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨s, e, t, ht, rfl, _⟩ := H.peer_spec _ _ hj
  exact (H.unit_info s e t ht).1

theorem neighbor (v w : G.V) (i j : B U.e)
    (h : U.scheme.peer r (H.vertex v, i) = some (H.vertex w, j)) :
    (U.scheme.pattern r (H.vertex v)).peer 0 i = some (N.near v w, 0, j) := by
  obtain ⟨s, e, l, hl, hi, hj⟩ := H.peer_spec _ _ h
  obtain ⟨hv, rfl⟩ := Prod.mk.inj hi
  obtain ⟨hw, rfl⟩ := Prod.mk.inj hj
  rw [H.vertex.injective hv, H.vertex.injective hw]
  exact H.unit_local s e l hl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print.Frame
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Classical

structure Inventory (F α A X : Type) where
  ext : Bool → ℕ
  lines : Set (Arc α A X)
  command : Policy F α A

variable {F X A α I V : Type} [Field F] {a b : Wire} {d z : ℕ} {G : Bundled F a b}
  {T : Trie V d}

def describe (p : Order.Script G α) (lane : G.E → A) (name : G.V → X) (v : G.V) :
    Inventory F α A X := ⟨Names.extSize p v, cloud p lane name v, policy p lane v⟩

def Inventory.star (c : Inventory F α A X) (x : Node X d) (u : ℕ) (w : Branch X d)
    (near : Node X d → Node X d → B z) : Star F (Layer A d) z :=
  printStar x (channels x w u c.lines) near (if x.isLeft then c.ext else fun _ => 0)
    (routePolicy x w c.lines c.command)

variable (H : Fanout G T I) (u : ℕ) (lane : G.E → A) (hu : Unique G lane)
  (idx : Node G.V d → Node G.V d → B z)

abbrev routeNames : Names (H.pad u).route.net (Layer A d) z := Unique.names (layer H u lane) (unique_layer H u lane hu) idx

theorem printed (p : Order.Script G α) (name : G.V → X) (v : Node G.V d)
    (hs : Same name (root v)) (w : Branch X d)
    (hf : ∀ e, touches G (root v) e → Follows H name w e)
    (near : Node X d → Node X d → B z)
    (hn : ∀ b e, side (H.pad u).route.net b e = v →
      near (lift name v) (lift name (side (H.pad u).route.net (!b) e)) =
        idx v (side (H.pad u).route.net (!b) e)) :
    (routeNames H u lane hu idx).star ((p.pad u).route (H.pad u).route) v =
      (describe p lane name (root v)).star (lift name v) u w near := by
  let N := routeNames H u lane hu idx
  let q := (p.pad u).route (H.pad u).route
  have h : Names.extSize q v = if (lift name v).isLeft then Names.extSize p (root v) else fun _ => 0 := by
    cases v <;> funext s <;> cases s <;> rfl
  calc
    _ = printStar (lift name v) (cloud q (layer H u lane) (lift name) v) near
        (Names.extSize q v) (policy q (layer H u lane) v) := by
      apply star_eq N q v (lift name) (unique_layer H u lane hu) (same_layer H u name v hs)
      intro b e he
      change _ = idx (side _ b e) (side _ (!b) e)
      rw [he]
      exact hn b e he
    _ = _ := by
      rw [h]
      unfold q
      rw [routed_cloud H u lane p name w v hs hf, policy_routed H u lane p name w hu v hs hf]
      rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring

variable {F V X Y I α A : Type} {d z : ℕ}

structure Guide (X : Type) (d z : ℕ) where
  branch : Branch X d
  next : Node X d → Node X d → B z

def Guide.make (T : Trie V d) (index : Node V d → Node V d → B z) (find : X → V) :
    Guide X d z where
  branch x y := T.address (find x) (find y)
  next x y := index (lift find x) (lift find y)

def Guide.emit [Field F] (W : Guide X d z) (v : Node X d) (u : ℕ)
    (p : Option (Inventory F α A X)) : Option (Star F (Layer A d) z) :=
  p.map (fun s => s.star v u W.branch W.next)

variable {a b : Wire} {G : Bundled F a b} {T : Trie V d} (H : Fanout G T I)
  (idx : Node V d → Node V d → B z)

def pointer (v w : Node G.V d) := idx (H.place v).1 (H.place w).1

def Locates (name : G.V → X) (find : X → V) (v : G.V) :=
  ∀ w, (w = v ∨ ∃ e, touches G v e ∧ touches G w e) → find (name w) = (H.site w).1

private theorem lift_name (name : G.V → X) (find : X → V) (v : Node G.V d)
    (h : find (name (root v)) = (H.site (root v)).1) :
    lift find (lift name v) = (H.place v).1 := by
  cases v with
  | inl v => exact congrArg Sum.inl h
  | inr v => exact congrArg (fun x => Sum.inr (x, v.2)) h

variable [Field F]

theorem print_local (u : ℕ) (lane : G.E → A) (hu : Unique G lane) (p : Order.Script G α)
    (name : G.V → X) (v : Node G.V d) (hs : Same name (root v))
    (find : X → V) (hf : Locates H name find (root v)) :
    (Guide.make T idx find).emit (lift name v) u (some (describe p lane name (root v))) =
      some ((routeNames H u lane hu (pointer H idx)).star ((p.pad u).route (H.pad u).route) v) := by
  let W := Guide.make T idx find
  have follows (e : G.E) (he : touches G (root v) e) : Follows H name W.branch e := by
    intro s
    change T.address (find (name _)) (find (name _)) = _
    have ht (s : Bool) := hf _ (.inr ⟨e, he, touches_side _ s e⟩)
    rw [ht, ht]
  have step b i (h : side (H.pad u).route.net b i = v) :
      W.next (lift name v) (lift name (side (H.pad u).route.net (!b) i)) =
        pointer H idx v (side (H.pad u).route.net (!b) i) := by
    let w := side (H.pad u).route.net (!b) i
    have hv : touches G (root v) i.1 := h ▸ end_root H u b i
    change idx (lift find (lift name v)) (lift find (lift name w)) = _
    rw [lift_name H name find v (hf _ (.inl rfl)),
      lift_name H name find w (hf _ (.inr ⟨i.1, hv, end_root H u (!b) i⟩))]
    rfl
  exact congrArg some (printed H u lane hu (pointer H idx) p name v hs W.branch follows W.next step).symm

end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open OAI.LinearAlgebra.MatrixExponent.Sphere.Order

variable {F U X E V K J Z A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y}

def Sheet.get (c : Sheet F J Z A M r t) (z : Z) :=
  if h : ∃ i ∈ c.rows, i.number = z then some h.choose else none

theorem Sheet.get_spec (c : Sheet F J Z A M r t) {z : Z} {i} (h : c.get z = some i) :
    i ∈ c.rows ∧ i.number = z := by
  unfold get at h
  split_ifs at h with he
  exact Option.some.inj h ▸ he.choose_spec

def Row.operands (i : Row F Z A M r t) (v : J) : List (Lane J Z A M) :=
  i.reads.map (fun k => .reader k v i.number) ++ List.ofFn (Lane.left v i.number) ++
    List.ofFn (Lane.right v i.number)

namespace Sheet
variable [Field F] (c : Sheet F J Z A M r t) (P : ℕ)

def first (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.first
    (c.rows.map (fun i => i.point ^ P) ++ c.ports.map (fun i => i.point ^ P)))
    (c.rows.map (fun i => Lane.left c.mark i.number j) ++ c.ports.map (fun i => Lane.seam i.edge j))

def second (j : Fin M) : Policy F (Signal M r t) (Lane J Z A M) :=
  operation (chamber Signal.second (c.rows.map Row.point))
    (c.rows.map (fun i => Lane.right c.mark i.number j))

def job (known : J → A → Prop) (z : Spot J Z M) :
    Option ((Bool → ℕ) × Policy F (Signal M r t) (Lane J Z A M)) :=
  match z.2 with
  | .inl i => (c.get i).map (fun j => (j.ext, operation (load j.label) (j.operands c.mark)))
  | .inr (.inl false) => some (fun _ => 0, tests (c.hub known))
  | .inr (.inl true) => some (fun _ => 0, operation (fun _ _ _ => 1) [])
  | .inr (.inr (.inl j)) => some (fun _ => 0, c.first P j)
  | .inr (.inr (.inr j)) => some (fun _ => 0, c.second j)

def inventory (known : J → A → Prop) (z : Spot J Z M) :
    Option (Inventory F (Signal M r t) (Lane J Z A M) (Spot J Z M)) :=
  if z.1 = c.mark then (c.job P known z).map (fun x => ⟨x.1, c.lines known z, x.2⟩) else none

end Sheet

namespace Marking
variable (m : Marking S J Z A) (L : Rules S) {e : E → ℕ} (p : Profile C e)

theorem get_eq (i : Place C) :
    (m.sheet L p i.1).get (m.number i) = some (m.rowData L p i) := by
  have h : ∃ j ∈ (m.sheet L p i.1).rows, j.number = m.number i :=
    ⟨_, m.row_mem L p i, rfl⟩
  rw [Sheet.get, dite_eq_left h]
  obtain ⟨j, hj, he⟩ := m.row_spec L p h.choose_spec.1
  have hn := h.choose_spec.2
  rw [← he] at hn ⊢
  rw [m.atCell j i hj hn]

variable [Field F] [Fintype E] [Fintype V] [Fintype K] (P : ℕ)

omit [Field F] in
private theorem row_operands (i : Place C) :
    (L.operands (.inl (.inl i))).map m.lane = (m.rowData L p i).operands (m.mark i.1) := by
  simp only [Rules.operands, Row.operands, rowData, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  rfl

theorem first_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inl (v, j))) = (m.sheet L p v).first P j := by
  change operation (chamber Signal.first ((firstList C v).map (firstPoint C P)))
    (((firstList C v).map (Rules.first j)).map m.lane) = _
  unfold Sheet.first sheet
  simp only [firstList, secondList, List.map_append, List.map_map]
  rfl

theorem second_eq (v : V) (j : Fin M) :
    policy (L.script p P) m.lane (.inr (.inr (v, j))) = (m.sheet L p v).second j := by
  change operation (chamber Signal.second ((secondList C v).map (secondPoint C)))
    (((secondList C v).map (fun i => Rules.back i j)).map m.lane) = _
  unfold Sheet.second sheet
  simp only [secondList, List.map_map]
  rfl

private theorem job_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).job P known (m.spot s) =
      some (Names.extSize (L.script p P) s, policy (L.script p P) m.lane s) := by
  rcases s with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  · change ((m.sheet L p i.1).get (m.number i)).map _ = _
    rw [m.get_eq, Option.map_some]
    change some ((m.rowData L p i).ext, operation (load (L.label i))
      ((m.rowData L p i).operands (m.mark i.1))) = _
    rw [← m.row_operands]
    rfl
  · rw [m.hub_eq L p v known h]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.first_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl
  · rw [m.second_eq]
    refine congrArg some (Prod.ext ?_ rfl)
    funext b; cases b <;> rfl

theorem inventory_eq (known : J → A → Prop) (s : S.Position) (h : m.Observes (S.home s) known) :
    (m.sheet L p (S.home s)).inventory P known (m.spot s) =
      some (describe (L.script p P) m.lane m.spot s) := by
  have he : (m.spot s).1 = (m.sheet L p (S.home s)).mark := m.home_mark s
  rw [Sheet.inventory, ite_eq_left he, m.job_eq L p P known s h, Option.map_some]
  rw [m.lines L p known P s h]
  rfl

omit [Fintype E] [Fintype V] [Fintype K] in
theorem inventory_live (known : J → A → Prop) (v : V) (s : Spot J Z M)
    (h : ((m.sheet L p v).inventory P known s).isSome) :
    ∃ z, S.home z = v ∧ m.spot z = s := by
  unfold Sheet.inventory at h
  split_ifs at h with he
  swap
  · contradiction
  obtain ⟨j, i | (_ | _) | i | i⟩ := s
  all_goals change j = m.mark v at he
  all_goals subst j
  · change ((m.sheet L p v).get i |>.map _ |>.map _).isSome at h
    obtain ⟨u, hu⟩ : ∃ u, (m.sheet L p v).get i = some u := by
      cases eq : (m.sheet L p v).get i
      · simp [eq] at h
      · exact ⟨_, rfl⟩
    obtain ⟨hm, hn⟩ := (m.sheet L p v).get_spec hu
    obtain ⟨z, hz, rfl⟩ := m.row_spec L p hm
    exact ⟨.inl (.inl z), hz, Prod.ext (congrArg m.mark hz) (congrArg Sum.inl hn)⟩
  · exact ⟨.inl (.inr (.inl v)), rfl, rfl⟩
  · exact ⟨.inl (.inr (.inr v)), rfl, rfl⟩
  · exact ⟨.inr (.inl (v, i)), rfl, rfl⟩
  · exact ⟨.inr (.inr (v, i)), rfl, rfl⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical OAI.LinearAlgebra.MatrixExponent.Sphere.Layout Coloring Assembly

structure Request (F J Z A : Type) (M r t d z : ℕ) where
  sheet : Sheet F J Z A M r t
  footprint : Finset (J × A)
  guide : Guide (Spot J Z M) d z
  seat : Node (Spot J Z M) d

variable {F J Z A : Type} [Field F] {M r t d z c s : ℕ}

def Request.known (q : Request F J Z A M r t d z) (v : J) (k : A) := (v, k) ∈ q.footprint

def Request.emit (q : Request F J Z A M r t d z) (P u : ℕ) :=
  q.guide.emit q.seat u (q.sheet.inventory P q.known (root q.seat))

def pattern (x : Option (Request F J Z A M r t d z)) (P u : ℕ)
    (ix : Band (Layer (Lane J Z A M) d) c ↪ B s) :=
  ((x.bind fun q => q.emit P u).map fun b => b.pattern ix u).getD Star.vacant

theorem root_lift {V X : Type} (f : V → X) (v : Node V d) : root (lift f v) = f (root v) := by
  cases v <;> rfl

namespace Marking
variable {U X E V K : Type} [Fintype E] [Fintype V] [Fintype K]
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (m : Marking S J Z A) (L : Order.Rules S) {e : E → ℕ} (p : Profile C e)
  (P u : ℕ) {I V' : Type} {T : Trie V' d} (H : Fanout (S.backdrop.emitted p P) T I)
  (idx : Node V' d → Node V' d → B z)

abbrev names := routeNames H u m.lane (m.unique p P) (pointer H idx)

theorem emit_eq (v : Node S.Position d) (x : Request F J Z A M r t d z)
    (h : x.sheet = m.sheet L p (S.home (root v)))
    (hobs : m.Observes (S.home (root v)) x.known) (hseat : x.seat = lift m.spot v)
    (find : Spot J Z M → V') (hloc : Locates H m.spot find (root v))
    (hg : x.guide = Guide.make T idx find) :
    x.emit P u = some ((m.names p P u H idx).star (((L.script p P).pad u).route (H.pad u).route) v) := by
  rw [Request.emit, hseat, hg, h, root_lift, m.inventory_eq L p P _ _ hobs]
  exact print_local H idx u m.lane (m.unique p P) (L.script p P) m.spot v (m.same p P _) find hloc

omit [Fintype E] [Fintype V] [Fintype K] in
theorem emit_live (v : V) (x : Request F J Z A M r t d z) (h : x.sheet = m.sheet L p v)
    (hx : (x.emit P u).isSome) :
    ∃ w : Node S.Position d, S.home (root w) = v ∧ lift m.spot w = x.seat := by
  have hr : ((m.sheet L p v).inventory P x.known (root x.seat)).isSome := by
    simpa [Request.emit, Guide.emit, h] using hx
  obtain ⟨w, hw, he⟩ := m.inventory_live L p P _ _ _ hr
  cases eq : x.seat with
  | inl s =>
    rw [eq] at he
    exact ⟨.inl w, hw, congrArg Sum.inl he⟩
  | inr s =>
    rw [eq] at he
    exact ⟨.inr (w, s.2), hw, congrArg (fun t => Sum.inr (t, s.2)) he⟩

end Marking
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Coloring Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Number (D k : ℕ) := Bool × Fin (D ^ k)
abbrev Bench (V : Type) (M D k : ℕ) := V × Sharing.Slot M D k
abbrev Host (V : Type) (M D k d : ℕ) := Node (Bench V M D k) (Sharing.radius k * d)

variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (m : Marking S J (Number D k) A)

structure Compass where
  color : P.V → J
  distinct : ∀ v, Set.InjOn color (insert v (P.adj v) : Finset P.V)
  cell : ∀ v, m.mark v = color (G.site v).1
  row : ∀ i, m.number i = (decide (G.frozen i), Fin.castLE (G.count i.1) i.2)

namespace Compass
variable {G m} (B : Compass G m)

def find (v : P.V) (j : J) :=
  if h : ∃ w ∈ insert v (P.adj v), B.color w = j then h.choose else v

theorem location (v w : P.V) (hw : w ∈ insert v (P.adj v)) : B.find v (B.color w) = w := by
  have h : ∃ i ∈ insert v (P.adj v), B.color i = B.color w := ⟨w, hw, rfl⟩
  rw [find, dite_eq_left h]
  exact B.distinct v h.choose_spec.1 hw h.choose_spec.2

abbrev paint : Bench P.V M D k → Spot J (Number D k) M := Prod.map B.color id
abbrev resolve (v : P.V) : Spot J (Number D k) M → Bench P.V M D k := Prod.map (B.find v) id

def seat (v : Host P.V M D k d) := lift B.paint v

theorem spot (i : S.Position) : m.spot i = B.paint (G.place i).1 := by
  rcases i with ((i|v|v)|(⟨v, j⟩|⟨v, j⟩))
  all_goals simp [Marking.spot, paint, Sharing.Geo.place, Sharing.Geo.slot, Sharing.home,
    Layout.Grid.point, B.row, B.cell]

variable (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def guide (v : P.V) := Guide.make (G.tree hD hd) idx (B.resolve v)

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L : ℕ)

theorem seat_eq (v : Node S.Position (Sharing.radius k * d)) :
    B.seat ((G.layout hD hd p L).place v).1 = lift m.spot v := by
  cases v with
  | inl v => exact congrArg Sum.inl (B.spot v).symm
  | inr v => exact congrArg (fun i => Sum.inr (i, v.2)) (B.spot v.1).symm

theorem home_eq (v : Node S.Position (Sharing.radius k * d)) :
    ((root ((G.layout hD hd p L).place v).1).1, ((G.layout hD hd p L).place v).2) =
      G.site (S.home (root v)) := by cases v <;> rfl

theorem locates (v : S.Position) :
    Locates (G.layout hD hd p L) m.spot (B.resolve (G.site (S.home v)).1) v := by
  intro w hw
  have hnear {x y : S.Position} (i : (S.backdrop.emitted p L).E)
      (hx : (S.backdrop.emitted p L).src i = x) (hy : (S.backdrop.emitted p L).dst i = y) :
      (G.site (S.home y)).1 ∈ insert (G.site (S.home x)).1 (P.adj (G.site (S.home x)).1) := by
    have h := (G.layout hD hd p L).near i
    change (G.place _).1 ∈ G.neighbors (G.place _).1 at h
    rw [hx, hy] at h
    exact (Finset.mem_product.mp h).1
  have hit : (G.site (S.home w)).1 ∈ insert (G.site (S.home v)).1 (P.adj (G.site (S.home v)).1) := by
    rcases hw with rfl | ⟨i, hv, hv'⟩
    · simp
    rcases hv with hv|hv <;> rcases hv' with hw|hw
    · rw [← hw, hv]; simp
    · exact hnear i hv hw
    · exact Finset.mem_insert.mpr ((Finset.mem_insert.mp (hnear i hw hv)).imp Eq.symm (P.sym _ _))
    · rw [← hw, hv]; simp
  rw [B.spot]
  exact Prod.ext (B.location _ _ hit) rfl

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Rounds
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

abbrev Page (F J Z A : Type) (M r t : ℕ) := Sheet F J Z A M r t × Finset (J × A)

namespace Compass
variable {F U X E V K J A : Type} {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d z : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A}
  (B : Compass G m) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  (idx : Host P.V M D k d → Host P.V M D k d → Coloring.B z)

def request (v : Host P.V M D k d) (pg : Page F J (Number D k) A M r t) :
    Request F J (Number D k) A M r t (Sharing.radius k * d) z :=
  ⟨pg.1, pg.2, B.guide hD hd idx (root v).1, B.seat v⟩

def requestAt (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))
    (v : Host P.V M D k d × Packing.Cell h) :=
  (pages ((root v.1).1, v.2)).map (B.request hD hd idx v.1)

private theorem seat_inj {x y : Host P.V M D k d} (hh : (root x).1 = (root y).1)
    (he : B.seat x = B.seat y) : x = y :=
  lift_eq (fun h => Prod.ext hh (congrArg (fun i : Spot J (Number D k) M => i.2) h)) he

variable [Field F] [Fintype E] [Fintype V] [Fintype K]
  {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

structure Ready : Prop where
  active : ∀ v, ∃ f, pages (G.site v) = some (m.sheet q p v, f) ∧
    m.Observes v (fun j a => (j, a) ∈ f)
  inactive : ∀ v ∉ Set.range G.site, pages v = none

theorem print_active (hs : Ready (G := G) (m := m) p q pages) (v : Node S.Position (Sharing.radius k * d)) :
    ((B.requestAt hD hd idx pages (((G.layout hD hd p L)).place v)).bind fun a => a.emit L u) =
      some ((m.names p L u (G.layout hD hd p L) idx).star (((G.layout hD hd p L)).routed (q.script p L) u) v) := by
  obtain ⟨f, hf, ha⟩ := hs.active (S.home (root v))
  have hh := home_eq (G := G) hD hd p L v
  rw [requestAt, hh, hf, Option.map_some, Option.bind_some]
  apply m.emit_eq q p L u (G.layout hD hd p L) idx v (B.request hD hd idx (((G.layout hD hd p L)).place v).1 (_, f)) rfl ha (B.seat_eq hD hd p L v)
    _ (B.locates hD hd p L (root v))
  exact congrArg (B.guide hD hd idx) (congrArg Prod.fst hh)

theorem print_vacant (hs : Ready (G := G) (m := m) p q pages)
    (x : Host P.V M D k d × Packing.Cell h) (hx : x ∉ Set.range ((G.layout hD hd p L)).place) :
    ((B.requestAt hD hd idx pages x).bind fun a => a.emit L u) = none := by
  by_cases hv : ((root x.1).1, x.2) ∈ Set.range G.site
  swap
  · simp [requestAt, hs.inactive _ hv]
  obtain ⟨v, he⟩ := hv
  obtain ⟨f, hf, _⟩ := hs.active v
  rw [requestAt, ← he, hf, Option.map_some, Option.bind_some]
  by_contra hne
  obtain ⟨w, hw, ha⟩ := m.emit_live q p L u v (B.request hD hd idx x.1 (m.sheet q p v, f))
    rfl (Option.isSome_iff_ne_none.mpr hne)
  have hh := home_eq (G := G) hD hd p L w
  rw [hw, he] at hh
  exact hx ⟨w, Prod.ext (B.seat_inj (Prod.mk.inj hh).1 ((B.seat_eq hD hd p L w).trans ha))
    (Prod.mk.inj hh).2⟩

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Print
open Classical Rounds Coloring
open OAI.LinearAlgebra.MatrixExponent.Sphere.Layout (Sharing Place Profile Alphabet Node)

def Engine.seat {F A V I : Type} (U : Engine F A) (host : V ↪ B U.m) (block : I ↪ B U.h) :
    V × I ↪ U.scheme.Vtx :=
  ⟨fun x => (host x.1, block x.2, 0), fun _ _ h =>
    Prod.ext (host.injective (congrArg Prod.fst h)) (block.injective (congrArg (fun y => y.2.1) h))⟩

namespace Compass
variable {F T X E V K J A : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D W₀ R g k d : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  {G : S.Geo P k} {m : Marking S J (Number D k) A} (T : Compass G m)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) {e : E → ℕ} (p : Profile C e) (L u : ℕ) (q : Order.Rules S)

abbrev FinalLane (J A : Type) (M D k d : ℕ) := Layer (Lane J (Number D k) A M) (Sharing.radius k * d)

variable {U : Engine F (FinalLane J A M D k d)}
  (host : Host P.V M D k d ↪ B U.m) (block : Packing.Cell h ↪ B U.h)
  (idx : Host P.V M D k d → Host P.V M D k d → B U.d)
  (rows : U.scheme.format.obj)
  (pages : P.V × Packing.Cell h → Option (Page F J (Number D k) A M r t))

def vertex : Node S.Position (Sharing.radius k * d) ↪ U.scheme.Vtx :=
  (show Node S.Position (Sharing.radius k * d) ↪ _ from ⟨((G.layout hD hd p L)).place, ((G.layout hD hd p L)).injective⟩).trans
    (U.seat host block)

structure Prints : Prop where
  pattern : ∀ i, U.scheme.pattern rows (U.seat host block i) =
    Print.pattern (T.requestAt hD hd idx pages i) L u U.ix
  padding : ∀ i ∉ Set.range (U.seat host block), U.scheme.pattern rows i = Star.vacant
  nav : ∀ v w, w ∈ (G.tree hD hd).adj v → (rows (host v)).1 (idx v w) = host w

def frame (hu : 0 < u) (hw : ∀ i, Diagram.padWidth u ((S.backdrop.emitted p L).width i) / u ≤ U.cap)
    (hs : Ready (G := G) (m := m) p q pages)
    (hr : T.Prints hD hd L u host block idx rows pages) :
    Frame U rows (m.names p L u (G.layout hD hd p L) idx) (((G.layout hD hd p L)).routed (q.script p L) u) u where
  vertex := vertex (G := G) hD hd p L host block
  pos := hu
  width i := Diagram.dvd_padWidth hu _
  bound i := hw i.1
  active v := by
    change U.scheme.pattern rows (U.seat host block (((G.layout hD hd p L)).place v)) = _
    rw [hr.pattern, Print.pattern, T.print_active hD hd idx p L u q pages hs]
    rfl
  inactive v hv := by
    by_cases hx : v ∈ Set.range (U.seat host block)
    · obtain ⟨z, rfl⟩ := hx
      have hz : z ∉ Set.range ((G.layout hD hd p L)).place := fun ⟨w, h⟩ => hv ⟨w, congrArg (U.seat host block) h⟩
      rw [hr.pattern, Print.pattern, T.print_vacant hD hd idx p L u q pages hs _ hz]
      rfl
    · exact hr.padding v hx
  address s i := by
    let x := ((G.layout hD hd p L)).place (side (((G.layout hD hd p L)).pad u).route.net s i)
    let y := ((G.layout hD hd p L)).place (side (((G.layout hD hd p L)).pad u).route.net (!s) i)
    have he : x.2 = y.2 ∧ y.1 ∈ (G.tree hD hd).adj x.1 := by
      have hi := (((G.layout hD hd p L)).pad u).edges i
      have hp (v : Node S.Position (Sharing.radius k * d)) : (((G.layout hD hd p L)).pad u).place v = ((G.layout hD hd p L)).place v := by
        cases v <;> rfl
      simp only [Layout.Fanout.linked, hp] at hi
      unfold x y
      cases s
      · exact hi
      · exact ⟨hi.1.symm, (G.tree hD hd).adj_symm hi.2⟩
    change ((rows (host x.1)).1 (idx x.1 y.1), block x.2, (0 : B 0)) = (host y.1, block y.2, 0)
    rw [hr.nav _ _ he.2, he.1]

end Compass
end OAI.LinearAlgebra.MatrixExponent.Sphere.Print
end
end
