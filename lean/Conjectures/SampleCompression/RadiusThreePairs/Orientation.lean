import Mathlib

/-! Assigning an endpoint to each edge of a repair graph. -/

namespace PairBall

open Finset
open scoped Classical

section

variable {X : Type} {R : X → X → Prop}

private def leaf (R : X → X → Prop) (x : X) : Prop :=
  ∀ y w, R x y → R x w → y = w

private theorem edge_ne (irr : ∀ x, ¬ R x x) {x y : X} (h : R x y) : x ≠ y := by
  rintro rfl
  exact irr _ h

private theorem other_neighbor {x : X} (y : X) (hx : ¬ leaf R x) :
    ∃ z, R x z ∧ z ≠ y := by
  by_contra! hn
  exact hx (fun u v hu hv => (hn u hu).trans (hn v hv).symm)

variable (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
  (square : ∀ a b c d, R a c → R a d → R b c → R b d → a = b ∨ c = d)
  (meet : ∀ x y, R x y → ∃ w : X, ∀ u v, R u v →
    u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = w ∨ v = w)

include sym irr square meet

/-- A fourth vertex attached to a triangle can have no other neighbor. -/
private theorem triangle_leaf {x a b c : X}
    (ha : R x a) (hb : R x b) (hc : R x c) (hab : R a b)
    (hca : c ≠ a) (hcb : c ≠ b) : leaf R c := by
  by_contra hn
  obtain ⟨d, hcd, hdx⟩ := other_neighbor x hn
  have hxa := edge_ne irr ha
  have hxb := edge_ne irr hb
  have hxc := edge_ne irr hc
  have had : a ≠ d := fun h =>
    (square x a b c hb hc hab (h.symm ▸ sym _ _ hcd)).elim hxa hcb.symm
  have hbd : b ≠ d := fun h =>
    (square x b a c ha hc (sym _ _ hab) (h.symm ▸ sym _ _ hcd)).elim hxb hca.symm
  obtain ⟨w, hw⟩ := meet _ _ hcd
  have h₁ := hw x a ha hxc hdx.symm hca.symm had
  have h₂ := hw x b hb hxc hdx.symm hcb.symm hbd
  have h₃ := hw a b hab hca.symm had hcb.symm hbd
  rcases h₁ with h | h
  · exact h₃.elim (fun k => hxa (h.trans k.symm)) (fun k => hxb (h.trans k.symm))
  · exact h₂.elim (fun k => hxa (k.trans h.symm))
      (fun k => edge_ne irr hab (h.trans k.symm))

/-- Removing all leaves in one step leaves degree at most two. -/
private theorem no_three_neighbors {x a b c : X}
    (ha : R x a) (hb : R x b) (hc : R x c)
    (na : ¬ leaf R a) (nb : ¬ leaf R b) (nc : ¬ leaf R c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have rab : ¬ R a b := fun h =>
    nc (triangle_leaf sym irr square meet ha hb hc h ac.symm bc.symm)
  have rac : ¬ R a c := fun h =>
    nb (triangle_leaf sym irr square meet ha hc hb h ab.symm bc)
  have rbc : ¬ R b c := fun h =>
    na (triangle_leaf sym irr square meet hb hc ha h ab ac)
  obtain ⟨u, hbu, hux⟩ := other_neighbor x nb
  obtain ⟨v, hcv, hvx⟩ := other_neighbor x nc
  have hua : u ≠ a := fun h => rab (h ▸ sym _ _ hbu)
  have hva : v ≠ a := fun h => rac (h ▸ sym _ _ hcv)
  have huc : u ≠ c := fun h => rbc (h ▸ hbu)
  have hbv : b ≠ v := fun h => rbc (h.symm ▸ sym _ _ hcv)
  have huv : u ≠ v := fun h =>
    (square b c x v (sym _ _ hb) (h ▸ hbu) (sym _ _ hc) hcv).elim bc hvx.symm
  obtain ⟨w, hw⟩ := meet _ _ ha
  have h₁ := hw b u hbu (edge_ne irr hb).symm ab.symm hux hua
  have h₂ := hw c v hcv (edge_ne irr hc).symm ac.symm hvx hva
  rcases h₁ with h | h
  · exact h₂.elim (fun k => bc (h.trans k.symm)) (fun k => hbv (h.trans k.symm))
  · exact h₂.elim (fun k => huc (h.trans k.symm)) (fun k => huv (h.trans k.symm))

end

variable {X : Type} [DecidableEq X]

/-- In a graph of maximum degree two, counting incidences gives Hall's
condition for assigning each edge to a distinct endpoint. -/
private theorem orient_small (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (bound : ∀ x a b c, R x a → R x b → R x c → a ≠ b → a ≠ c → b ≠ c → False) :
    ∃ M : X → X → Prop, (∀ x y, M x y → R x y) ∧
      (∀ x y, R x y → M x y ∨ M y x) ∧ (∀ x y w, M x y → M x w → y = w) := by
  let E := {e : Finset X // ∃ x y, R x y ∧ e = {x, y}}
  let P : E → Finset X := Subtype.val
  have size (e : E) : #(P e) = 2 := by
    obtain ⟨x, y, hxy, h⟩ := e.property
    change e.val.card = 2
    rw [h]
    exact card_pair (edge_ne irr hxy)
  have incident (x : X) (e : E) (hx : x ∈ P e) :
      ∃ y, R x y ∧ P e = {x, y} := by
    obtain ⟨u, v, huv, h⟩ := e.property
    change P e = {u, v} at h
    rw [h] at hx ⊢
    rcases mem_insert.mp hx with rfl | h'
    · exact ⟨v, huv, rfl⟩
    obtain rfl := mem_singleton.mp h'
    exact ⟨u, sym _ _ huv, by ext t; simp [or_comm]⟩
  have count (I : Finset E) (x : X) : #(I.filter fun e => x ∈ P e) ≤ 2 := by
    by_contra! h
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp h
    obtain ⟨a, ha, ea⟩ := incident x i (mem_filter.mp hi).2
    obtain ⟨b, hb, eb⟩ := incident x j (mem_filter.mp hj).2
    obtain ⟨c, hc, ec⟩ := incident x k (mem_filter.mp hk).2
    apply bound x a b c ha hb hc
    · exact fun h => hij (Subtype.ext (ea.trans (h.symm ▸ eb.symm)))
    · exact fun h => hik (Subtype.ext (ea.trans (h.symm ▸ ec.symm)))
    · exact fun h => hjk (Subtype.ext (eb.trans (h.symm ▸ ec.symm)))
  have hall (I : Finset E) : #I ≤ #(I.biUnion P) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 by decide)
    calc
      2 * #I = ∑ _e ∈ I, (2 : ℕ) := by simp [Nat.mul_comm]
      _ = ∑ e ∈ I, ∑ x ∈ I.biUnion P, if x ∈ P e then (1 : ℕ) else 0 := by
        refine sum_congr rfl fun e he => ?_
        rw [← card_filter]
        have eq : (I.biUnion P).filter (· ∈ P e) = P e := by
          ext x
          exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨e, he, h⟩, h⟩⟩
        rw [eq, size]
      _ ≤ ∑ _x ∈ I.biUnion P, (2 : ℕ) := by
        rw [sum_comm]
        refine sum_le_sum fun x _ => ?_
        rw [← card_filter]
        exact count I x
      _ = 2 * #(I.biUnion P) := by simp [Nat.mul_comm]
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  let M (x y : X) : Prop := R x y ∧ ∃ e : E, P e = {x, y} ∧ f e = x
  refine ⟨M, fun _ _ h => h.1, ?_, ?_⟩
  · intro x y hxy
    let e : E := ⟨{x, y}, x, y, hxy, rfl⟩
    have h : f e = x ∨ f e = y := by simpa [P, e] using hf e
    rcases h with h | h
    · exact Or.inl ⟨hxy, e, rfl, h⟩
    · exact Or.inr ⟨sym _ _ hxy, e, by ext t; simp [P, e, or_comm], h⟩
  · rintro x y w ⟨hy, e, he, h⟩ ⟨_, d, hd, k⟩
    have hpair : ({x, y} : Finset X) = {x, w} :=
      he.symm.trans ((congrArg P (inj (h.trans k.symm))).trans hd)
    have hy' : y ∈ ({x, w} : Finset X) := hpair ▸ (by simp : y ∈ ({x, y} : Finset X))
    exact mem_singleton.mp ((mem_insert.mp hy').resolve_left (edge_ne irr hy).symm)

/-- Every edge is assigned to at least one endpoint, with at most one assignment
per point. An isolated edge can be assigned to both its endpoints. -/
theorem orient (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (square : ∀ a b c d, R a c → R a d → R b c → R b d → a = b ∨ c = d)
    (meet : ∀ x y, R x y → ∃ w : X, ∀ u v, R u v →
      u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = w ∨ v = w) :
    ∃ M : X → X → Prop, (∀ x y, M x y → R x y) ∧
      (∀ x y, R x y → M x y ∨ M y x) ∧ (∀ x y w, M x y → M x w → y = w) := by
  let S (x y : X) : Prop := R x y ∧ ¬ leaf R x ∧ ¬ leaf R y
  have ss : ∀ x y, S x y → S y x := fun x y h => ⟨sym x y h.1, h.2.2, h.2.1⟩
  have si : ∀ x, ¬ S x x := fun x h => irr x h.1
  obtain ⟨M, _, cover, uniq⟩ := orient_small S ss si fun _ _ _ _ ha hb hc =>
    no_three_neighbors sym irr square meet ha.1 hb.1 hc.1 ha.2.2 hb.2.2 hc.2.2
  refine ⟨fun x y => R x y ∧ (leaf R x ∨ M x y), fun _ _ h => h.1, ?_, ?_⟩
  · intro x y h
    by_cases hx : leaf R x
    · exact Or.inl ⟨h, Or.inl hx⟩
    by_cases hy : leaf R y
    · exact Or.inr ⟨sym _ _ h, Or.inl hy⟩
    exact (cover x y ⟨h, hx, hy⟩).imp
      (fun k => ⟨h, Or.inr k⟩) (fun k => ⟨sym _ _ h, Or.inr k⟩)
  · rintro x y w ⟨hxy, l⟩ ⟨hxw, r⟩
    by_cases hx : leaf R x
    · exact hx y w hxy hxw
    exact uniq x y w (l.resolve_left hx) (r.resolve_left hx)

end PairBall

namespace PairBall

open scoped Classical

/-- When every edge meets `xy`, assign `xy` to `y`. Outside vertices take
their edge to `y` first, leaving at most one common neighbor for `x`. -/
theorem orient_pinned {X : Type} (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (square : ∀ a b c d, R a c → R a d → R b c → R b d → a = b ∨ c = d)
    (x y : X) (edge : R x y)
    (hub : ∀ u v, R u v → x = u ∨ x = v ∨ y = u ∨ y = v) :
    ∃ M : X → X → Prop, (∀ u v, M u v → R u v) ∧
      (∀ u v, R u v → M u v ∨ M v u) ∧
      (∀ u v w, M u v → M u w → v = w) ∧ ¬ M x y := by
  have xy : x ≠ y := fun h => irr y (h ▸ edge)
  let target (u : X) := if R y u then y else x
  let M (u v : X) := R u v ∧ if u = x then R y v else v = target u
  have fromX (v : X) (h : R x v) : M x v ∨ M v x := by
    by_cases hy : R y v
    · exact Or.inl ⟨h, by simp [hy]⟩
    have vx : v ≠ x := fun e => irr x (e ▸ h)
    exact Or.inr ⟨sym _ _ h, by simp [vx, target, hy]⟩
  have fromY (v : X) (h : R y v) : M y v ∨ M v y := by
    by_cases vx : v = x
    · exact Or.inl ⟨h, by simp [vx, xy.symm, target, irr y]⟩
    exact Or.inr ⟨sym _ _ h, by simp [vx, target, h]⟩
  refine ⟨M, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · intro u v h
    rcases hub u v h with rfl | rfl | rfl | rfl
    · exact fromX _ h
    · exact (fromX _ (sym _ _ h)).symm
    · exact fromY _ h
    · exact (fromY _ (sym _ _ h)).symm
  · intro u v w hv hw
    by_cases hu : u = x
    · subst u
      exact (square x y v w hv.1 hw.1 (by simpa using hv.2) (by simpa using hw.2)).resolve_left xy
    have ev : v = target u := by simpa [hu] using hv.2
    have ew : w = target u := by simpa [hu] using hw.2
    exact ev.trans ew.symm
  · intro h
    exact irr y (by simpa using h.2)

end PairBall
