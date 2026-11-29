import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

For every finite set `T` of grid points there is a subset `S ⊆ T` with no three
distinct collinear points and `#T ≤ #S + #(collinear triples of T in
lexicographic order)`.

Method (greedy deletion, an injection into the triples) -- adapted from the
accepted proof of `L-no-three-in-line-cut-3141d69cdb8abf1aab82f954`
(`/home/Saladday/goldbach-swarm/proofs/.../w378-1795923341.lean`).  Build `S`
by `Finset` induction on `T`: a new point `a` is kept unless it is collinear
with two distinct kept points, in which case it is dropped.  The invariant is
that `S ⊆ T`, that `S` has no three distinct collinear points, and that every
`p ∈ T \ S` is collinear with two distinct points of `S`.  Sorting such a
witness triple lexicographically (`sort3`) gives an element of the set of
lexicographically ordered collinear triples of `T`, and the map is injective
because the sorted triple determines its unique point outside `S`, namely `p`.
Hence `#(T \ S) ≤ #(triples T)` and `#T = #S + #(T \ S)`.
No estimate is used: the statement is a pure counting fact.

The only difference with the source lemma is the shape of the triple set:
here it is `T ×ˢ (T ×ˢ T)` instead of `(T ×ˢ T) ×ˢ T`; the bijection `sw`
transports the counting bound.
-/

namespace Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux

abbrev Pt := ℕ × ℕ
abbrev P3 := (Pt × Pt) × Pt

def lexLt (a b : Pt) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

instance instDecLexLt (a b : Pt) : Decidable (lexLt a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

def det (a b c : Pt) : ℤ :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) -
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

def coll (a b c : Pt) : Prop :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

lemma coll_iff (a b c : Pt) : coll a b c ↔ det a b c = 0 := by
  unfold coll det; constructor <;> intro h <;> linarith

def NTL (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ coll a b c

def triples (T : Finset Pt) : Finset P3 :=
  {x ∈ (T ×ˢ T) ×ˢ T |
    (x.1.1.1 < x.1.2.1 ∨ x.1.1.1 = x.1.2.1 ∧ x.1.1.2 < x.1.2.2) ∧
    (x.1.2.1 < x.2.1 ∨ x.1.2.1 = x.2.1 ∧ x.1.2.2 < x.2.2) ∧
    ((x.1.2.1 : ℤ) - (x.1.1.1 : ℤ)) * ((x.2.2 : ℤ) - (x.1.1.2 : ℤ)) =
      ((x.1.2.2 : ℤ) - (x.1.1.2 : ℤ)) * ((x.2.1 : ℤ) - (x.1.1.1 : ℤ))}

/-- The triple set in the right-nested shape used by the statement. -/
def triplesR (T : Finset Pt) : Finset (Pt × (Pt × Pt)) :=
  {x ∈ T ×ˢ (T ×ˢ T) |
    (x.1.1 < x.2.1.1 ∨ x.1.1 = x.2.1.1 ∧ x.1.2 < x.2.1.2) ∧
    (x.2.1.1 < x.2.2.1 ∨ x.2.1.1 = x.2.2.1 ∧ x.2.1.2 < x.2.2.2) ∧
    ((x.2.1.1 : ℤ) - (x.1.1 : ℤ)) * ((x.2.2.2 : ℤ) - (x.1.2 : ℤ)) =
      ((x.2.1.2 : ℤ) - (x.1.2 : ℤ)) * ((x.2.2.1 : ℤ) - (x.1.1 : ℤ))}

def sw (t : P3) : Pt × (Pt × Pt) := (t.1.1, (t.1.2, t.2))

lemma sw_injective : Function.Injective sw := by
  intro a b h
  rcases a with ⟨⟨a1, a2⟩, a3⟩
  rcases b with ⟨⟨b1, b2⟩, b3⟩
  simp only [sw, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩
  subst h1; subst h2; subst h3; rfl

lemma triplesR_eq (T : Finset Pt) : triplesR T = (triples T).image sw := by
  ext x
  rcases x with ⟨a, b, c⟩
  simp only [triplesR, triples, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    sw, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, h1, h2, h3⟩
    exact ⟨((a, b), c), ⟨⟨⟨ha, hb⟩, hc⟩, h1, h2, h3⟩, ⟨rfl, rfl, rfl⟩⟩
  · rintro ⟨t, ht, hsw⟩
    rcases t with ⟨⟨p, q⟩, r⟩
    rcases hsw with ⟨rfl, rfl, rfl⟩
    rcases ht with ⟨⟨⟨hp, hq⟩, hr⟩, h1, h2, h3⟩
    exact ⟨⟨hp, hq, hr⟩, h1, h2, h3⟩

lemma lexLt_total (a b : Pt) (h : a ≠ b) : lexLt a b ∨ lexLt b a := by
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exfalso; apply h; ext <;> [exact h1; exact h2]
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

lemma lexLt_of_not (a b : Pt) (h : ¬ lexLt a b) (hne : a ≠ b) : lexLt b a :=
  (lexLt_total a b hne).resolve_left h

def sort3 (p q r : Pt) : P3 :=
  if lexLt p q then
    if lexLt q r then ((p, q), r)
    else if lexLt p r then ((p, r), q)
    else ((r, p), q)
  else
    if lexLt p r then ((q, p), r)
    else if lexLt q r then ((q, r), p)
    else ((r, q), p)

lemma sort3_ord (p q r : Pt) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    lexLt (sort3 p q r).1.1 (sort3 p q r).1.2 ∧
      lexLt (sort3 p q r).1.2 (sort3 p q r).2 := by
  unfold sort3
  by_cases h1 : lexLt p q
  · by_cases h2 : lexLt q r
    · rw [if_pos h1, if_pos h2]; exact ⟨h1, h2⟩
    · by_cases h3 : lexLt p r
      · rw [if_pos h1, if_neg h2, if_pos h3]
        exact ⟨h3, (lexLt_total q r hqr).resolve_left h2⟩
      · rw [if_pos h1, if_neg h2, if_neg h3]
        exact ⟨(lexLt_total p r hpr).resolve_left h3, h1⟩
  · by_cases h3 : lexLt p r
    · rw [if_neg h1, if_pos h3]; exact ⟨lexLt_of_not p q h1 hpq, h3⟩
    · by_cases h2 : lexLt q r
      · rw [if_neg h1, if_neg h3, if_pos h2]
        exact ⟨h2, (lexLt_total p r hpr).resolve_left h3⟩
      · rw [if_neg h1, if_neg h3, if_neg h2]
        exact ⟨(lexLt_total q r hqr).resolve_left h2, lexLt_of_not p q h1 hpq⟩

lemma det_swap23 (a b c : Pt) : det a c b = -det a b c := by unfold det; ring
lemma det_swap12 (a b c : Pt) : det b a c = -det a b c := by unfold det; ring
lemma det_cyc (a b c : Pt) : det b c a = det a b c := by unfold det; ring

lemma sort3_det (p q r : Pt) (h : det p q r = 0) :
    det (sort3 p q r).1.1 (sort3 p q r).1.2 (sort3 p q r).2 = 0 := by
  unfold sort3
  split_ifs
  · exact h
  · rw [det_swap23, h]; ring
  · rw [det_cyc, det_cyc, h]
  · rw [det_swap12, h]; ring
  · rw [det_cyc, h]
  · rw [det_swap12, det_cyc, h]; ring

lemma sort3_coords (p q r : Pt) :
    (sort3 p q r).1.1 ∈ ({p, q, r} : Finset Pt) ∧
      (sort3 p q r).1.2 ∈ ({p, q, r} : Finset Pt) ∧
      (sort3 p q r).2 ∈ ({p, q, r} : Finset Pt) := by
  unfold sort3; split_ifs <;> simp

lemma mem_sort3 (p q r a b c : Pt) (h : sort3 p q r = ((a, b), c)) :
    p ∈ ({a, b, c} : Finset Pt) ∧ q ∈ ({a, b, c} : Finset Pt) ∧
      r ∈ ({a, b, c} : Finset Pt) := by
  unfold sort3 at h; split_ifs at h <;> simp_all

theorem exists_greedy (T : Finset Pt) :
    ∃ S : Finset Pt, S ⊆ T ∧ NTL S ∧
      ∀ p ∈ T, p ∉ S → ∃ pr : Pt × Pt, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ det p pr.1 pr.2 = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · intro a ha; simp at ha
    · intro p hp; simp at hp
  | @insert a s ha ih =>
    obtain ⟨S, hS, hNTL, hdel⟩ := ih
    by_cases hex : ∃ pr : Pt × Pt, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ det a pr.1 pr.2 = 0
    · refine ⟨S, hS.trans (Finset.subset_insert a s), hNTL, ?_⟩
      intro p hp hpn
      rcases Finset.mem_insert.mp hp with hpa | hps
      · exact hpa ▸ hex
      · exact hdel p hps hpn
    · refine ⟨insert a S, Finset.insert_subset_insert a hS, ?_, ?_⟩
      · intro x hx y hy z hz hxy hxz hyz hcoll
        rcases Finset.mem_insert.mp hx with hxa | hxS
        · refine hex ⟨(y, z), (Finset.mem_insert.mp hy).resolve_left
              (fun h => hxy (hxa.trans h.symm)),
            (Finset.mem_insert.mp hz).resolve_left (fun h => hxz (hxa.trans h.symm)), hyz, ?_⟩
          rw [← hxa]; exact (coll_iff x y z).mp hcoll
        rcases Finset.mem_insert.mp hy with hya | hyS
        · refine hex ⟨(x, z), hxS,
            (Finset.mem_insert.mp hz).resolve_left (fun h => hyz (hya.trans h.symm)), hxz, ?_⟩
          have hd : det x a z = 0 := by rw [← hya]; exact (coll_iff x y z).mp hcoll
          rw [det_swap12]; linarith
        rcases Finset.mem_insert.mp hz with hza | hzS
        · refine hex ⟨(x, y), hxS, hyS, hxy, ?_⟩
          have hd : det x y a = 0 := by rw [← hza]; exact (coll_iff x y z).mp hcoll
          rw [← det_cyc a x y]; exact hd
        exact hNTL x hxS y hyS z hzS hxy hxz hyz hcoll
      · intro p hp hpn
        rcases Finset.mem_insert.mp hp with hpa | hps
        · exact absurd (hpa ▸ Finset.mem_insert_self a S) hpn
        · obtain ⟨pr, h1, h2, h3, h4⟩ := hdel p hps (fun h => hpn (Finset.mem_insert_of_mem h))
          exact ⟨pr, Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3, h4⟩

noncomputable def W (S : Finset Pt) (p : Pt) : Pt × Pt :=
  open Classical in
  if h : ∃ pr : Pt × Pt, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ det p pr.1 pr.2 = 0 then
    Classical.choose h
  else (p, p)

lemma W_spec (S : Finset Pt) (p : Pt)
    (h : ∃ pr : Pt × Pt, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ det p pr.1 pr.2 = 0) :
    (W S p).1 ∈ S ∧ (W S p).2 ∈ S ∧ (W S p).1 ≠ (W S p).2 ∧
      det p (W S p).1 (W S p).2 = 0 := by
  classical
  rw [W, dif_pos h]
  exact Classical.choose_spec h

theorem card_sdiff_le (T S : Finset Pt) (hS : S ⊆ T)
    (hdel : ∀ p ∈ T, p ∉ S → ∃ pr : Pt × Pt, pr.1 ∈ S ∧ pr.2 ∈ S ∧ pr.1 ≠ pr.2 ∧ det p pr.1 pr.2 = 0) :
    (T \ S).card ≤ (triples T).card := by
  classical
  have hspec : ∀ p ∈ T, p ∉ S →
      (W S p).1 ∈ S ∧ (W S p).2 ∈ S ∧ (W S p).1 ≠ (W S p).2 ∧
        det p (W S p).1 (W S p).2 = 0 := fun p hp hpn => W_spec S p (hdel p hp hpn)
  refine Finset.card_le_card_of_injOn (fun p => sort3 p (W S p).1 (W S p).2) ?_ ?_
  · intro p hp
    dsimp only
    have hpT : p ∈ T := (Finset.mem_sdiff.mp hp).1
    have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    obtain ⟨h1, h2, h3, h4⟩ := hspec p hpT hpS
    have hpnq : p ≠ (W S p).1 := fun h => hpS (h ▸ h1)
    have hpnr : p ≠ (W S p).2 := fun h => hpS (h ▸ h2)
    have hord := sort3_ord p (W S p).1 (W S p).2 hpnq hpnr h3
    have hdet := sort3_det p (W S p).1 (W S p).2 h4
    have hcoll : coll (sort3 p (W S p).1 (W S p).2).1.1
        (sort3 p (W S p).1 (W S p).2).1.2 (sort3 p (W S p).1 (W S p).2).2 :=
      (coll_iff _ _ _).mpr hdet
    obtain ⟨hc1, hc2, hc3⟩ := sort3_coords p (W S p).1 (W S p).2
    have hsub : ({p, (W S p).1, (W S p).2} : Finset Pt) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpT
      · exact hS h1
      · exact hS h2
    change sort3 p (W S p).1 (W S p).2 ∈ triples T
    rw [triples, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hsub hc1, hsub hc2⟩, hsub hc3⟩,
      hord.1, hord.2, hcoll⟩
  · intro p hp p' hp' heq
    dsimp only at heq
    have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hp'S : p' ∉ S := (Finset.mem_sdiff.mp hp').2
    obtain ⟨h1, h2, h3, h4⟩ := hspec p (Finset.mem_sdiff.mp hp).1 hpS
    set t : P3 := sort3 p (W S p).1 (W S p).2
    have hkey : ∀ x ∈ ({t.1.1, t.1.2, t.2} : Finset Pt), x ∉ S → x = p := by
      intro x hx hxS
      obtain ⟨hc1, hc2, hc3⟩ := sort3_coords p (W S p).1 (W S p).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hc1 hc2 hc3
      rcases hx with rfl | rfl | rfl
      · rcases hc1 with h | h | h
        · exact h
        · exact absurd (h ▸ h1) hxS
        · exact absurd (h ▸ h2) hxS
      · rcases hc2 with h | h | h
        · exact h
        · exact absurd (h ▸ h1) hxS
        · exact absurd (h ▸ h2) hxS
      · rcases hc3 with h | h | h
        · exact h
        · exact absurd (h ▸ h1) hxS
        · exact absurd (h ▸ h2) hxS
    have hmem : p' ∈ ({t.1.1, t.1.2, t.2} : Finset Pt) :=
      (mem_sort3 p' (W S p').1 (W S p').2 t.1.1 t.1.2 t.2 heq.symm).1
    exact (hkey p' hmem hp'S).symm

end Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux

theorem Conjectures.Cuts.Task08f7ec746fc90b9408518bad :
    ∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) → ∃ x4 ⊆ x2, (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ x2.card ≤ x4.card + {x5 ∈ x2 ×ˢ x2 ×ˢ x2 | (x5.1.1 < x5.2.1.1 ∨ x5.1.1 = x5.2.1.1 ∧ x5.1.2 < x5.2.1.2) ∧ (x5.2.1.1 < x5.2.2.1 ∨ x5.2.1.1 = x5.2.2.1 ∧ x5.2.1.2 < x5.2.2.2) ∧ ((↑x5.2.1.1 : ℤ) - (↑x5.1.1 : ℤ)) * ((↑x5.2.2.2 : ℤ) - (↑x5.1.2 : ℤ)) = ((↑x5.2.1.2 : ℤ) - (↑x5.1.2 : ℤ)) * ((↑x5.2.2.1 : ℤ) - (↑x5.1.1 : ℤ))}.card := by
  intro x1 x2 _
  obtain ⟨S, hS, hNTL, hdel⟩ :=
    Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.exists_greedy x2
  have hle := Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.card_sdiff_le x2 S hS hdel
  have hcard : x2.card = S.card + (x2 \ S).card := by
    have h := Finset.card_sdiff_add_card_eq_card hS
    omega
  refine ⟨S, hS, hNTL, ?_⟩
  have hR : (Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.triplesR x2).card =
      (Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.triples x2).card := by
    rw [Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.triplesR_eq,
      Finset.card_image_of_injective _ Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.sw_injective]
  show x2.card ≤ S.card + (Conjectures.Cuts.Task08f7ec746fc90b9408518bad_aux.triplesR x2).card
  omega
