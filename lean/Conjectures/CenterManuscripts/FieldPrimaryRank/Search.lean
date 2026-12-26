import Mathlib

namespace PRank

variable {α : Type*} [Primcodable α]

private lemma powP : Primrec₂ (fun x y : ℕ => x^y) := by
  let step (x : ℕ) (t : ℕ × ℕ) := t.2 * x
  have hs : Primrec₂ step :=
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact (Primrec.nat_rec (Primrec.const 1) hs).of_eq fun x y => by
    induction y <;> simp_all [step,pow_succ]

private def level (u : ℕ) := u.unpair.2 + 2
private lemma pLevel : Primrec level :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 2)

variable (lo ord : α × ℕ →. ℕ)

private def test (x : α) (u : ℕ) : Part Bool :=
  (lo (x,u.unpair.1)).bind fun a =>
    (ord (x,level u)).map fun y => decide (y < level u ^ (a+1))

private def rank (x : α) : Part ℕ :=
  (Nat.rfind (test lo ord x)).bind fun u => lo (x,u.unpair.1)

private lemma rankP (hl : Partrec lo) (ho : Partrec ord) : Partrec (rank lo ord) := by
  open Primrec in
    have ha : Partrec (fun t : α × ℕ => lo (t.1,t.2.unpair.1)) :=
      hl.comp (pair fst (fst.comp (unpair.comp snd))).to_comp
    have hb : Partrec (fun t : (α × ℕ) × ℕ => ord (t.1.1,level t.1.2)) :=
      ho.comp (pair (fst.comp fst) (pLevel.comp (snd.comp fst))).to_comp
    have hc : Primrec (fun t : ((α × ℕ) × ℕ) × ℕ =>
        decide (t.2 < level t.1.1.2 ^ (t.1.2+1))) :=
      (nat_lt.comp snd (powP.comp (pLevel.comp (snd.comp (fst.comp fst)))
        (succ.comp (snd.comp fst)))).decide
    have ht : Partrec₂ (test lo ord) := ha.bind (hb.map hc.to_comp.to₂).to₂
    exact (Partrec.rfind ht).bind ha.to₂

/-- Enumerate pairs of stages and levels, halting when the order excludes
    even the next rank above the current lower bound. -/
theorem search (hl : Partrec lo) (ho : Partrec ord) :
    ∃ f : α →. ℕ, Partrec f ∧ ∀ (x : α) (r : ℕ),
      (∃ a : ℕ → ℕ, Monotone a ∧ (∀ t, a t ∈ lo (x,t) ∧ a t ≤ r) ∧
        ∃ N, ∀ t ≥ N, a t = r) →
      (∀ m, 2 ≤ m → ∃ y ∈ ord (x,m), m^r ≤ y) →
      (∃ m, 2 ≤ m ∧ ∃ y ∈ ord (x,m), y < m^(r+1)) → r ∈ f x := by
  refine ⟨rank lo ord,rankP lo ord hl ho,?_⟩
  rintro x r ⟨a,_,ha,N,hN⟩ hge ⟨m,hm,y,hy,hlt⟩
  have all (u : ℕ) : (test lo ord x u).Dom := by
    obtain ⟨z,hz,_⟩ := hge (level u) (by unfold level;omega)
    exact Part.dom_iff_mem.mpr ⟨_,Part.mem_bind_iff.mpr
      ⟨_,(ha u.unpair.1).1,Part.mem_map _ hz⟩⟩
  have h : (Nat.rfind (test lo ord x)).Dom := by
    refine Nat.rfind_dom.mpr ⟨Nat.pair N (m-2),?_,fun {u} _ => all u⟩
    simp only [test,level,Nat.unpair_pair,Nat.sub_add_cancel hm]
    refine Part.mem_bind_iff.mpr ⟨a N,(ha N).1,(Part.mem_map_iff _).mpr ⟨y,hy,?_⟩⟩
    simpa [hN N le_rfl]
  let u := (Nat.rfind (test lo ord x)).get h
  have hu : u ∈ Nat.rfind (test lo ord x) := Part.get_mem h
  obtain ⟨b,hb,hc⟩ := Part.mem_bind_iff.mp (Nat.rfind_spec hu)
  obtain ⟨z,hz,hh⟩ := (Part.mem_map_iff _).mp hc
  have h2 : 2 ≤ level u := by unfold level;omega
  obtain ⟨w,hw,hge'⟩ := hge (level u) h2
  have he : b = r := by
    have h1 := (Part.mem_unique hb (ha u.unpair.1).1).le.trans (ha _).2
    have hlt' : z < level u ^ (b+1) := of_decide_eq_true hh
    rw [Part.mem_unique hw hz] at hge'
    apply h1.antisymm
    by_contra! h
    exact hlt'.not_ge ((Nat.pow_le_pow_right (by omega) h).trans hge')
  exact Part.mem_bind_iff.mpr ⟨u,hu,he ▸ hb⟩

end PRank
