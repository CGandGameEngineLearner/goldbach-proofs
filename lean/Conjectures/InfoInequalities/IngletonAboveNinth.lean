import Mathlib
import Conjectures.InfoInequalities.IngletonAboveNinth.Cert10

open Finset
noncomputable section

def mult {Ω E : Type} [Fintype Ω] [DecidableEq E] (X : Ω → E) (x : E) : ℕ :=
  (Finset.univ.filter (fun i : Ω => X i = x)).card

lemma mult_comp_cast {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : Ω → α) (g : α → β) (b : β) :
    (∑ a ∈ (Finset.univ.filter (fun a : α => g a = b)), (mult f a : ℝ)) =
      (mult (fun ω : Ω => g (f ω)) b : ℝ) := by
  simp_rw [show ∀ a : α, (mult f a : ℝ) = ∑ ω : Ω, if f ω = a then 1 else 0 by intro a; simp [mult]]
  rw [show (mult (fun ω : Ω => g (f ω)) b : ℝ) = ∑ ω : Ω, if g (f ω) = b then 1 else 0 by simp [mult]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases hg : g (f ω) = b
  · rw [if_pos hg]
    have hf : f ω ∈ Finset.univ.filter (fun a : α => g a = b) := by simp [hg]
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a ha hne; simp [hne.symm]
    · intro hnot; exact (hnot hf).elim
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro a ha
    have hga : g a = b := (Finset.mem_filter.mp ha).2
    have hne : f ω ≠ a := by intro h; exact hg (h.symm ▸ hga)
    simp [hne]

lemma fiber_entropy {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (w : α → ℝ) :
    (∑ x : α, -(w x * Real.log (∑ y ∈ (Finset.univ.filter (fun y : α => f y = f x)), w y))) =
      ∑ j : β, -((∑ y ∈ (Finset.univ.filter (fun y : α => f y = j)), w y) *
        Real.log (∑ y ∈ (Finset.univ.filter (fun y : α => f y = j)), w y)) := by
  let m : β → ℝ := fun j => ∑ y ∈ (Finset.univ.filter (fun y : α => f y = j)), w y
  have h1 : (∑ x : α, -(w x * Real.log (m (f x)))) =
      ∑ j : β, ∑ x ∈ (Finset.univ.filter (fun x : α => f x = j)), -(w x * Real.log (m j)) := by
    rw [(Finset.sum_fiberwise (Finset.univ : Finset α) f (fun x => -(w x * Real.log (m (f x))))).symm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  change (∑ x : α, -(w x * Real.log (m (f x)))) = _
  rw [h1]
  apply Finset.sum_congr rfl
  intro j hj
  let s := Finset.univ.filter (fun x : α => f x = j)
  calc
    ∑ x ∈ s, -(w x * Real.log (m j)) = ∑ x ∈ s, (-(w x)) * Real.log (m j) := by simp
    _ = (∑ x ∈ s, -(w x)) * Real.log (m j) := by rw [Finset.sum_mul]
    _ = -(∑ x ∈ s, w x) * Real.log (m j) := by rw [Finset.sum_neg_distrib]
    _ = -(m j * Real.log (m j)) := by dsimp [m, s]; ring

lemma pushforward_entropy {Ω E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [DecidableEq E]
    (X : Ω → E) :
    (∑ x : E, -(((mult X x : ℝ) / (Fintype.card Ω : ℝ)) *
        Real.log ((mult X x : ℝ) / (Fintype.card Ω : ℝ)))) =
      (∑ i : Ω, (Real.log (Fintype.card Ω : ℝ) - Real.log (mult X (X i) : ℝ))) /
        (Fintype.card Ω : ℝ) := by
  let c : ℝ := (Fintype.card Ω : ℝ)
  change (∑ x : E, -(((mult X x : ℝ) / c) * Real.log ((mult X x : ℝ) / c))) =
      (∑ i : Ω, (Real.log c - Real.log (mult X (X i) : ℝ))) / c
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Ω)).ne'
  have hfib : (∑ i : Ω, (Real.log c - Real.log (mult X (X i) : ℝ))) =
      ∑ x : E, ∑ i ∈ (Finset.univ.filter (fun i : Ω => X i = x)),
        (Real.log c - Real.log (mult X x : ℝ)) := by
    rw [(Finset.sum_fiberwise (Finset.univ : Finset Ω) X
      (fun i => Real.log c - Real.log (mult X (X i) : ℝ))).symm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hfib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  let s := Finset.univ.filter (fun i : Ω => X i = x)
  have hcard : (s.card : ℝ) = (mult X x : ℝ) := rfl
  rw [← hcard]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases hs : s.card = 0
  · have hs0 : (s.card : ℝ) = 0 := by exact_mod_cast hs
    rw [hs0]
    simp
  · have hspos : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hs
    rw [Real.log_div hspos.ne' hc]
    field_simp [hc]
    ring

def Hdesk (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x : Fin n → Fin k,
    -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))

def SgH {Ω E : Type} [Fintype Ω] [DecidableEq E] (X : Ω → E) : ℝ :=
  (∑ i : Ω, (Real.log (Fintype.card Ω : ℝ) - Real.log (mult X (X i) : ℝ))) / (Fintype.card Ω : ℝ)

lemma desk_H_eq {Ω E : Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [DecidableEq E]
    (k : ℕ) (e : Fin k ≃ E) (Y : Ω → Fin 4 → E) (S : Finset (Fin 4)) :
    let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
    let P : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
    Hdesk 4 k P S = SgH (fun ω : Ω => fun i : S => e.symm (Y ω i)) := by
  dsimp only
  let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
  let pr : (Fin 4 → Fin k) → (∀ i : S, Fin k) := fun z i => z i.1
  let P : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
  have hpred : ∀ (z : Fin 4 → Fin k) (j : ∀ i : S, Fin k),
      (∀ (i : Fin 4) (hi : i ∈ S), z i = j ⟨i, hi⟩) ↔ pr z = j := by
    intro z j
    constructor
    · intro h; funext i; exact h i.1 i.2
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  have hfil : ∀ j : (∀ i : S, Fin k),
      (Finset.univ.filter (fun y : Fin 4 → Fin k => ∀ (i : Fin 4) (hi : i ∈ S), y i = j ⟨i, hi⟩)) =
      (Finset.univ.filter (fun y : Fin 4 → Fin k => pr y = j)) := by
    intro j; ext y; simp [hpred]
  have hm : ∀ j : (∀ i : S, Fin k),
      (∑ y ∈ (Finset.univ.filter (fun y : Fin 4 → Fin k => ∀ (i : Fin 4) (hi : i ∈ S), y i = j ⟨i, hi⟩)), P y) =
        (mult (fun ω : Ω => fun i : S => Xfull ω i.1) j : ℝ) / (Fintype.card Ω : ℝ) := by
    intro j
    rw [hfil]
    dsimp [P]
    rw [← Finset.sum_div]
    congr 1
    exact mult_comp_cast Xfull pr j
  have hf := fiber_entropy pr P
  -- rewrite the inner filter predicates in hf to match Hdesk
  have hf' : Hdesk 4 k P S =
      ∑ j : (∀ i : S, Fin k), -((∑ y ∈ (Finset.univ.filter (fun y : Fin 4 → Fin k => ∀ (i : Fin 4) (hi : i ∈ S), y i = j ⟨i, hi⟩)), P y) *
        Real.log (∑ y ∈ (Finset.univ.filter (fun y : Fin 4 → Fin k => ∀ (i : Fin 4) (hi : i ∈ S), y i = j ⟨i, hi⟩)), P y)) := by
    dsimp [Hdesk]
    have hfil' : ∀ x : Fin 4 → Fin k,
        (Finset.univ.filter (fun y : Fin 4 → Fin k => ∀ i ∈ S, y i = x i)) =
        (Finset.univ.filter (fun y : Fin 4 → Fin k => pr y = pr x)) := by
      intro x
      simpa [pr] using hfil (pr x)
    simp_rw [hfil']
    rw [hf]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hfil]
  rw [hf']
  simp_rw [hm]
  exact pushforward_entropy (fun ω : Ω => fun i : S => e.symm (Y ω i.1))

/-! ### Final wiring -/


noncomputable section

def singletonEquiv {G : Type} (i : Fin 4) :
    (∀ _ : ({i} : Finset (Fin 4)), G) ≃ G where
  toFun f := f ⟨i, by simp⟩
  invFun g _ := g
  left_inv f := by
    funext x
    rcases x with ⟨val, prop⟩
    simp only [Finset.mem_singleton] at prop
    subst val
    rfl
  right_inv g := rfl

def pairEquiv {G : Type} (i j : Fin 4) (hij : i ≠ j) :
    (∀ _ : ({i, j} : Finset (Fin 4)), G) ≃ G × G where
  toFun f := (f ⟨i, by simp⟩, f ⟨j, by simp⟩)
  invFun t x := if x.1 = i then t.1 else t.2
  left_inv f := by
    funext x
    rcases x with ⟨val, prop⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at prop
    rcases prop with h | h
    · subst val; simp
    · subst val; simp [hij, hij.symm]
  right_inv t := by simp [hij, hij.symm]

def tripleEquiv {G : Type} (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (∀ _ : ({i, j, l} : Finset (Fin 4)), G) ≃ G × G × G where
  toFun f := (f ⟨i, by simp⟩, f ⟨j, by simp⟩, f ⟨l, by simp⟩)
  invFun t x := if x.1 = i then t.1 else if x.1 = j then t.2.1 else t.2.2
  left_inv f := by
    funext x
    rcases x with ⟨val, prop⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at prop
    rcases prop with h | h | h
    · subst val; simp
    · subst val; simp [hij, hij.symm]
    · subst val; simp [hil.symm, hjl.symm]
  right_inv t := by simp [hij, hij.symm, hil, hil.symm, hjl, hjl.symm]

def quadEquiv {G : Type} :
    (∀ _ : (Finset.univ : Finset (Fin 4)), G) ≃ G × G × G × G where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩, f ⟨2, by simp⟩, f ⟨3, by simp⟩)
  invFun t x := ![t.1, t.2.1, t.2.2.1, t.2.2.2] x.1
  left_inv f := by
    funext x
    rcases x with ⟨val, _⟩
    fin_cases val <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c, d⟩
    rfl


lemma SgH_comp_equiv {Ω E F : Type} [Fintype Ω] [DecidableEq E] [DecidableEq F]
    (X : Ω → E) (e : E ≃ F) : SgH (fun ω => e (X ω)) = SgH X := by
  unfold SgH
  have hm : ∀ ω : Ω, mult (fun ω => e (X ω)) (e (X ω)) = mult X (X ω) := by
    intro ω
    unfold mult
    congr 1
    ext i
    simp [e.injective.eq_iff]
  simp_rw [hm]

lemma SgH_pi_equiv {Ω : Type} [Fintype Ω] {S : Finset (Fin 4)} {E F : Type}
    [DecidableEq E] [DecidableEq F] (e : E ≃ F) (X : Ω → (∀ i : S, E)) :
    SgH (fun ω i => e (X ω i)) = SgH X :=
  SgH_comp_equiv X (Equiv.piCongrRight (fun _ => e))

lemma desk_H_eq_sg {Ω G : Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [DecidableEq G]
    (k : ℕ) (e : Fin k ≃ G) (Y : Ω → Fin 4 → G) (S : Finset (Fin 4))
    {T : Type} [DecidableEq T] (φ : (∀ i : S, G) ≃ T) :
    let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
    let p : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
    Hdesk 4 k p S = SgH (fun ω => φ (fun i : S => Y ω i.1)) := by
  dsimp only
  calc
    Hdesk 4 k (fun z => (mult (fun ω i => e.symm (Y ω i)) z : ℝ) / (Fintype.card Ω : ℝ)) S
        = SgH (fun ω : Ω => fun i : S => e.symm (Y ω i.1)) := desk_H_eq k e Y S
    _ = SgH (fun ω : Ω => fun i : S => Y ω i.1) := by
        simpa using (SgH_pi_equiv e (fun ω : Ω => fun i : S => e.symm (Y ω i.1))).symm
    _ = SgH (fun ω : Ω => φ (fun i : S => Y ω i.1)) := by
        simpa using (SgH_comp_equiv (fun ω : Ω => φ (fun i : S => Y ω i.1)) φ.symm)

lemma Hdesk_empty {Ω G : Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [DecidableEq G]
    (k : ℕ) (e : Fin k ≃ G) (Y : Ω → Fin 4 → G) :
    let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
    let p : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
    Hdesk 4 k p ∅ = 0 := by
  dsimp only [Hdesk]
  have hsum : ∑ x : Fin 4 → Fin k, (mult (fun ω i => e.symm (Y ω i)) x : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
    calc
      (∑ x : Fin 4 → Fin k, (mult (fun ω i => e.symm (Y ω i)) x : ℝ) / (Fintype.card Ω : ℝ))
          = (∑ x : Fin 4 → Fin k, (mult (fun ω i => e.symm (Y ω i)) x : ℝ)) / (Fintype.card Ω : ℝ) := by rw [Finset.sum_div]
      _ = (∑ ω : Ω, (1 : ℝ)) / (Fintype.card Ω : ℝ) := by
            congr 1
            rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) (fun ω i => e.symm (Y ω i)) (fun _ => (1 : ℝ))]
            simp [mult]
      _ = 1 := by simp
  simp [Real.log_one, hsum]

lemma desk_H_eq_sg' {Ω G : Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [DecidableEq G]
    (k : ℕ) (e : Fin k ≃ G) (Y : Ω → Fin 4 → G) (S : Finset (Fin 4))
    {T : Type} [DecidableEq T] (φ : (∀ i : S, G) ≃ T) (F : Ω → T)
    (hF : (fun ω => φ (fun i : S => Y ω i.1)) = F) :
    let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
    let p : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
    Hdesk 4 k p S = SgH F := by
  simpa only [hF] using (desk_H_eq_sg k e Y S φ)

def Idlesk (k : ℕ) (p : (Fin 4 → Fin k) → ℝ) (X Y Z : Finset (Fin 4)) : ℝ :=
  Hdesk 4 k p (X ∪ Z) + Hdesk 4 k p (Y ∪ Z) - Hdesk 4 k p (X ∪ Y ∪ Z) - Hdesk 4 k p Z

def Vdesk (k : ℕ) (p : (Fin 4 → Fin k) → ℝ) : ℝ :=
  Idlesk k p {0} {1} ∅ - Idlesk k p {0} {1} {2} - Idlesk k p {0} {1} {3} - Idlesk k p {2} {3} ∅

def ProbDist (n k : ℕ) (p : (Fin n → Fin k) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def SgV {Ω G : Type} [Fintype Ω] [DecidableEq G] (A B C D : Ω → G) : ℝ :=
  SgH A + SgH B + SgH (fun ω => (C ω, D ω))
  + SgH (fun ω => (A ω, B ω, C ω)) + SgH (fun ω => (A ω, B ω, D ω))
  - SgH (fun ω => (A ω, B ω)) - SgH (fun ω => (A ω, C ω)) - SgH (fun ω => (A ω, D ω))
  - SgH (fun ω => (B ω, C ω)) - SgH (fun ω => (B ω, D ω))

lemma final_wiring {Ω G : Type} [Fintype Ω] [Nonempty Ω] [Fintype G] [DecidableEq G]
    (A B C D : Ω → G)
    (hj : 0 < SgH (fun ω => (A ω, B ω, C ω, D ω)))
    (hv : (1 / 9 : ℝ) < SgV A B C D / SgH (fun ω => (A ω, B ω, C ω, D ω))) :
    ∃ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), ProbDist 4 k p ∧ Hdesk 4 k p Finset.univ < 9 * Vdesk k p := by
  let k := Fintype.card G
  let e : Fin k ≃ G := (Fintype.equivFin G).symm
  let Y : Ω → Fin 4 → G := fun ω => ![A ω, B ω, C ω, D ω]
  let Xfull : Ω → Fin 4 → Fin k := fun ω i => e.symm (Y ω i)
  let p : (Fin 4 → Fin k) → ℝ := fun z => (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ)
  have hdist : ProbDist 4 k p := by
    constructor
    · intro z; positivity
    · dsimp [p]
      calc
        (∑ z : Fin 4 → Fin k, (mult Xfull z : ℝ) / (Fintype.card Ω : ℝ))
            = (∑ z : Fin 4 → Fin k, (mult Xfull z : ℝ)) / (Fintype.card Ω : ℝ) := by rw [Finset.sum_div]
        _ = (∑ ω : Ω, (1 : ℝ)) / (Fintype.card Ω : ℝ) := by
              congr 1
              rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) Xfull (fun _ => (1 : ℝ))]
              simp [mult]
        _ = 1 := by simp
  refine ⟨k, p, hdist, ?_⟩
  have hH : ∀ S : Finset (Fin 4),
      Hdesk 4 k p S = SgH (fun ω : Ω => fun i : S => e.symm (Y ω i.1)) := by
    intro S
    exact desk_H_eq k e Y S
  have h0 : Hdesk 4 k p ({0} : Finset (Fin 4)) = SgH A := by
    rw [desk_H_eq_sg' k e Y ({0} : Finset (Fin 4)) (singletonEquiv (0 : Fin 4)) A]
    funext ω
    rfl
  have h1 : Hdesk 4 k p ({1} : Finset (Fin 4)) = SgH B := by
    rw [desk_H_eq_sg' k e Y ({1} : Finset (Fin 4)) (singletonEquiv (1 : Fin 4)) B]
    funext ω
    rfl
  have h2 : Hdesk 4 k p ({2} : Finset (Fin 4)) = SgH C := by
    rw [desk_H_eq_sg' k e Y ({2} : Finset (Fin 4)) (singletonEquiv (2 : Fin 4)) C]
    funext ω
    rfl
  have h3 : Hdesk 4 k p ({3} : Finset (Fin 4)) = SgH D := by
    rw [desk_H_eq_sg' k e Y ({3} : Finset (Fin 4)) (singletonEquiv (3 : Fin 4)) D]
    funext ω
    rfl
  have he : Hdesk 4 k p (∅ : Finset (Fin 4)) = 0 := Hdesk_empty k e Y
  have h01 : Hdesk 4 k p ({0, 1} : Finset (Fin 4)) = SgH (fun ω => (A ω, B ω)) := by
    rw [desk_H_eq_sg' k e Y ({0, 1} : Finset (Fin 4)) (pairEquiv (0 : Fin 4) 1 (by decide)) (fun ω => (A ω, B ω))]
    funext ω
    rfl
  have h02 : Hdesk 4 k p ({0, 2} : Finset (Fin 4)) = SgH (fun ω => (A ω, C ω)) := by
    rw [desk_H_eq_sg' k e Y ({0, 2} : Finset (Fin 4)) (pairEquiv (0 : Fin 4) 2 (by decide)) (fun ω => (A ω, C ω))]
    funext ω
    rfl
  have h03 : Hdesk 4 k p ({0, 3} : Finset (Fin 4)) = SgH (fun ω => (A ω, D ω)) := by
    rw [desk_H_eq_sg' k e Y ({0, 3} : Finset (Fin 4)) (pairEquiv (0 : Fin 4) 3 (by decide)) (fun ω => (A ω, D ω))]
    funext ω
    rfl
  have h12 : Hdesk 4 k p ({1, 2} : Finset (Fin 4)) = SgH (fun ω => (B ω, C ω)) := by
    rw [desk_H_eq_sg' k e Y ({1, 2} : Finset (Fin 4)) (pairEquiv (1 : Fin 4) 2 (by decide)) (fun ω => (B ω, C ω))]
    funext ω
    rfl
  have h13 : Hdesk 4 k p ({1, 3} : Finset (Fin 4)) = SgH (fun ω => (B ω, D ω)) := by
    rw [desk_H_eq_sg' k e Y ({1, 3} : Finset (Fin 4)) (pairEquiv (1 : Fin 4) 3 (by decide)) (fun ω => (B ω, D ω))]
    funext ω
    rfl
  have h23 : Hdesk 4 k p ({2, 3} : Finset (Fin 4)) = SgH (fun ω => (C ω, D ω)) := by
    rw [desk_H_eq_sg' k e Y ({2, 3} : Finset (Fin 4)) (pairEquiv (2 : Fin 4) 3 (by decide)) (fun ω => (C ω, D ω))]
    funext ω
    rfl
  have h012 : Hdesk 4 k p ({0, 1, 2} : Finset (Fin 4)) = SgH (fun ω => (A ω, B ω, C ω)) := by
    rw [desk_H_eq_sg' k e Y ({0, 1, 2} : Finset (Fin 4)) (tripleEquiv (0 : Fin 4) 1 2 (by decide) (by decide) (by decide)) (fun ω => (A ω, B ω, C ω))]
    funext ω
    rfl
  have h013 : Hdesk 4 k p ({0, 1, 3} : Finset (Fin 4)) = SgH (fun ω => (A ω, B ω, D ω)) := by
    rw [desk_H_eq_sg' k e Y ({0, 1, 3} : Finset (Fin 4)) (tripleEquiv (0 : Fin 4) 1 3 (by decide) (by decide) (by decide)) (fun ω => (A ω, B ω, D ω))]
    funext ω
    rfl
  have hfull : Hdesk 4 k p Finset.univ = SgH (fun ω => (A ω, B ω, C ω, D ω)) := by
    rw [desk_H_eq_sg' k e Y Finset.univ quadEquiv (fun ω => (A ω, B ω, C ω, D ω))]
    funext ω
    rfl
  have hV : Vdesk k p = SgV A B C D := by
    simp only [Vdesk, Idlesk, Finset.union_empty]
    -- explicit union reductions
    have u01 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    have u02 : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
    have u03 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    have u12 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := by decide
    have u13 : ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} := by decide
    have u23 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
    have u012 : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2} := by decide
    have u013 : ({0, 1} : Finset (Fin 4)) ∪ {3} = {0, 1, 3} := by decide
    simp only [u012, u013, u01, u02, u03, u12, u13, u23]
    rw [h0, h1, h2, h3, he, h01, h02, h03, h12, h13, h23, h012, h013]
    unfold SgV
    ring
  rw [hfull, hV]
  have hpos : 0 < SgH (fun ω => (A ω, B ω, C ω, D ω)) := hj
  rw [lt_div_iff₀ hpos] at hv
  linarith

set_option maxHeartbeats 1500000 in
theorem ingleton_above_ninth :
    ∃ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ),
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      Hdesk 4 k p Finset.univ < 9 * Vdesk k p := by
  obtain ⟨m, A, B, C, D, _, hj, hv⟩ := Advance.finite_strong
  have hpos : 0 < SgH (fun ω : Advance.W m × Advance.W m => (A ω, B ω, C ω, D ω)) := by
    simpa only [IngletonScore.joint, IngletonScore.H, IngletonScore.L, IngletonScore.mult, mult, SgH] using hj
  have hVeq : SgV A B C D = IngletonScore.violation A B C D := by
    unfold SgV IngletonScore.violation SgH mult IngletonScore.H IngletonScore.L IngletonScore.mult
    ring
  have hHeq : SgH (fun ω : Advance.W m × Advance.W m => (A ω, B ω, C ω, D ω)) =
      IngletonScore.joint A B C D := by
    rfl
  have hv' : (1 / 9 : ℝ) < SgV A B C D / SgH (fun ω : Advance.W m × Advance.W m => (A ω, B ω, C ω, D ω)) := by
    rw [hVeq, hHeq]
    have hvi : IngletonScore.violation A B C D =
        IngletonScore.mi A B - IngletonScore.cmi A B C - IngletonScore.cmi A B D - IngletonScore.mi C D := by
      unfold IngletonScore.violation IngletonScore.mi IngletonScore.cmi
      ring
    rw [hvi]
    exact lt_trans (by norm_num) hv
  obtain ⟨k, p, hp, hineq⟩ := final_wiring (Ω := Advance.W m × Advance.W m) (G := Advance.W m) A B C D hpos hv'
  exact ⟨k, p, hp.1, hp.2, hineq⟩


theorem Conjectures.InfoInequalities.IngletonAboveNinth : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let I : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) → ℝ :=
      fun k p X Y Z => H 4 k p (X ∪ Z) + H 4 k p (Y ∪ Z) - H 4 k p (X ∪ Y ∪ Z) - H 4 k p Z
    let V : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → ℝ :=
      fun k p => I k p {0} {1} ∅ - I k p {0} {1} {2} - I k p {0} {1} {3} - I k p {2} {3} ∅
    ∃ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), Dist 4 k p ∧ H 4 k p Finset.univ < 9 * V k p) := by
  simpa only [Hdesk, Idlesk, Vdesk, ProbDist, and_assoc] using ingleton_above_ninth
