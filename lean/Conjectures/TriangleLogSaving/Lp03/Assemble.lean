import Conjectures.TriangleLogSaving.Lp03.Wiring

open Finset
open Finset
namespace BandProof

def measure (d : ℕ) (X : Finset ℕ) : ℤ :=
  ((rows X).filter (fun x => d ∣ x)).card

def edgeSum (sg : Atom → Bool) (I : Finset Atom) (h : Fin 4) : ℤ :=
  ∑ a ∈ I, spin (sg a) * ports a h

def massSum (sg : Atom → Bool) (I : Finset Atom) : ℤ :=
  ∑ a ∈ I, spin (sg a) * mass a

theorem foldPackets {p : Fin 4 → ℕ} {S T : Atom → Finset ℕ}
    (hp : ∀ a, packet p a (S a) (T a))
    (hs : ∀ a b, a ≠ b → Disjoint (S a ∪ T a) (S b ∪ T b))
    (sg : Atom → Bool) (I : Finset Atom) :
    ∃ X Y : Finset ℕ, X ⊆ A ∧ Y ⊆ A ∧ Disjoint X Y ∧
      X ∪ Y = I.biUnion (fun a => S a ∪ T a) ∧
      (2 * ((G X : ℤ) - G Y) + ∑ h, edgeSum sg I h = massSum sg I) ∧
      ∀ d ∈ Icc 1 D, measure d X - measure d Y =
        ∑ h, if d = p h then edgeSum sg I h else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨∅,∅,empty_subset _,empty_subset _,disjoint_empty_left _,?_,?_,?_⟩
    · simp
    · simp [edgeSum,massSum]
    · simp [edgeSum]
  | @insert a I hni ih =>
    obtain ⟨X,Y,hX,hY,dxy,hxy,hg,hm⟩ := ih
    obtain ⟨ha,hb,hab,gg,mm⟩ := hp a
    have far : Disjoint (S a ∪ T a) (X ∪ Y) := by
      rw [hxy]
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨b,hbi,hb'⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (hs a b (by rintro rfl; contradiction)) hx hb'
    have one : ∃ U V : Finset ℕ, U ⊆ A ∧ V ⊆ A ∧ U ∪ V = S a ∪ T a ∧
        Disjoint U V ∧ 2 * ((G U : ℤ) - G V) + (∑ h, spin (sg a) * ports a h) =
          spin (sg a) * mass a ∧
        ∀ d ∈ Icc 1 D, measure d U - measure d V =
          ∑ h, if d = p h then spin (sg a) * ports a h else 0 := by
      cases e : sg a
      · refine ⟨T a,S a,hb,ha,union_comm _ _,hab.symm,?_,?_⟩
        · simp only [spin,Bool.false_eq_true,↓reduceIte,neg_one_mul,sum_neg_distrib]
          omega
        · intro d hd
          have h := mm d hd
          rw [show measure d (T a) - measure d (S a) = -(measure d (S a) - measure d (T a))
            from (neg_sub _ _).symm]
          unfold measure
          rw [h,← sum_neg_distrib]
          apply sum_congr rfl
          intro i _
          split_ifs <;> simp [spin]
      · refine ⟨S a,T a,ha,hb,rfl,hab,?_,?_⟩
        · simpa [spin] using gg
        · simpa [spin,measure] using mm
    obtain ⟨U,V,hu,hv,he,hd,g,m⟩ := one
    rw [← he] at far
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at far
    refine ⟨U ∪ X,V ∪ Y,union_subset hu hX,union_subset hv hY,?_,?_,?_,?_⟩
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hd,far.1.2⟩,far.2.1.symm,dxy⟩
    · rw [biUnion_insert,← he,← hxy]
      ac_rfl
    · have hu' : G (U ∪ X) = G U + G X := rowAdd hu hX far.1.1 Nat.Prime
      have hv' : G (V ∪ Y) = G V + G Y := rowAdd hv hY far.2.2 Nat.Prime
      rw [hu',hv',Nat.cast_add,Nat.cast_add]
      have eq : (∑ h, edgeSum sg (insert a I) h) =
          (∑ h, spin (sg a) * ports a h) + ∑ h, edgeSum sg I h := by
        simp only [edgeSum,sum_insert hni,sum_add_distrib]
      rw [eq, massSum, sum_insert hni]
      unfold massSum at hg
      omega
    · intro d hid
      have addU : measure d (U ∪ X) = measure d U + measure d X := by
        unfold measure
        rw [rowAdd hu hX far.1.1, Nat.cast_add]
      have addV : measure d (V ∪ Y) = measure d V + measure d Y := by
        unfold measure
        rw [rowAdd hv hY far.2.2, Nat.cast_add]
      rw [addU,addV,add_sub_add_comm,m d hid,hm d hid,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp [edgeSum,hni]
end BandProof
open Finset

namespace BandProof
abbrev inA (a : Atom) : Fin 24 := Fin.castLE (by decide) a
abbrev tailR (i : Fin 6) : Fin 24 := Fin.natAdd 18 i

theorem assembleCode
    (cert : ∃ (p : Fin 4 → ℕ) (S T : Fin 24 → Finset ℕ),
      (∀ a : Atom, packet p a (S (inA a)) (T (inA a))) ∧
      (∀ i : Fin 6, CardPair (S (tailR i)) (T (tailR i)) ∧ Disjoint (S (tailR i)) (T (tailR i))) ∧
      (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j)) ∧
      (∑ a : Atom, (S (inA a) ∪ T (inA a)).card) ≤ 1900 ∧
      (∑ a : Atom, ((S (inA a) ∪ T (inA a)) ∩ Z).card) = 12) :
    let word := fun (r : ℕ) (Q : Fin r → Finset ℕ) (u : Finset (Fin r)) =>
      (univ.biUnion Q).filter fun j => Odd (u.filter fun i => j ∈ Q i).card
    let split := fun (U : Finset ℕ) (d : ℕ) =>
      ∃ X Y : Finset ℕ, Disjoint X Y ∧ X ∪ Y = U ∧ same X Y ∧ G X = G Y + d
    ∃ (Q : Fin 8 → Finset ℕ) (R : Fin 6 → Finset ℕ),
      let V := univ.biUnion Q
      V ⊆ A ∧ V.card ≤ 1900 ∧ (V ∩ Z).card = 12 ∧
      (∀ u : Finset (Fin 8), u ≠ ∅ → split (word 8 Q u) 1 ∨ split (word 8 Q u) 2) ∧
      (∀ i, R i ⊆ A ∧ Disjoint (R i) V ∧ split (R i) 1) ∧
      ∀ i j, i ≠ j → Disjoint (R i) (R j) := by
  classical
  intro word split
  obtain ⟨p,S,T,hp,hr,hd,hc,hz⟩ := cert
  let B := fun a : Atom => S (inA a) ∪ T (inA a)
  let Q := mkQ B wiring
  let R := fun i : Fin 6 => S (tailR i) ∪ T (tailR i)
  have sep (a b : Atom) (hne : a ≠ b) : Disjoint (B a) (B b) := by
    apply hd
    intro e
    exact hne (Fin.ext (congrArg (@Fin.val 24) e))
  have ha (a : Atom) : B a ⊆ A := union_subset (hp a).1 (hp a).2.1
  obtain ⟨eq,h₁,h₂,h₃,hw⟩ := xorCover A Z B wiring sep ha hc hz wiring_covers
  refine ⟨Q,R,h₁,h₂,h₃,?_,?_,?_⟩
  · intro u hu
    let I := univ.filter (active wiring u)
    have ww : word 8 Q u = I.biUnion B := hw u
    obtain ⟨X,Y,_,_,dxy,ex,eg,em⟩ := foldPackets (S := fun a => S (inA a))
      (T := fun a => T (inA a)) hp sep (polarity u) I
    have e : X ∪ Y = word 8 Q u := ex.trans ww.symm
    obtain ⟨h0,h12⟩ := wiring_balance u hu
    have zero (h : Fin 4) : edgeSum (polarity u) I h = 0 := h0 h
    have sg : same X Y := by
      intro d hd'
      have v := em d hd'
      simp only [zero,ite_self,sum_const_zero] at v
      exact Int.ofNat_inj.mp (sub_eq_zero.mp v)
    simp only [zero,sum_const_zero,add_zero] at eg
    have hm : massSum (polarity u) I = 2 ∨ massSum (polarity u) I = 4 := h12
    rcases hm with hm | hm
    · exact Or.inl ⟨X,Y,dxy,e,sg,by omega⟩
    · exact Or.inr ⟨X,Y,dxy,e,sg,by omega⟩
  · intro i
    obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := hr i
    refine ⟨union_subset h1 h2,?_,S (tailR i),T (tailR i),h5,rfl,h3,h4⟩
    change Disjoint (R i) (univ.biUnion (mkQ B wiring))
    rw [eq]
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,_,ha'⟩ := mem_biUnion.mp hy
    have hn : tailR i ≠ inA a := by
      intro e
      have v := congrArg Fin.val e
      change 18 + i.val = a.val at v
      omega
    exact disjoint_left.mp (hd _ _ hn) hx ha'
  · intro i j ne
    apply hd
    intro e
    have v := congrArg Fin.val e
    change 18 + i.val = 18 + j.val at v
    exact ne (Fin.ext (Nat.add_left_cancel v))
end BandProof
