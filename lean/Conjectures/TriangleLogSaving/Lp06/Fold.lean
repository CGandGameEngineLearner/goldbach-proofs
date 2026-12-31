import Conjectures.TriangleLogSaving.Lp06.Encoding
import Conjectures.TriangleLogSaving.Lp06.Add
import Conjectures.TriangleLogSaving.Lp06.Signals
open Finset
namespace BandProof

def measure (d : ℕ) (X : Finset ℕ) : ℤ :=
  ((rows X).filter (fun x => d ∣ x)).card

def edgeSum (sg : Atom → Bool) (I : Finset Atom) (h : Fin 4) : ℤ :=
  ∑ a ∈ I, spin (sg a) * ports a h

def massSum (sg : Atom → Bool) (I : Finset Atom) : ℤ :=
  ∑ a ∈ I, spin (sg a) * mass a

set_option maxHeartbeats 900000 in
theorem foldPackets {p : Fin 4 → ℕ} {S T : Atom → Finset ℕ}
    (hp : ∀ a, packet p a (S a) (T a))
    (hs : ∀ a b, a ≠ b → Disjoint (S a ∪ T a) (S b ∪ T b))
    (hj : ∀ a, score (S a) - score (T a) = 10 * ((G (S a) : ℤ) - G (T a)) +
      ∑ h, weight (p h) * ports a h)
    (sg : Atom → Bool) (I : Finset Atom) :
    ∃ X Y : Finset ℕ, X ⊆ A ∧ Y ⊆ A ∧ Disjoint X Y ∧
      X ∪ Y = I.biUnion (fun a => S a ∪ T a) ∧
      (2 * ((G X : ℤ) - G Y) + ∑ h, edgeSum sg I h = massSum sg I) ∧
      G X ≤ (∑ a ∈ I, max (G (S a)) (G (T a))) ∧
      G Y ≤ (∑ a ∈ I, max (G (S a)) (G (T a))) ∧
      |score X| ≤ (∑ a ∈ I, max |score (S a)| |score (T a)|) ∧
      |score Y| ≤ (∑ a ∈ I, max |score (S a)| |score (T a)|) ∧
      score X - score Y = 10 * ((G X : ℤ) - G Y) + (∑ h, weight (p h) * edgeSum sg I h) ∧
      ∀ d ∈ Icc 1 D, measure d X - measure d Y =
        ∑ h, if d = p h then edgeSum sg I h else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨∅,∅,empty_subset _,empty_subset _,disjoint_empty_left _,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp
    · simp [edgeSum,massSum]
    · simp [G,rows]
    · simp [G,rows]
    · simp [score,rough,G,rows]
    · simp [score,rough,G,rows]
    · simp [edgeSum]
    · simp [edgeSum]
  | @insert a I hni ih =>
    obtain ⟨X,Y,hX,hY,dxy,hxy,hg,gx,gy,mx,my,ht,hm⟩ := ih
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
        G U ≤ max (G (S a)) (G (T a)) ∧ G V ≤ max (G (S a)) (G (T a)) ∧
        |score U| ≤ max |score (S a)| |score (T a)| ∧ |score V| ≤ max |score (S a)| |score (T a)| ∧
        score U - score V = 10 * ((G U : ℤ) - G V) +
          (∑ h, weight (p h) * (spin (sg a) * ports a h)) ∧
        ∀ d ∈ Icc 1 D, measure d U - measure d V =
          ∑ h, if d = p h then spin (sg a) * ports a h else 0 := by
      cases e : sg a
      · refine ⟨T a,S a,hb,ha,union_comm _ _,hab.symm,?_,le_max_right _ _,le_max_left _ _,
          le_max_right _ _,le_max_left _ _,?_,?_⟩
        · simp only [spin,Bool.false_eq_true,↓reduceIte,neg_one_mul,sum_neg_distrib]
          omega
        · simp only [spin,Bool.false_eq_true,↓reduceIte,neg_one_mul,mul_neg,sum_neg_distrib]
          have er := hj a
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
      · refine ⟨S a,T a,ha,hb,rfl,hab,?_,le_max_left _ _,le_max_right _ _,
          le_max_left _ _,le_max_right _ _,?_,?_⟩
        · simpa [spin] using gg
        · simpa [spin] using hj a
        · simpa [spin,measure] using mm
    obtain ⟨U,V,hu,hv,he,hd,g,gu,gv,mu,mv,eqm,m⟩ := one
    rw [← he] at far
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at far
    refine ⟨U ∪ X,V ∪ Y,union_subset hu hX,union_subset hv hY,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
    · rw [gAdd hu hX far.1.1,sum_insert hni]
      exact Nat.add_le_add gu gx
    · rw [gAdd hv hY far.2.2,sum_insert hni]
      exact Nat.add_le_add gv gy
    · rw [mAdd hu hX far.1.1,sum_insert hni]
      exact (abs_add_le _ _).trans (add_le_add mu mx)
    · rw [mAdd hv hY far.2.2,sum_insert hni]
      exact (abs_add_le _ _).trans (add_le_add mv my)
    · have eq : (∑ h, weight (p h) * edgeSum sg (insert a I) h) =
          (∑ h, weight (p h) * (spin (sg a) * ports a h)) +
          ∑ h, weight (p h) * edgeSum sg I h := by
        simp only [edgeSum,sum_insert hni,mul_add,sum_add_distrib]
      rw [mAdd hu hX far.1.1,mAdd hv hY far.2.2,gAdd hu hX far.1.1,gAdd hv hY far.2.2,
        Nat.cast_add,Nat.cast_add,eq]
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

def route (S T : Atom → Finset ℕ) (u : Finset (Fin 8)) : Finset ℕ :=
  (univ.filter (active wiring u)).biUnion (fun a => S a ∪ T a)

theorem route_size {p : Fin 4 → ℕ} {S T : Atom → Finset ℕ} (hg : valid p S T)
    (u : Finset (Fin 8)) : (route S T u).card ≤ 2200 := by
  unfold route
  apply le_trans card_biUnion_le
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans hg.2.2.2.1

theorem packet_result {p : Fin 4 → ℕ} {S T : Atom → Finset ℕ}
    (hg : valid p S T) (u : Finset (Fin 8)) (sg : Atom → Bool)
    (hzero : ∀ h, edgeSum sg (univ.filter (active wiring u)) h = 0)
    (d : ℤ) (hd : massSum sg (univ.filter (active wiring u)) = 2*d) :
    ∃ X Y, piece (route S T u) d X Y := by
  obtain ⟨hp,hs,hj,_,hb,hc⟩ := hg
  obtain ⟨X,Y,sx,sy,dy,e,t,gx,gy,mx,my,ms,hm⟩ :=
    foldPackets hp hs hj sg (univ.filter (active wiring u))
  simp only [hzero,sum_const_zero,add_zero,hd] at t
  simp only [hzero,mul_zero,sum_const_zero,add_zero] at ms
  have bg : (∑ a ∈ univ.filter (active wiring u), max (G (S a)) (G (T a))) ≤ 3000 :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans hb
  have bm : (∑ a ∈ univ.filter (active wiring u), max |score (S a)| |score (T a)|) ≤ 4000 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hc
    intro i _ _
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨X,Y,sx,sy,dy,e,?_,by omega,by omega,gx.trans bg,gy.trans bg,mx.trans bm,my.trans bm⟩
  intro i hi
  have spec := hm i hi
  simp only [hzero,ite_self,sum_const_zero,measure] at spec
  omega

def feasible (Z : Finset ℕ) (d : ℤ) := ∃ X Y, piece Z d X Y

theorem flex {p : Fin 4 → ℕ} {S T : Atom → Finset ℕ}
    (hg : valid p S T) (u : Finset (Fin 8)) :
    let Z := route S T u
    (u = ∅ ∧ feasible Z 0) ∨ feasible Z 1 ∨ (feasible Z 2 ∧ feasible Z 0) := by
  intro Z
  by_cases hu : u = ∅
  · refine .inl ⟨hu,packet_result hg u (polarity u) ?_ 0 ?_⟩ <;>
      simp [hu,active,edgeSum,massSum]
  right
  obtain ⟨h,r⟩ := wiring_balance u hu
  rcases r with r|r
  · exact .inl (packet_result hg u (polarity u) h 1 (by simpa [massSum] using r))
  · obtain ⟨a,b⟩ := switch_zero u r
    exact .inr ⟨packet_result hg u (polarity u) h 2 (by simpa [massSum] using r),
      packet_result hg u (alternate u) a 0 (by simpa [massSum] using b)⟩
end BandProof
