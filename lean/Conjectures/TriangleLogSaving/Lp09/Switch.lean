import Mathlib
import Conjectures.TriangleLogSaving.Lp09.Routes

namespace LP09
open DC1429 DN1439 LP1446

/-!
The two displacement statistics are affine over the field with two
elements.  Their variable part only sees endpoints of actual edges in A.
-/
abbrev V := ZMod 2 × ZMod 2
def bit (S : Finset Nat) (x : Nat) : ZMod 2 := if x ∈ S then 1 else 0
def next (h j : Nat) := (j+h) % k
def edges (S : Finset Nat) (h : Nat) := (S.filter fun j => next h j ∈ S).card
def readout (S : Finset Nat) (h : Nat) := (edges S h + edges (A \ S) h) % 2

def linear (S : Finset Nat) (h : Nat) : ZMod 2 :=
  ∑ j ∈ A, if next h j ∈ A then bit S j + bit S (next h j) else 0

def color (h t : Nat) (S : Finset Nat) : V := (linear S h, linear S t)

private theorem paired {S : Finset Nat} (hs : S ⊆ A) (h : Nat) :
    (edges S h : ZMod 2) = ∑ j ∈ A, if j ∈ S ∧ next h j ∈ S then 1 else 0 := by
  rw [Finset.sum_boole,edges]
  have ee : S.filter (fun j => next h j ∈ S) =
      A.filter (fun j => j ∈ S ∧ next h j ∈ S) := by
    ext j
    rw [Finset.mem_filter,Finset.mem_filter]
    exact ⟨fun p => ⟨hs p.1,p⟩,And.right⟩
  rw [ee]

private theorem affine {S : Finset Nat} (hs : S ⊆ A) (h : Nat) :
    ((edges S h + edges (A \ S) h : Nat) : ZMod 2) =
      edges A h + linear S h := by
  rw [Nat.cast_add,paired hs,paired Finset.sdiff_subset,paired (Finset.Subset.refl A),linear,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases ha : next h j ∈ A
  · by_cases hx : j ∈ S <;> by_cases hy : next h j ∈ S <;>
      simp only [Finset.mem_sdiff,hj,ha,hx,hy,bit] <;> simp [two]
  · have hy : next h j ∉ S := fun h => ha (hs h)
    simp [ha,hy]

theorem readout_eq {S T : Finset Nat} (hs : S ⊆ A) (ht : T ⊆ A)
    (h : Nat) (he : linear S h = linear T h) : readout S h = readout T h := by
  have q := (affine hs h).trans ((congrArg (fun x : ZMod 2 => (edges A h : ZMod 2) + x)
    he).trans (affine ht h).symm)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp q

private theorem bit_union {S T : Finset Nat} (hd : Disjoint S T) (j : Nat) :
    bit (S ∪ T) j = bit S j + bit T j := by
  by_cases hx : j ∈ S
  · have hy : j ∉ T := Finset.disjoint_left.mp hd hx
    simp [bit,hx,hy]
  · simp [bit,hx]

theorem linear_union {S T : Finset Nat} (hd : Disjoint S T) (h : Nat) :
    linear (S ∪ T) h = linear S h + linear T h := by
  unfold linear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [bit_union hd,bit_union hd]
  split <;> abel

theorem color_union (h t : Nat) {S T : Finset Nat} (hd : Disjoint S T) :
    color h t (S ∪ T) = color h t S + color h t T := by
  unfold color
  rw [Prod.mk_add_mk,linear_union hd,linear_union hd]

theorem quiet {S : Finset Nat} {h : Nat} (hq : ∀ x ∈ S, ¬ Hit h x) : linear S h = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hy : next h j ∈ A
  · have hx : j ∉ S := fun h => hq j h ⟨_,hy,.inl rfl⟩
    have hz : next h j ∉ S := fun h => hq _ h ⟨_,hj,.inr rfl⟩
    simp [bit,hx,hz]
  · simp [hy]
/-- A single unrestricted parity test can read the total parity. -/
theorem one_set :
    ∃ U : Finset Nat, U ⊆ A ∧ ∀ S : Finset Nat, S ⊆ A →
      (S ∩ U).card % 2 = mass S % 2 := by
  let w := fun j => ((col j).filter Nat.Prime).card
  let U := A.filter fun j => w j % 2 = 1
  refine ⟨U,Finset.filter_subset _ _,?_⟩
  intro S hs
  have total : mass S = ∑ j ∈ S, w j := by
    rw [mass,rows,Finset.filter_biUnion]
    apply Finset.card_biUnion
    intro i hi j hj hne
    have hi' : ({i} : Finset Nat) ⊆ A := Finset.singleton_subset_iff.mpr (hs hi)
    have hj' : ({j} : Finset Nat) ⊆ A := Finset.singleton_subset_iff.mpr (hs hj)
    have hd := rowDisj _ _ hi' hj' (by simpa using hne)
    simp only [Finset.singleton_biUnion] at hd
    exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have eq : S ∩ U = S.filter fun j => w j % 2 = 1 := by
    ext j
    by_cases h : j ∈ S
    · simp [U, h, hs h]
    · simp [h]
  rw [eq,total]
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
  rw [← Finset.sum_boole, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : w j % 2 < 2 := Nat.mod_lt _ (by decide)
  split
  · rename_i e
    rw [← Nat.cast_one (R := ZMod 2)]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (by unfold Nat.ModEq; omega)
  · rename_i e
    rw [← Nat.cast_zero (R := ZMod 2)]
    exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (by unfold Nat.ModEq; omega)
/- The LP07 pieces have disjoint row supports.  We will join them with
a choice of sign on the path and exactly one double debit. -/

theorem inventory :
    (∀ i, X i ⊆ A) ∧ (∀ i, Y i ⊆ A) ∧
    (Pairwise fun i j => Disjoint (X i ∪ Y i) (X j ∪ Y j)) ∧
    (∀ i d, d ∈ Finset.Icc 1 lim →
      divs (X i) d + (lower roots i).count d = divs (Y i) d + (upper roots i).count d) ∧
    (∀ i, 2*mass (X i) + (upper roots i).length =
       2*mass (Y i) + (lower roots i).length + markN i) := by
  obtain ⟨sa,sb,_,sep,hv,hg,_⟩ := summary roots ax bx allPacked disjointCheck
  refine ⟨sa,sb,?_,hv,hg⟩
  -- As in LP07, the initial row witnesses column disjointness.
  have lift (S : Finset Nat) (x : Nat) (hx : x ∈ S) :
      num/4+1+2*(x+k*0) ∈ rows S :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,by decide,rfl⟩⟩
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have w (l) (h : x ∈ X l ∪ Y l) : num/4+1+2*(x+k*0) ∈ rows (X l) ∪ rows (Y l) :=
    Finset.mem_union.mpr ((Finset.mem_union.mp h).imp (lift _ x) (lift _ x))
  exact Finset.disjoint_left.mp (sep hij) (w i hx) (w j hy)

def stamp (h t n : Nat) : V := color h t (X (iid n)) - color h t (Y (iid n))

def zone (J : Nat → Prop) (S : Finset Nat) : Prop :=
  ∀ x ∈ S, ∃ i : Fin 52, J i.val ∧ x ∈ X i ∪ Y i

theorem zones_disjoint {J K : Nat → Prop} {S T : Finset Nat}
    (s : zone J S) (t : zone K T) (h : ∀ i, J i → K i → False) :
    Disjoint S T := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,hi,hs⟩ := s x hx
  obtain ⟨j,hj,ht⟩ := t x hy
  have ne : i ≠ j := by rintro rfl; exact h _ hi hj
  exact Finset.disjoint_left.mp (inventory.2.2.1 ne) hs ht

theorem add_rows {S T : Finset Nat} (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T)
    (f : Nat → Prop) [DecidablePred f] :
    ((rows (S ∪ T)).filter f).card =
    ((rows S).filter f).card + ((rows T).filter f).card := by
  unfold rows
  rw [Finset.union_biUnion,Finset.filter_union]
  exact Finset.card_union_of_disjoint
    ((rowDisj S T hs ht hd).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

def Pack (h t : Nat) (J : Nat → Prop) (v : Nat → ℤ) (m : ℤ) (b : V) : Prop :=
  ∃ S T : Finset Nat, S ⊆ A ∧ T ⊆ A ∧ zone J S ∧ zone J T ∧
     (∀ d ∈ Finset.Icc 1 lim, (divs S d : ℤ) - divs T d = v d) ∧
     (mass S : ℤ) - mass T = m ∧ color h t S - color h t T = b

theorem Pack.add {h t J K R v w m n b c}
    (p : Pack h t J v m b) (q : Pack h t K w n c)
    (dis : ∀ i, J i → K i → False) (inc : ∀ i, J i ∨ K i → R i) :
    Pack h t R (v+w) (m+n) (b+c) := by
  obtain ⟨S,T,sa,ta,sj,tj,sv,sm,sb⟩ := p
  obtain ⟨F,G,fa,ga,fk,gk,fw,fn,fc⟩ := q
  have grow (A B) (a : zone J A) (b : zone K B) : zone R (A ∪ B) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,hx⟩ := a x hx
      exact ⟨i,inc _ (.inl hi),hx⟩
    · obtain ⟨i,hi,hx⟩ := b x hx
      exact ⟨i,inc _ (.inr hi),hx⟩
  have sf := zones_disjoint sj fk dis
  have tg := zones_disjoint tj gk dis
  refine ⟨S ∪ F,T ∪ G,Finset.union_subset sa fa,Finset.union_subset ta ga,
    grow S F sj fk,grow T G tj gk,?_,?_,?_⟩
  · intro d hd
    rw [Pi.add_apply,← sv d hd,← fw d hd]
    unfold divs
    rw [add_rows sa fa sf,add_rows ta ga tg,Nat.cast_add,Nat.cast_add]
    abel
  · rw [← sm,← fn]
    unfold mass
    rw [add_rows sa fa sf,add_rows ta ga tg,Nat.cast_add,Nat.cast_add]
    abel
  · rw [color_union h t sf,color_union h t tg,← sb,← fc]
    abel

theorem Pack.neg {h t J v m b} (p : Pack h t J v m b) :
    Pack h t J (-v) (-m) (-b) := by
  obtain ⟨S,T,sa,ta,sj,tj,sv,sm,sb⟩ := p
  refine ⟨T,S,ta,sa,tj,sj,fun d hd => ?_,?_,?_⟩
  · rw [Pi.neg_apply,← sv d hd,neg_sub]
  · rw [← sm,neg_sub]
  · rw [← sb,neg_sub]


def unitAt (j d : Nat) : ℤ := ([roots j].count d : Nat)

private theorem single (h t n : Nat) (hn : n < 52) (v : Nat → ℤ) (m : ℤ)
    (he : ∀ d, ((upper roots (iid n)).count d : ℤ) - (lower roots (iid n)).count d = v d)
    (hf : ((lower roots (iid n)).length : ℤ) + markN (iid n) -
      (upper roots (iid n)).length = 2*m) :
    Pack h t (fun i => i = n) v m (stamp h t n) := by
  obtain ⟨sx,sy,_,hv,hg⟩ := inventory
  have en : (iid n).val = n := Nat.mod_eq_of_lt hn
  refine ⟨X (iid n),Y (iid n),sx _,sy _,?_,?_,?_,?_,rfl⟩
  · exact fun _ hx => ⟨iid n,en,Finset.mem_union_left _ hx⟩
  · exact fun _ hy => ⟨iid n,en,Finset.mem_union_right _ hy⟩
  · intro d hd
    specialize hv (iid n) d hd
    rw [← he]
    omega
  · specialize hg (iid n)
    omega

theorem terminal (h t i : Nat) (hi : i < 18) :
    Pack h t (fun j => j = i) (unitAt i) 0 (stamp h t i) := by
  have e : i % 52 = i := Nat.mod_eq_of_lt (by omega)
  apply single h t i (by omega)
  · intro d
    simp only [upper,lower,e,hi,ite_true,List.count_nil,Nat.cast_zero,sub_zero,unitAt]
  · simp [upper,lower,markN,e,hi]

theorem debit (h t i : Nat) (hi : 1 ≤ i) (hi' : i < 18) :
    Pack h t (fun j => j = i+17) (-(unitAt i + unitAt i)) 1 (stamp h t (i+17)) := by
  have e : (i+17) % 52 = i+17 := Nat.mod_eq_of_lt (by omega)
  have a : ¬i+17 < 18 := by omega
  have b : i+17 < 35 := by omega
  apply single h t (i+17) (by omega)
  · intro d
    simp [upper,lower,e,a,b,unitAt,List.count_cons]
  · simp [upper,lower,e,a,b,markN]

theorem bridge (h t i : Nat) (hi : i < 17) :
    Pack h t (fun j => j = i+35) (unitAt (i+1) - unitAt i) 0 (stamp h t (i+35)) := by
  have e : (i+35) % 52 = i+35 := Nat.mod_eq_of_lt (by omega)
  have a : ¬i+35 < 18 := by omega
  have b : ¬i+35 < 35 := by omega
  apply single h t (i+35) (by omega)
  · intro d
    simp only [upper,lower,e,a,b,ite_false,show i+35-34 = i+1 by omega,
      Nat.add_sub_cancel,Pi.sub_apply,unitAt]
  · simp [upper,lower,e,a,b,markN]

def pathSum (h t a : Nat) : V := ∑ c ∈ Finset.range a, stamp h t (c+35)

def tone (h t a : Nat) : V := stamp h t a - pathSum h t a

theorem Pack.relax {h t J v m b} {K : Nat → Prop}
    (p : Pack h t J v m b) (hsub : ∀ j, J j → K j) : Pack h t K v m b := by
  obtain ⟨S,T,sa,ta,sj,tj,sv,sm,sb⟩ := p
  have lift (S) (hs : zone J S) : zone K S := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := hs x hx
    exact ⟨i,hsub _ hi,hx⟩
  exact ⟨S,T,sa,ta,lift _ sj,lift _ tj,sv,sm,sb⟩

private theorem upward (h t a b : Nat) (hab : a ≤ b) (hb : b < 18) :
    Pack h t (fun j => a+35 ≤ j ∧ j < b+35)
      (unitAt b - unitAt a) 0 (pathSum h t b - pathSum h t a) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self]
    refine ⟨∅,∅,Finset.empty_subset _,Finset.empty_subset _,?_,?_,?_,?_,?_⟩
    · intro x hx; exact False.elim (Finset.notMem_empty _ hx)
    · intro x hx; exact False.elim (Finset.notMem_empty _ hx)
    · intro d _; exact sub_self _
    · exact sub_self _
    · exact sub_self _
  | succ b hab ih =>
    have p := Pack.add (R := fun j => a+35 ≤ j ∧ j < b+1+35)
      (ih (by omega)) (bridge h t b (by omega))
      (by intro i; omega) (by intro i; omega)
    rw [show (unitAt b - unitAt a) + (unitAt (b+1) - unitAt b) =
      unitAt (b+1) - unitAt a by abel,add_zero] at p
    rw [show pathSum h t (b+1) = pathSum h t b + stamp h t (b+35) from
      Finset.sum_range_succ _ _]
    rw [show pathSum h t b + stamp h t (b+35) - pathSum h t a =
      pathSum h t b - pathSum h t a + stamp h t (b+35) by abel]
    exact p

theorem travel (h t a b : Nat) (ha : a < 18) (hb : b < 18) :
    Pack h t (fun j => 35 ≤ j) (unitAt b - unitAt a) 0
      (pathSum h t b - pathSum h t a) := by
  rcases le_total a b with ab|ba
  · exact (upward h t a b ab hb).relax (by intro i; omega)
  · have p := (upward h t b a ba ha).neg
    rw [neg_sub,neg_zero,neg_sub] at p
    exact p.relax (by intro i; omega)

/-- Two terminals, a directed path and the debit at the destination. -/
theorem balanced {h t a b : Nat} (ha : a < 18) (hb : b < 18) (hp : 1 ≤ b)
    (hne : a ≠ b) (hc : tone h t a = tone h t b - stamp h t (b+17)) :
    Pack h t (fun _ => True) 0 1 0 := by
  have terminals := Pack.add (R := fun j => j < 18)
    (terminal h t a ha) (terminal h t b hb) (by intro i; omega) (by intro i; omega)
  have left := Pack.add (R := fun j => j < 35) terminals (debit h t b hp hb)
    (by intro i; omega) (by intro i; omega)
  have both := Pack.add (R := fun _ => True) left (travel h t a b ha hb)
    (by intro i; omega) (by intros; trivial)
  have ec : stamp h t a + stamp h t b + stamp h t (b+17) +
      (pathSum h t b - pathSum h t a) = 0 := by
    unfold tone at hc
    rw [← sub_eq_zero] at hc
    have step : stamp h t a + stamp h t b + stamp h t (b+17) +
        (pathSum h t b - pathSum h t a) =
        (stamp h t a - pathSum h t a - (stamp h t b - pathSum h t b - stamp h t (b+17))) +
          (stamp h t b + stamp h t b) := by abel
    rw [step,hc,CharTwo.add_self_eq_zero,zero_add]
  rw [show unitAt a + unitAt b + -(unitAt b + unitAt b) + (unitAt b - unitAt a) = 0
      by abel, ec, zero_add,zero_add,add_zero] at both
  exact both

end LP09
