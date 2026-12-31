import Mathlib

namespace ProbeLower
open Finset
open scoped Classical
noncomputable section
variable {X Z : Type}
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Plan (X : Type) := Sample X → Sample X × (X → Bool)
def Tree (p : Plan X) :=
  ∀ A : Plan X → Prop, (∀ g : X → Bool, A (fun _ => (∅,g))) →
    (∀ (z : X × Bool) (a b : Plan X), A a → A b →
      A (fun s => if z ∈ s then (insert z (a s).1, (a s).2) else b s)) → A p
def cost (p : Plan X) (s : Sample X) :=
  (p s).1 ∪ s.filter (fun z => (p s).2 z.1 ≠ z.2)
def Good (H : Set (Set X)) := ∀ C ∈ H, ∀ P : Set X, P ⊆ C → P.Nonempty →
  ∃ x ∈ P, ∃ y ∈ P, ∀ D ∈ H, x ∈ D → y ∈ D → P ⊆ D
def Win (n : ℕ) (H : Set (Set X)) :=
  ∀ (Z : Type) (e : X → Z), Function.Injective e → ∀ (S : Sample Z) (p : Plan Z), Tree p →
    ∃ C ∈ H, ∃ s : Sample Z, (∀ z ∈ s, ∃ x, z = (e x, decide (x ∈ C))) ∧
      n ≤ (s ∩ cost p (S ∪ s)).card

theorem first [Nonempty X] (e : X → Z) (S : Sample Z) (p : Plan Z) (hp : Tree p) :
    ∃ x : X, ∃ b : Bool, ∃ q : Plan Z, Tree q ∧ ∀ s : Sample Z,
      (∀ z ∈ s, ∃ i, z.1 = e i) → (e x,b) ∈ s →
      insert (e x,b) (cost q (S ∪ s)) ⊆ cost p (S ∪ s) := by
  suffices Tree p ∧ (∃ x : X, ∃ b : Bool, ∃ q : Plan Z, Tree q ∧ ∀ s : Sample Z,
      (∀ z ∈ s, ∃ i, z.1 = e i) → (e x,b) ∈ s →
      insert (e x,b) (cost q (S ∪ s)) ⊆ cost p (S ∪ s)) from this.2
  apply hp (fun r => Tree r ∧ ∃ x : X, ∃ b : Bool, ∃ q : Plan Z, Tree q ∧ ∀ s : Sample Z,
      (∀ z ∈ s, ∃ i, z.1 = e i) → (e x,b) ∈ s →
      insert (e x,b) (cost q (S ∪ s)) ⊆ cost r (S ∪ s))
  · intro g
    refine ⟨fun _ l _ => l g, ?_⟩
    let x := Classical.arbitrary X
    refine ⟨x, !(g (e x)), (fun _ => (∅,g)), fun _ l _ => l g, ?_⟩
    intro s _ hs
    apply insert_subset _ (Subset.refl _)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ hs, by simp⟩)
  · intro z a b ha hb
    obtain ⟨ta,ha'⟩ := ha
    obtain ⟨tb,hb'⟩ := hb
    refine ⟨fun A l n => n z a b (ta A l n) (tb A l n), ?_⟩
    by_cases h : ∃ i, z.1 = e i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨u,v⟩ := z
      change u = e i at hi
      subst u
      refine ⟨i,v,a,ta,?_⟩
      intro s _ hs
      simp [cost, mem_union_right S hs]
    · by_cases hz : z ∈ S
      · obtain ⟨i,v,q,tq,hq⟩ := ha'
        refine ⟨i,v,q,tq,fun s he hs => (hq s he hs).trans ?_⟩
        simp [cost, hz]
      · obtain ⟨i,v,q,tq,hq⟩ := hb'
        refine ⟨i,v,q,tq,fun s he hs => (hq s he hs).trans ?_⟩
        have hn : z ∉ s := fun m => h (he z m)
        simp [cost, hz, hn]

abbrev Space (X : Type) := Bool × (Option X → Fin 3)
def unitV (i : Option X) : Option X → Fin 3 := fun j => if i = j then 1 else 0
def pt (t : Space X) (i : Option X) : Space X := (t.1, t.2 + unitV i)
theorem pinj (t : Space X) : Function.Injective (pt t) := by
  intro i j h
  have a : unitV i = unitV j := add_left_cancel (congrArg Prod.snd h : t.2 + unitV i = t.2 + unitV j)
  by_contra hn
  simpa [unitV, Ne.symm hn] using congrFun a i

theorem unique {t u : Space X} {i j k l : Option X} (ne : i ≠ j)
    (a : pt t i = pt u k) (b : pt t j = pt u l) : t = u := by
  have ha : t.2 + unitV i = u.2 + unitV k := congrArg Prod.snd a
  have hb : t.2 + unitV j = u.2 + unitV l := congrArg Prod.snd b
  have eq : unitV i - unitV j = unitV k - unitV l := by
    rw [← add_sub_add_left_eq_sub (unitV i) (unitV j) t.2, ha, hb, add_sub_add_left_eq_sub]
  have hik : k = i := by
    by_contra h
    have hc := congrFun eq i
    by_cases hl : l = i <;> simp [unitV, Ne.symm ne, h, hl] at hc <;> revert hc <;> decide
  subst k
  have fstEq := congrArg Prod.fst a
  exact Prod.ext fstEq (add_right_cancel ha)

def block (t : Space X) (C : Set X) : Set (Space X) :=
  {z | z = pt t none ∨ ∃ x ∈ C, z = pt t (some x)}
def liftH (H : Set (Set X)) : Set (Set (Space X)) :=
  {D | ∃ t, ∃ C ∈ H, D = block t C}
theorem child (t : Space X) (C : Set X) (x : X) : pt t (some x) ∈ block t C ↔ x ∈ C := by
  simp [block, (pinj t).eq_iff]
theorem lock {t u : Space X} {i j : Option X} {D : Set X} (ne : i ≠ j)
    (a : pt t i ∈ block u D) (b : pt t j ∈ block u D) : t = u := by
  rcases a with a | ⟨x,_,a⟩ <;> rcases b with b | ⟨y,_,b⟩ <;> exact unique ne a b

theorem goodLift {H : Set (Set X)} (h : Good H) : Good (liftH H) := by
  rintro _ ⟨t,C,hC,rfl⟩ P sub hn
  let Q : Set X := {x | pt t (some x) ∈ P}
  have sq : Q ⊆ C := fun x hx => (child t C x).mp (sub hx)
  by_cases two : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y
  · obtain ⟨u,hu,v,hv,huv⟩ := two
    obtain ⟨x,hx,y,hy,gen⟩ := h C hC Q sq ⟨u,hu⟩
    have pair : ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ ∀ D ∈ H, i ∈ D → j ∈ D → Q ⊆ D := by
      by_cases e : x = y
      · subst y
        by_cases f : x = u
        · subst x
          exact ⟨u,hu,v,hv,huv,fun D hd a _ => gen D hd a a⟩
        exact ⟨x,hx,u,hu,f,fun D hd a _ => gen D hd a a⟩
      exact ⟨x,hx,y,hy,e,gen⟩
    obtain ⟨i,hi,j,hj,ne,g⟩ := pair
    refine ⟨pt t (some i),hi,pt t (some j),hj,?_⟩
    rintro _ ⟨w,D,hd,rfl⟩ a b
    have eq := lock (by simpa using ne : some i ≠ some j) a b
    subst w
    have sd := g D hd ((child _ _ _).mp a) ((child _ _ _).mp b)
    intro z hz
    rcases sub hz with rfl | ⟨r,_,rfl⟩
    · exact Or.inl rfl
    exact (child _ _ _).mpr (sd hz)
  · obtain ⟨z,hz⟩ := hn
    by_cases nq : Q.Nonempty
    · obtain ⟨x,hx⟩ := nq
      have aux : ∀ w ∈ P, w = pt t none ∨ w = pt t (some x) := by
        intro w hw
        rcases sub hw with a | ⟨y,_,rfl⟩
        · exact Or.inl a
        have eq : y = x := by by_contra ne; exact two ⟨y,hw,x,hx,ne⟩
        exact Or.inr (by rw [eq])
      by_cases hm : pt t none ∈ P
      · refine ⟨_,hm,pt t (some x),hx,fun D _ a b w hw => ?_⟩
        rcases aux w hw with rfl | rfl <;> assumption
      refine ⟨pt t (some x),hx,pt t (some x),hx,fun D _ a _ w hw => ?_⟩
      rcases aux w hw with rfl | rfl
      · exact (hm hw).elim
      exact a
    have aux : ∀ w ∈ P, w = pt t none := by
      intro w hw
      rcases sub hw with a | ⟨y,_,rfl⟩
      · exact a
      exact (nq ⟨y,hw⟩).elim
    refine ⟨z,hz,z,hz,fun D _ a _ w hw => ?_⟩
    rwa [(aux w hw).trans (aux z hz).symm]

theorem winLift {n : ℕ} {H : Set (Set X)} (h : Win n H) : Win (n+1) (liftH H) := by
  intro Z e inj S p hp
  obtain ⟨v,b,q,tq,hq⟩ := first e S p hp
  have pick : ∃ t : Space X, (∀ C : Set X, decide (v ∈ block t C) = b) ∧
      ∀ x : X, v ≠ pt t (some x) := by
    cases b
    · let t : Space X := (!v.1, v.2)
      have diff : ∀ i, v ≠ pt t i := fun i he => by simpa [pt,t] using congrArg Prod.fst he
      refine ⟨t,fun C => decide_eq_false ?_,fun x => diff _⟩
      rintro (he | ⟨x,_,he⟩) <;> exact diff _ he
    · let t : Space X := (v.1,v.2 - unitV none)
      have eq : v = pt t none := by simp [pt,t]
      refine ⟨t,fun C => decide_eq_true (Or.inl eq),fun x he => ?_⟩
      cases pinj t (eq.symm.trans he)
  obtain ⟨t,label,diff⟩ := pick
  let z := (e v,b)
  obtain ⟨C,hC,s,hs,hn⟩ := h Z (fun x => e (pt t (some x)))
    (fun _ _ eq => Option.some.inj (pinj t (inj eq))) (insert z S) q tq
  have nz : z ∉ s := by
    intro hz
    obtain ⟨x,he⟩ := hs z hz
    exact diff x (inj (congrArg Prod.fst he))
  refine ⟨block t C,⟨t,C,hC,rfl⟩,insert z s,?_,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨v,by simp [z,label]⟩
    obtain ⟨x,rfl⟩ := hs w hw
    exact ⟨pt t (some x),by simp [child]⟩
  · have sub := hq (insert z s) (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := hs w hw
      exact ⟨pt t (some x),rfl⟩) (mem_insert_self _ _)
    have eq : insert z S ∪ s = S ∪ insert z s := by ext; simp
    rw [eq] at hn
    let R := s ∩ cost q (S ∪ insert z s)
    have nr : z ∉ R := fun hz => nz (mem_inter.mp hz).1
    calc
      n+1 ≤ R.card + 1 := Nat.add_le_add_right hn 1
      _ = (insert z R).card := (card_insert_of_notMem nr).symm
      _ ≤ _ := by
        apply card_le_card
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_inter.mpr ⟨mem_insert_self _ _,sub (mem_insert_self _ _)⟩
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hw).1,
          sub (mem_insert_of_mem (mem_inter.mp hw).2)⟩

theorem build (n : ℕ) : ∃ (X : Type) (_ : Fintype X) (H : Set (Set X)), Good H ∧ Win n H := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,{∅},?_,?_⟩
    · rintro C hc P sub ⟨x,hx⟩
      have e : C = ∅ := hc
      subst C
      exact False.elim (sub hx)
    · intro Z e i S p hp
      exact ⟨∅,rfl,∅,by simp,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨X,ix,H,g,w⟩ := ih
    exact ⟨Space X,inferInstance,liftH H,goodLift g,winLift w⟩

def predC (C : Set X) : X → Bool := fun x => decide (x ∈ C)
def cls (H : Set (Set X)) := predC '' H
theorem vc {H : Set (Set X)} (g : Good H) (U : Finset X)
    (hu : ∀ z : X → Bool, ∃ f ∈ cls H, ∀ x ∈ U, f x = z x) : U.card ≤ 2 := by
  by_cases he : U.Nonempty
  · obtain ⟨_,⟨C,hC,rfl⟩,hc⟩ := hu (fun _ => true)
    obtain ⟨x,hx,y,hy,gen⟩ := g C hC (↑U) (fun i hi => of_decide_eq_true (hc i hi)) he
    obtain ⟨_,⟨D,hD,rfl⟩,hd⟩ := hu (predC {x,y})
    have eq : ∀ i ∈ U, i ∈ D ↔ i = x ∨ i = y := by
      intro i hi
      have iff' : predC D i = true ↔ predC {x,y} i = true := by rw [hd i hi]
      simpa [predC] using iff'
    have sub := gen D hD ((eq x hx).mpr (.inl rfl)) ((eq y hy).mpr (.inr rfl))
    have ss : U ⊆ ({x,y} : Finset X) := fun i hi => by simpa using (eq i hi).mp (sub hi)
    exact (card_le_card ss).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp he]

def decode (H : Set (Set X)) (V : Sample X) : X → Bool :=
  predC {x | V.Nonempty ∧ ∀ D ∈ H, (∀ z ∈ V, z.1 ∈ D) → x ∈ D}
theorem compress {H : Set (Set X)} (g : Good H) (s : Sample X) (C : Set X) (hc : C ∈ H)
    (fit : ∀ z ∈ s, predC C z.1 = z.2) :
    ∃ V ⊆ s, V.card ≤ 2 ∧ ∀ z ∈ s, decode H V z.1 = z.2 := by
  let P : Set X := {x | (x,true) ∈ s}
  have sp : P ⊆ C := fun i hi => of_decide_eq_true (fit (i,true) hi)
  by_cases hn : P.Nonempty
  · obtain ⟨x,hx,y,hy,gen⟩ := g C hc P sp hn
    let V : Sample X := {(x,true),(y,true)}
    refine ⟨V,insert_subset hx (singleton_subset_iff.mpr hy),
      (card_insert_le _ _).trans (by simp),?_⟩
    rintro ⟨i,b⟩ hi
    cases b
    · simp only [decode,predC,Set.mem_setOf_eq,decide_eq_false_iff_not]
      rintro ⟨_,hh⟩
      have mem := hh C hc (by simp [V,sp hx,sp hy])
      simpa [predC,mem] using fit (i,false) hi
    · simp only [decode,predC,Set.mem_setOf_eq,decide_eq_true_eq]
      refine ⟨⟨(x,true),mem_insert_self _ _⟩,fun D hd h => ?_⟩
      exact gen D hd (h (x,true) (by simp [V])) (h (y,true) (by simp [V])) hi
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    rintro ⟨i,b⟩ hi
    cases b
    · simp [decode,predC]
    · exact (hn ⟨i,hi⟩).elim
end
end ProbeLower

open ProbeLower Finset

theorem Conjectures.Cuts.Refutec0afa68e4bc957168d7b0f32 : ¬ (by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
    let tree := fun w : Y → Y × F =>
      ∀ A : (Y → Y × F) → Prop, (∀ g : F, A (fun _ => (∅,g))) →
        (∀ (z : X × Bool) (a b : Y → Y × F), A a → A b →
          A (fun s => if z ∈ s then (insert z (a s).1, (a s).2) else b s)) → A w
    (∃ w, W k w) → ∃ p, tree p ∧
      ∀ s, realS s → ((p s).1 ∪ err s (p s).2).card ≤ b*d) := by
  classical
  intro claim
  obtain ⟨b,_,bound⟩ := claim 1 (by decide)
  obtain ⟨X,ix,H,g,win⟩ := build (b*2+1)
  have step := bound X (cls H) 2 2 (by decide) (by decide) (by decide) (vc g)
  let w : Sample X → (X → Bool) → ℝ := fun V f => if f = decode H V then 1 else 0
  have nn : ∀ V f, 0 ≤ w V f := by intro V f; unfold w; split <;> norm_num
  obtain ⟨p,hp,lim⟩ := step ⟨w,nn,by intro V; simp [w],by
    rintro s ⟨_,⟨C,hc,rfl⟩,fit⟩
    obtain ⟨V,sub,small,ok⟩ := compress g s C hc fit
    let mass := fun (U : Sample X) (f : X → Bool) =>
      if (∀ z ∈ s, f z.1 = z.2) then w U f else 0
    have pos : ∀ U f, 0 ≤ mass U f := by intro U f; unfold mass; split; exact nn _ _; exact le_rfl
    calc
      (1:ℝ) = mass V (decode H V) := by unfold mass; rw [if_pos ok]; simp [w]
      _ ≤ ∑ f, mass V f := single_le_sum (fun f _ => pos V f) (mem_univ _)
      _ ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ 2), ∑ f, mass U f :=
        single_le_sum (fun U _ => sum_nonneg (fun f _ => pos U f))
          (mem_filter.mpr ⟨mem_powerset.mpr sub,small⟩)⟩
  obtain ⟨C,hc,s,hs,large⟩ := win X id Function.injective_id ∅ p hp
  have upper : (cost p s).card ≤ b*2 := lim s ⟨predC C,⟨C,hc,rfl⟩,by
    intro z hz
    obtain ⟨x,rfl⟩ := hs z hz
    rfl⟩
  rw [empty_union] at large
  exact Nat.not_succ_le_self _ (large.trans ((card_le_card (inter_subset_right ..)).trans upper))
