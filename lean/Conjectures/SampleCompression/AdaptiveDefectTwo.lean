import Conjectures.SampleCompression.MissingWordDefect.Decoder

/- Adaptive reconstruction at Sauer deficit at most two.

   We use the GapFaces development of carl-joseph-lee,
   goldbach-proofs, f7d10fe4c3c9602bceb013d55b477596bf611512,
   SampleCompression/MissingWordDefect/{Faces,Sandwich,Decoder}.
   See the parity argument below for the nested maximum-class step.

   With a maximum one-coordinate projection we recurse on its twin class.
   Otherwise choose a maximum two-coordinate projection. Keys avoiding
   both coordinates lift a vertex of a cube. On the other keys retain
   the predicted labels from the missing words. The two-coordinate
   deficit inequality localizes any putative failure to a diagonal
   fiber, where an exchange argument supplies a successful key.
-/

/- Uses GapFaces from the accepted MissingWordDefect proof. -/

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a : Finset X} {m : Finset X → Finset X}

def Adaptive (U : Finset X) (d : ℕ) (m : Finset X → Finset X) :=
  ∃ g : Finset X → Finset X → Finset X,
    (∀ I ⊆ U, I.card = d → ∀ A ⊆ I, I ∩ g I A = A ∧
      ∀ z ∈ U, z ∉ I → I ∩ m (insert z I) = A →
        (z ∈ g I A ↔ z ∉ m (insert z I))) ∧
    ∀ S ⊆ U, d ≤ S.card → ∀ h : Finset X, Fits S (d+1) m h →
      ∃ I ⊆ S, I.card = d ∧ S ∩ g I (I ∩ h) = S ∩ h

def Reads (V I : Finset X) (m : Finset X → Finset X) (a : Finset X) :=
  ∀ z ∈ V, z ∉ I → (z ∈ m (insert z I) ↔ z ∉ a)

theorem mandatory (f : Chosen U (d+1) H m) (ha : a ∈ H)
    (s : I ⊆ U) (n : I.card = d) (copy : I ∩ a = A) :
    ∀ z ∈ U, z ∉ I → I ∩ m (insert z I) = A →
      (z ∈ a ↔ z ∉ m (insert z I)) := by
  intro z hz out e
  have r := (card_insert_of_notMem out).trans (congrArg Nat.succ n)
  have t := insert_subset hz s
  have q := opposite (f.fits ha _ t r)
    (copy.trans (e.symm.trans (inter_layer out (gap_iff.mp (f _ t r)).1)))
  tauto

/-- A globally realized decoder on a maximum projection. -/
theorem pick (f : Chosen U (d+1) H m) (vu : V ⊆ U)
    (mx : MaximalSize V (d+1) (project V H)) :
    ∃ g : Finset X → Finset X → Finset X,
      ∀ I ⊆ V, I.card = d → ∀ A ⊆ I, g I A ∈ H ∧ I ∩ g I A = A ∧ Reads V I m (g I A) := by
  have existsRow : ∀ I A : Finset X, ∃ a : Finset X, I ⊆ V → I.card = d →
      A ⊆ I → a ∈ H ∧ I ∩ a = A ∧ Reads V I m a := by
    intro I A
    by_cases good : I ⊆ V ∧ I.card = d ∧ A ⊆ I
    · obtain ⟨s,n,q⟩ := good
      obtain ⟨b,c⟩ := mx.rich I s n
      obtain ⟨a,ha,e⟩ := mem_image.mp (c.2 A q)
      refine ⟨a,fun _ _ _ => ⟨ha,?_,?_⟩⟩
      · rw [← inter_eq_left.mpr s, inter_assoc, e]
        ext z
        by_cases iz : z ∈ I
        · have bz : z ∉ b := fun w => disjoint_left.mp c.1 iz w
          simp [iz,bz]
        · simp [iz,away iz q]
      · intro z hz out
        have r := (card_insert_of_notMem out).trans (congrArg Nat.succ n)
        have t := insert_subset hz s
        have w := f _ (t.trans vu) r
        rw [← project_gap (H := H) t] at w
        simpa only [← e, mem_inter,hz,true_and] using c.outside out q w
    · exact ⟨∅,fun s n q => (good ⟨s,n,q⟩).elim⟩
  exact ⟨fun I A => (existsRow I A).choose,
    fun I s n A q => (existsRow I A).choose_spec s n q⟩

theorem read_sample (f : Chosen U (d+1) H m) (vu : V ⊆ U)
    (mx : MaximalSize V (d+1) (project V H))
    {g : Finset X → Finset X → Finset X}
    (gg : ∀ I ⊆ V, I.card = d → ∀ A ⊆ I, g I A ∈ H ∧ I ∩ g I A = A ∧ Reads V I m (g I A))
    (s : T ⊆ V) (room : d ≤ T.card) (x : Fits T (d+1) m h) :
    ∃ I ⊆ T, I.card = d ∧ T ∩ g I (I ∩ h) = T ∩ h := by
  have p := mx.project s
  rw [project_project s] at p
  have f' : Chosen T (d+1) H m := fun J q r => f J ((q.trans s).trans vu) r
  obtain ⟨I,t,n,b,c,v,q,e⟩ := p.through room (x.in_max_projection f' (Subset.refl T) p)
  obtain ⟨_,copy,read⟩ := gg I (t.trans s) n (I ∩ h) inter_subset_left
  refine ⟨I,t,n,?_⟩
  ext z
  by_cases zh : z ∈ T
  · by_cases zi : z ∈ I
    · simpa [zh,zi] using Finset.ext_iff.mp copy z
    · have r := (card_insert_of_notMem zi).trans (congrArg Nat.succ n)
      have gap := f' _ (insert_subset zh t) r
      rw [← project_gap (H := H) (insert_subset zh t)] at gap
      have h₁ := c.outside zi q gap
      have h₂ := read z (s zh) zi
      rw [e] at h₁
      simp only [mem_inter,zh,true_and] at h₁ ⊢
      tauto
  · simp [zh]

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

theorem via_pivot (f : Chosen U (d+1+1) H m)
    (mx : MaximalSize (U.erase i) (d+1+1) (project (U.erase i) H))
    (ad : Adaptive (U.erase i) d (fun T => (m (insert i T)).erase i)) :
    Adaptive U (d+1) m := by
  obtain ⟨g,gg⟩ := pick f (erase_subset i U) mx
  obtain ⟨b,copy,good⟩ := ad
  let G := fun I A : Finset X =>
    if i ∈ I then A ∪ (b (I.erase i) (A.erase i)).erase i else g I A
  refine ⟨G,?_,?_⟩
  · intro I s n A q
    by_cases ii : i ∈ I
    · have t : I.erase i ⊆ U.erase i := erase_subset_erase _ s
      have r : (I.erase i).card = d := by rw [card_erase_of_mem ii,n]; simp
      obtain ⟨u,v⟩ := copy _ t r _ (erase_subset_erase _ q)
      rw [show G I A = _ from ite_eq_left ii]
      constructor
      · ext z
        by_cases zi : z = i
        · subst z
          simp [ii]
        rw [mem_inter,mem_union]
        refine ⟨fun ⟨k,w⟩ => w.elim id (fun w' => ?_),fun w => ⟨q w,.inl w⟩⟩
        have a := mem_inter.mpr ⟨mem_erase.mpr ⟨zi,k⟩,(mem_erase.mp w').2⟩
        rw [u] at a
        exact (mem_erase.mp a).2
      · intro z hz out e
        have ne : z ≠ i := fun w => out (w.symm ▸ ii)
        have w : I.erase i ∩ (m (insert i (insert z (I.erase i)))).erase i = A.erase i := by
          rw [insert_comm,insert_erase ii,← e]
          ext y
          simp only [mem_inter,mem_erase]
          tauto
        have r' := v z (mem_erase.mpr ⟨ne,hz⟩) (away out (erase_subset ..)) w
        simpa [insert_comm i z,insert_erase ii,ne,away out q] using r'
    · rw [show G I A = _ from ite_eq_right ii]
      have t : I ⊆ U.erase i := fun z hz => mem_erase.mpr
        ⟨fun e => ii (e ▸ hz),s hz⟩
      obtain ⟨a,c,_⟩ := gg I t n A q
      exact ⟨c,mandatory f a s n c⟩
  · intro S su room h x
    by_cases free : i ∈ S ∧ Fits (S.erase i) (d+1) (fun T => (m (insert i T)).erase i) h
    · obtain ⟨is',fx⟩ := free
      have rs : d ≤ (S.erase i).card := by rw [card_erase_of_mem is']; omega
      obtain ⟨I,s,n,u⟩ := good _ (erase_subset_erase i su) rs h fx
      have ni := away (notMem_erase i S) s
      refine ⟨insert i I,insert_subset is' (s.trans (erase_subset ..)),
        (card_insert_of_notMem ni).trans (congrArg Nat.succ n),?_⟩
      have eq : (insert i I ∩ h).erase i = I ∩ h := by
        ext z
        by_cases zi : z = i
        · simp [zi,ni]
        · simp [zi]
      simp only [G,mem_insert_self,ite_true,erase_insert ni,eq]
      ext z
      by_cases zi : z = i
      · simp [zi]
      have v := Finset.ext_iff.mp u z
      simp only [mem_inter,mem_union,mem_insert,mem_erase,zi,false_or] at v ⊢
      tauto
    have fx : Fits (S.erase i) (d+1+1) m h := fun J t n => x _ (t.trans (erase_subset ..)) n
    have rs : d+1 ≤ (S.erase i).card := by
      by_cases is' : i ∈ S
      · by_contra! bad
        exact free ⟨is', fun J t n => by have := card_le_card t; omega⟩
      · rwa [erase_eq_of_notMem is']
    obtain ⟨I,s,n,u⟩ := read_sample f (erase_subset i U) mx gg (erase_subset_erase i su) rs fx
    have ni := away (notMem_erase i S) s
    have t := s.trans (erase_subset i S)
    refine ⟨I,t,n,?_⟩
    simp only [G,ni,ite_false]
    have eq : ∀ z ∈ S.erase i, (z ∈ g I (I ∩ h) ↔ z ∈ h) := by
      intro z hz
      simpa only [mem_inter,hz,true_and] using Finset.ext_iff.mp u z
    ext z
    by_cases zs : z ∈ S
    · simp only [mem_inter,zs,true_and]
      by_cases zi : z = i
      · subst z
        have ny : ¬ Fits (S.erase i) (d+1) (fun T => (m (insert i T)).erase i) h :=
          fun q => free ⟨zs,q⟩
        unfold Fits at ny
        push Not at ny
        obtain ⟨J,j,r,w⟩ := ny
        obtain ⟨a,_⟩ := gg I (s.trans (erase_subset_erase i su)) n (I ∩ h) inter_subset_left
        exact locked_agree x (fun K k c => f.fits a _ (k.trans su) c) zs j r w
          (fun y hy => eq y (j hy))
      exact eq z (mem_erase.mpr ⟨zi,zs⟩)
    · simp [zs]

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

def wins (g : Finset X → Finset X → Finset X) (d : ℕ) (S h : Finset X) :=
  ∃ I ⊆ S, I.card = d ∧ S ∩ g I (I ∩ h) = S ∩ h

def Anchored (g : Finset X → Finset X → Finset X) (d : ℕ) (m : Finset X → Finset X)
    (i : X) (S : Finset X) :=
  ∀ I ⊆ S, I.card = d → i ∈ I → ∀ A ⊆ I, I ∩ g I A = A ∧ Reads S I m (g I A)

def Lifted (g : Finset X → Finset X → Finset X) (d : ℕ) (m : Finset X → Finset X)
    (H : Finset (Finset X)) (V : Finset X) :=
  ∀ I ⊆ V, I.card = d → ∀ A ⊆ I, g I A ∈ H ∧ I ∩ g I A = A ∧ Reads V I m (g I A)

variable {g : Finset X → Finset X → Finset X}

theorem win_from_key (g0 : Anchored g d m i U) (su : S ⊆ U)
    (s : I ⊆ S) (n : I.card = d) (hi : i ∈ I) (read : Reads S I m h) :
    wins g d S h := by
  obtain ⟨copy,tag⟩ := g0 I (s.trans su) n hi (I ∩ h) inter_subset_left
  refine ⟨I,s,n,?_⟩
  ext z
  by_cases zs : z ∈ S
  · by_cases zi : z ∈ I
    · simpa [zi,zs] using Finset.ext_iff.mp copy z
    · have a := read z zs zi
      have b := tag z (su zs) zi
      simp only [mem_inter,zs,true_and]
      tauto
  · simp [zs]

theorem lock_or_win (lo : Low U (d+1+1) H)
    (size : (small U (d+1+1)).card ≤ H.card + 2)
    (no : ∀ z ∈ U, ¬ MaximalSize (U.erase z) (d+1+1) (project (U.erase z) H))
    (f : Chosen U (d+1+1) H m)
    (g0 : Anchored g (d+1) m i U) (su : S ⊆ U)
    (room : d+1 ≤ S.card)
    (fail : ¬wins g (d+1) S h) (hi : i ∈ S) :
    ∃ J ⊆ S.erase i, J.card = d+1 ∧ J ∩ h = (m (insert i J)).erase i := by
  by_contra! free
  have iu := su hi
  have ix := notMem_erase i U
  have lu : Low (insert i (U.erase i)) (d+1+1) H := by rwa [insert_erase iu]
  have t := lo.project (erase_subset i U)
  have low := Low.twin ix lu
  have b : (small (U.erase i) (d+1)).card ≤ (twin i (U.erase i) H).card + 1 := by
    have p := t.sauer
    have neq : (project (U.erase i) H).card ≠ (small (U.erase i) (d+1+1)).card :=
      fun e => no i iu ⟨t,e⟩
    rw [← insert_erase iu,small_card ix,split_card ix lu.1] at size
    omega
  let M := fun T => (m (insert i T)).erase i
  have ch : Chosen (U.erase i) (d+1) (twin i (U.erase i) H) M := by
    intro J j n
    exact gap_twin ix (f _ (insert_subset iu (j.trans (erase_subset ..)))
      ((card_insert_of_notMem (away ix j)).trans (congrArg Nat.succ n)))
  have space : d ≤ (S.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨I,s,r,good⟩ := recover_sample ch low.1 b (erase_subset_erase i su) space
    (h := h) free
  apply fail
  apply win_from_key g0 su (insert_subset hi (s.trans (erase_subset ..)))
    ((card_insert_of_notMem (away (notMem_erase i S) s)).trans (congrArg Nat.succ r))
    (mem_insert_self ..)
  intro z hz out
  have ne : z ≠ i := fun q => out (mem_insert.mpr (.inl q))
  have v := good z (mem_erase.mpr ⟨ne,hz⟩) (fun q => out (mem_insert.mpr (.inr q)))
  rw [insert_comm]
  simpa [M,ne] using v

theorem exists_g (f : Chosen U (d+1) H m) (vu : V ⊆ U)
    (mx : MaximalSize V (d+1) (project V H)) :
    ∃ g : Finset X → Finset X → Finset X,
      Lifted g d m H V ∧ (∀ i ∉ V, Anchored g d m i U) ∧
      ∀ I ⊆ U, I.card = d → ∀ A ⊆ I, I ∩ g I A = A ∧
        ∀ z ∈ U, z ∉ I → I ∩ m (insert z I) = A →
          (z ∈ g I A ↔ z ∉ m (insert z I)) := by
  obtain ⟨b,bg⟩ := pick f vu mx
  let g := fun I A : Finset X =>
    if I ⊆ V then b I A else A ∪ U.filter (fun z => z ∉ I ∧ z ∉ m (insert z I))
  have yes : ∀ I : Finset X, ¬ I ⊆ V → ∀ A ⊆ I,
      I ∩ g I A = A ∧ Reads U I m (g I A) := by
    intro I ns A q
    simp only [g,ns,ite_false]
    constructor
    · ext z
      by_cases zi : z ∈ I
      · simp [zi]
      · simp [zi,away zi q]
    intro z hz out
    simp [hz,out,away out q]
  refine ⟨g,?_,?_,?_⟩
  · intro I s n A q
    simpa only [g,s,ite_true] using bg I s n A q
  · intro i iv I _ _ hi A q
    exact yes I (fun s => iv (s hi)) A q
  intro I s n A q
  by_cases sv : I ⊆ V
  · simp only [g,sv,ite_true]
    obtain ⟨a,c,_⟩ := bg I sv n A q
    exact ⟨c,mandatory f a s n c⟩
  obtain ⟨c,r⟩ := yes I sv A q
  refine ⟨c,?_⟩
  intro z hz out _
  have := r z hz out
  tauto

theorem read_box {b v : Finset X} (f : Chosen U (d+1) H m)
    (su : S ⊆ U) (s : I ⊆ S) (n : I.card = d)
    (c : Box (project S H) I b) (q : v ⊆ I) (e : v ∪ b = S ∩ h) : Reads S I m h := by
  intro z zs zi
  have r := (card_insert_of_notMem zi).trans (congrArg Nat.succ n)
  have gap := f _ ((insert_subset zs s).trans su) r
  rw [← project_gap (H := H) (insert_subset zs s)] at gap
  simpa only [e,mem_inter,zs,true_and] using c.outside zi q gap

theorem eq_on (a : T ∩ h = T ∩ I) (hz : z ∈ T) : z ∈ h ↔ z ∈ I := by
  simpa only [mem_inter,hz,true_and] using Finset.ext_iff.mp a z

theorem twin_project {B : Finset (Finset X)} (iu : i ∉ U) :
    project T (twin i U B) ⊆ twin i T (project (insert i T) B) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨s,v,w⟩ := mem_twin.mp hb
  refine mem_twin.mpr ⟨inter_subset_left,?_,?_⟩
  · exact mem_image.mpr ⟨b,v,insert_inter_of_notMem (away iu s)⟩
  exact mem_image.mpr ⟨_,w,inter_both ..⟩

end PivotCompression

namespace PivotCompression
open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {U : Finset X} {H : Finset (Finset X)}
  {d : ℕ} {x y : Finset X} {k : X}

/-- Every edge of a maximum class lies in a full-dimensional cube. -/
theorem grow_edge (a : MaximalSize U (d+1) H) (room : d ≤ U.card)
    (hx : x ∈ H) (hy : y ∈ H) (dif : x ≠ y) (same : x.erase k = y.erase k) :
    ∃ I ⊆ U, I.card = d ∧ k ∈ I ∧ ∃ b, Box H I b ∧ ∃ v ⊆ I, v ∪ b = x := by
  have edge : k ∈ U ∧ x.erase k ∈ H ∧ insert k (x.erase k) ∈ H := by
    by_cases kx : k ∈ x
    · have ky : k ∉ y := fun h => dif (by rw [← insert_erase kx, same, insert_erase h])
      exact ⟨a.1.owned hx kx,by rw [same, erase_eq_of_notMem ky]; exact hy,
        by rw [insert_erase kx]; exact hx⟩
    · have ky : k ∈ y := by
        by_contra h
        rw [erase_eq_of_notMem kx, erase_eq_of_notMem h] at same
        exact dif same
      exact ⟨a.1.owned hy ky,by rw [erase_eq_of_notMem kx]; exact hx,
        by rw [same,insert_erase ky]; exact hy⟩
  have hh : x.erase k ∈ twin k (U.erase k) H :=
    mem_twin.mpr ⟨erase_subset_erase _ (a.1.owned hx),edge.2⟩
  have mx : MaximalSize (U.erase k) d (twin k (U.erase k) H) :=
    MaximalSize.twin (notMem_erase k U) (by rwa [insert_erase edge.1])
  cases d with
  | zero =>
    rw [mx.1.zero] at hh
    exact (notMem_empty _ hh).elim
  | succ n =>
    obtain ⟨I,si,ni,b,hb,v,sv,ev⟩ := mx.through (by rw [card_erase_of_mem edge.1]; omega) hh
    have ki := away (notMem_erase k U) si
    refine ⟨insert k I,insert_subset edge.1 (si.trans (erase_subset ..)),
      (card_insert_of_notMem ki).trans (congrArg Nat.succ ni), mem_insert_self _ _,
      b,Box.lift (notMem_erase k U) hb,?_⟩
    by_cases kx : k ∈ x
    · exact ⟨insert k v,insert_subset_insert k sv,by rw [insert_union,ev,insert_erase kx]⟩
    exact ⟨v,sv.trans (subset_insert ..),ev.trans (erase_eq_of_notMem kx)⟩

/-- Toggle a coordinate in a cube through the given vertex. -/
theorem get_edge (a : MaximalSize U (d+1+1) H) (room : d+1 ≤ U.card)
    (hx : x ∈ H) : ∃ k ∈ U, ∃ y ∈ H, x ≠ y ∧ x.erase k = y.erase k := by
  obtain ⟨I,si,ni,b,hb,v,sv,rfl⟩ := a.through room hx
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < I.card by omega)
  have jb : j ∉ b := fun h => disjoint_left.mp hb.1 hj h
  refine ⟨j,si hj,?_⟩
  by_cases jv : j ∈ v
  · refine ⟨v.erase j ∪ b, hb.2 _ ((erase_subset ..).trans sv), ?_, ?_⟩
    · intro e
      have h : j ∈ v.erase j ∪ b := e ▸ mem_union_left _ jv
      simp [jb] at h
    · ext z
      by_cases eq : z = j
      · simp [eq]
      simp [eq]
  · refine ⟨insert j v ∪ b,hb.2 _ (insert_subset hj sv),?_,?_⟩
    · intro e
      have h : j ∈ v ∪ b := e.symm ▸ mem_union_left _ (mem_insert_self _ _)
      simp [jb,jv] at h
    · rw [insert_union,erase_insert (by simp [jv,jb]),erase_eq_of_notMem (by simp [jv,jb])]

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

variable {g : Finset X → Finset X → Finset X}
  {x y b L v : Finset X} {W B : Finset (Finset X)} {k : X}

theorem fail_key (f : Chosen S (d+1+1) W m)
    (su : S ⊆ U) (hi : i ∈ S)
    (et : T = (S.erase i).erase j)
    (gi : Anchored g (d+1) m i U)
    (fail : ¬wins g (d+1) S h)
    (s : L ⊆ T) (n : L.card = d)
    (c : Box (twin i T (project (insert i T) W)) L b)
    (q : v ⊆ L) (e : v ∪ b = T ∩ h) :
    j ∈ m (insert j (insert i L)) ↔ j ∈ h := by
  have it : i ∉ T := et ▸ away (notMem_erase i S) (erase_subset ..)
  have ts : T ⊆ S := et ▸ (erase_subset j _).trans (erase_subset i S)
  have il := away it s
  have r := (card_insert_of_notMem il).trans (congrArg Nat.succ n)
  by_contra bad
  apply fail
  apply win_from_key gi su (insert_subset hi (s.trans ts)) r (mem_insert_self ..)
  intro z zs zi
  by_cases zj : z = j
  · subst z
    tauto
  have nt : z ≠ i := fun p => zi (mem_insert.mpr (.inl p))
  have zl := away zi (subset_insert i L)
  have zt : z ∈ T := et ▸ mem_erase.mpr ⟨zj,mem_erase.mpr ⟨nt,zs⟩⟩
  have w := f _ (insert_subset zs (insert_subset hi (s.trans ts)))
    ((card_insert_of_notMem zi).trans (congrArg Nat.succ r))
  rw [insert_comm,← project_gap (H := W) (insert_subset_insert i (insert_subset zt s))] at w
  have tag := c.outside zl q (gap_twin it w)
  rw [insert_comm]
  simpa [nt,e,zt] using tag

theorem both_bits (_it : i ∉ T) (ha : a ∈ H) (hb : b ∈ H)
    (ta : T ∩ a = x) (tb : T ∩ b = x) (op : i ∈ a ↔ i ∉ b) :
    x ∈ twin i T (project (insert i T) H) := by
  have hs : x ⊆ T := ta ▸ inter_subset_left
  apply mem_twin.mpr
  refine ⟨hs,?_,?_⟩
  · by_cases ia : i ∈ a
    · exact mem_image.mpr ⟨_,hb,(insert_inter_of_notMem (op.mp ia)).trans tb⟩
    exact mem_image.mpr ⟨_,ha,(insert_inter_of_notMem ia).trans ta⟩
  by_cases ia : i ∈ a
  · exact mem_image.mpr ⟨_,ha,by rw [insert_inter_of_mem ia,ta]⟩
  have ib : i ∈ b := by tauto
  exact mem_image.mpr ⟨_,hb,by rw [insert_inter_of_mem ib,tb]⟩

theorem change_one (s : T ⊆ V) (t : T ∩ a = x)
    (e : V.erase k ∩ a = V.erase k ∩ b) (ha : a ∈ H) (hb : b ∈ H)
    (iv : i ∉ V) (bad : x.erase k ∉ project (T.erase k)
      (twin i (V.erase k) (project (insert i (V.erase k)) H))) :
    i ∈ a ↔ i ∈ b := by
  by_contra n
  apply bad
  have op : i ∈ a ↔ i ∉ b := by tauto
  have v := both_bits (away iv (erase_subset k V)) ha hb rfl e.symm op
  refine mem_image.mpr ⟨_,v,?_⟩
  rw [← inter_assoc, inter_eq_left.mpr (erase_subset_erase k s),← t]
  ext z
  simp

theorem set_other (jt : j ∉ T)
    (yB : y ∈ twin j T (project (insert j T) W)) (h : Finset X) :
    ∃ r ∈ W, T ∩ r = y ∧ (j ∈ r ↔ j ∈ h) := by
  obtain ⟨s,u,v⟩ := mem_twin.mp yB
  by_cases jh : j ∈ h
  · obtain ⟨r,hr,e⟩ := mem_image.mp v
    refine ⟨r,hr,?_,?_⟩
    · rw [← inter_eq_left.mpr (subset_insert j T),inter_assoc,e]
      ext z
      by_cases zj : z = j
      · simp [zj,jt,away jt s]
      simp [zj]
      tauto
    simpa [jh] using Finset.ext_iff.mp e j
  obtain ⟨r,hr,e⟩ := mem_image.mp u
  refine ⟨r,hr,?_,?_⟩
  · rw [← inter_eq_left.mpr (subset_insert j T),inter_assoc,e,inter_eq_right.mpr s]
  simpa [jh,away jt s] using Finset.ext_iff.mp e j

theorem edge_bound (_s : L ⊆ T) (c : Box B L b)
    (q : v ⊆ L) (e : v ∪ b = x)
    (ny : y ∉ B) (_sy : y ⊆ T) (same : x.erase k = y.erase k) : k ∉ L := by
  intro kl
  apply ny
  have u := c.2 (L ∩ y) inter_subset_left
  have eq : L ∩ y ∪ b = y := by
    ext z
    by_cases zl : z ∈ L
    · have nb : z ∉ b := fun a => disjoint_left.mp c.1 zl a
      simp [zl,nb]
    have zk : z ≠ k := fun t => zl (t.symm ▸ kl)
    have t := Finset.ext_iff.mp same z
    rw [← e] at t
    simpa [zk,zl,away zl q] using t
  rwa [eq] at u

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

variable {g : Finset X → Finset X → Finset X}
  {b : Finset X} {W : Finset (Finset X)}

theorem sub_chosen (f : Chosen U (d+1) H m) (su : S ⊆ U) (x : Fits S (d+1) m h) :
    Chosen S (d+1) (insert (S ∩ h) (project S H)) m := by
  intro J t n
  have w := f _ (t.trans su) n
  rw [← project_gap (H := H) t] at w
  refine gap_iff.mpr ⟨(gap_iff.mp w).1,?_⟩
  intro r hr
  rcases mem_insert.mp hr with e|q
  · rw [e,← inter_assoc, inter_eq_left.mpr t]
    exact x J t n
  exact (gap_iff.mp w).2 _ q

theorem trim_row (t : T ⊆ S) (a : Finset X) :
    T ∩ (S ∩ a) = T ∩ a := by rw [← inter_assoc, inter_eq_left.mpr t]

theorem two_forced (et : T = (S.erase i).erase j)
    (l : i ∈ S → ∃ J ⊆ S.erase i, J.card = d ∧ J ∩ h = (m (insert i J)).erase i)
    (x : Fits S (d+1) m h) (r : Fits S (d+1) m a)
    (agree : T ∩ a = T ∩ h) (jj : j ∈ S → (j ∈ a ↔ j ∈ h)) :
    ∀ z ∈ S, z ∈ a ↔ z ∈ h := by
  have u : ∀ z ∈ S.erase i, z ∈ a ↔ z ∈ h := by
    intro z hz
    by_cases q : z = j
    · subst z
      exact jj (mem_erase.mp hz).2
    exact eq_on agree (et ▸ mem_erase.mpr ⟨q,hz⟩)
  intro z hz
  by_cases e : z = i
  · subst z
    obtain ⟨J,t,n,w⟩ := l hz
    exact locked_agree x r hz t n w (fun y hy => u y (t hy))
  exact u z (mem_erase.mpr ⟨e,hz⟩)

theorem short_win (f : Chosen U (d+1) H m) (gi : Anchored g d m i U) (gj : Anchored g d m j U)
    (su : S ⊆ U) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (n : S.card = d+1) (x : Fits S (d+1) m h) :
    wins g d S h := by
  have r := x S (Subset.refl _) n
  by_cases hit : ∃ z ∈ S, z ∈ m S ↔ z ∉ h
  · obtain ⟨z,hz,w⟩ := hit
    have read : Reads S (S.erase z) m h := by
      intro y hy out
      have e : y = z := Classical.byContradiction fun a => out (mem_erase.mpr ⟨a,hy⟩)
      rwa [e,insert_erase hz]
    have cd : (S.erase z).card = d := by rw [card_erase_of_mem hz,n]; simp
    by_cases q : i = z
    · exact win_from_key gj su (erase_subset ..) cd
        (mem_erase.mpr ⟨by rw [← q]; exact ij.symm,hj⟩) read
    exact win_from_key gi su (erase_subset ..) cd (mem_erase.mpr ⟨q,hi⟩) read
  exfalso
  apply r
  ext z
  by_cases zs : z ∈ S
  · have := fun e => hit ⟨z,zs,e⟩
    simp only [mem_inter,zs,true_and]
    tauto
  · have ms : m S ⊆ S := (gap_iff.mp (f S su n)).1
    simp [zs,away zs ms]

theorem key_agree {r v : Finset X}
    (f : Chosen U (d+1) H m) (gl : Lifted g d m H V)
    (ts : T ⊆ V) (vu : V ⊆ U)
    (s : I ⊆ T) (n : I.card = d)
    (c : Box (project T H) I b) (q : v ⊆ I) (e : v ∪ b = T ∩ h)
    (gk : r = g I (I ∩ h)) : T ∩ r = T ∩ h := by
  subst r
  obtain ⟨_,copy,rr⟩ := gl I (s.trans ts) n (I ∩ h) inter_subset_left
  have rh := read_box f (ts.trans vu) s n c q e
  ext z
  by_cases zt : z ∈ T
  · by_cases zi : z ∈ I
    · simpa [zt,zi] using Finset.ext_iff.mp copy z
    have a := rr z (ts zt) zi
    have w := rh z zt zi
    simp only [mem_inter,zt,true_and]
    tauto
  · simp [zt]

theorem lock_room (f : Chosen U (d+1) H m)
    (gi : Anchored g d m i U) (gj : Anchored g d m j U)
    (su : S ⊆ U) (ij : i ≠ j) (et : T = (S.erase i).erase j)
    (room : d ≤ S.card) (x : Fits S (d+1) m h) (fail : ¬wins g d S h)
    (li : i ∈ S → ∃ J ⊆ S.erase i, J.card = d ∧ J ∩ h = (m (insert i J)).erase i)
    (lj : j ∈ S → ∃ J ⊆ S.erase j, J.card = d ∧ J ∩ h = (m (insert j J)).erase j) :
    d ≤ T.card := by
  rw [et]
  by_cases hi : i ∈ S
  · obtain ⟨J,s,n,_⟩ := li hi
    have l : d ≤ (S.erase i).card := n ▸ card_le_card s
    by_cases hj : j ∈ S
    · have he := mem_erase.mpr ⟨ij.symm,hj⟩
      have ne : S.card ≠ d+1 := fun e => fail (short_win f gi gj su hi hj ij e x)
      rw [card_erase_of_mem he,card_erase_of_mem hi]
      rw [card_erase_of_mem hi] at l
      have := card_pos.mpr ⟨i,hi⟩
      omega
    rwa [erase_eq_of_notMem (away hj (erase_subset ..))]
  rw [erase_eq_of_notMem hi]
  by_cases hj : j ∈ S
  · obtain ⟨J,s,n,_⟩ := lj hj
    rw [← n]
    exact card_le_card s
  rwa [erase_eq_of_notMem hj]

theorem get_bad (f : Chosen U (d+1) H m)
    (gl : Lifted g d m H V)
    (su : S ⊆ U) (et : T = (S.erase i).erase j)
    (tv : T ⊆ V) (vu : V ⊆ U)
    (room : d ≤ T.card) (x : Fits S (d+1) m h) (fail : ¬wins g d S h)
    (mx : MaximalSize V (d+1) (project V H))
    (li : i ∈ S → ∃ J ⊆ S.erase i, J.card = d ∧ J ∩ h = (m (insert i J)).erase i)
    (lj : j ∈ S → ∃ J ⊆ S.erase j, J.card = d ∧ J ∩ h = (m (insert j J)).erase j) :
    i ∈ S ∧ j ∈ S ∧ ∃ b ∈ project S H,
      T ∩ (S ∩ h) = T ∩ b ∧ (i ∈ S ∩ h ↔ i ∉ b) ∧ (j ∈ S ∩ h ↔ j ∉ b) ∧
      ∀ a ∈ insert (S ∩ h) (project S H), T ∩ a = T ∩ (S ∩ h) → a = S ∩ h ∨ a = b := by
  have ts : T ⊆ S := et ▸ (erase_subset j _).trans (erase_subset i S)
  have et' : T = (S.erase j).erase i := et.trans erase_right_comm
  obtain ⟨I,s,n,w⟩ := read_sample f vu mx gl tv room
    (h := h) (fun J q l => x J (q.trans ts) l)
  let b := S ∩ g I (I ∩ h)
  have gb := (gl I (s.trans tv) n (I ∩ h) inter_subset_left).1
  have hb : b ∈ project S H := mem_image.mpr ⟨_,gb,rfl⟩
  have m0 := sub_chosen f su x
  have bf := m0.fits (mem_insert_of_mem hb)
  have tb : T ∩ b = T ∩ h := (trim_row ts _).trans w
  have contra : ¬(∀ z ∈ S, z ∈ b ↔ z ∈ h) := by
    intro e
    apply fail
    refine ⟨I,s.trans ts,n,?_⟩
    change b = S ∩ h
    ext z
    by_cases zs : z ∈ S
    · simp only [mem_inter,zs,true_and,e z zs]
    · simp [b,zs]
  have ci : ¬(i ∈ S → (i ∈ b ↔ i ∈ h)) :=
    fun q => contra (two_forced et' lj x bf tb q)
  have cj : ¬(j ∈ S → (j ∈ b ↔ j ∈ h)) :=
    fun q => contra (two_forced et li x bf tb q)
  have hi : i ∈ S := Classical.byContradiction fun e => ci (fun p => (e p).elim)
  have hj : j ∈ S := Classical.byContradiction fun e => cj (fun p => (e p).elim)
  refine ⟨hi,hj,b,hb,(trim_row ts h).trans tb.symm,?_,?_,?_⟩
  · rw [mem_inter]; tauto
  · rw [mem_inter]; tauto
  intro a ha at'
  have own : a ⊆ S := by
    rcases mem_insert.mp ha with e|q
    · exact e ▸ inter_subset_left
    exact mem_powerset.mp (project_sub q)
  have eq := at'.trans (trim_row ts h)
  by_cases ia : i ∈ a ↔ i ∈ h
  · left
    have e := two_forced et' lj x (m0.fits ha) eq (fun _ => ia)
    ext z
    by_cases zs : z ∈ S
    · simp [zs,e z zs]
    · simp [zs,away zs own]
  right
  have eq' := eq.trans tb.symm
  ext z
  by_cases zi : z = i
  · subst z; tauto
  by_cases zj : z = j
  · subst z
    have nej : ¬ (j ∈ a ↔ j ∈ h) :=
      fun q => ia (two_forced et li x (m0.fits ha) eq (fun _ => q) i hi)
    tauto
  by_cases zs : z ∈ S
  · exact eq_on eq' (et ▸ mem_erase.mpr ⟨zj,mem_erase.mpr ⟨zi,zs⟩⟩)
  · simp [zs,away zs own,b]

end PivotCompression

/- A parity proof of the embedded cube property, cf. Proposition 11 of
   Chalopin, Chepoi, Moran and Warmuth, ICALP 2019. -/

namespace PivotCompression
open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {U : Finset X} {C D : Finset (Finset X)} {d : ℕ}

private def parityWord (D : Finset (Finset X)) (F : ↥(U.powersetCard d) → ZMod 2)
    (x : Finset X) : ZMod 2 :=
  ∑ J, if J.val ∩ x ∈ gaps D J.val then F J else 0

private theorem parityWord_zero (F : ↥(U.powersetCard d) → ZMod 2)
    {x : Finset X} (hx : x ∈ D) : parityWord D F x = 0 := by
  apply sum_eq_zero
  intro J _
  exact ite_eq_right (fun h => (gap_iff.mp h).2 x hx rfl)

/-- Summing a word over an I-cube recovers exactly its I-coefficient. -/
private theorem parityWord_cube (b : MaximalSize U d D)
    (F : ↥(U.powersetCard d) → ZMod 2) (I : ↥(U.powersetCard d))
    (r : Finset X) (hr : Disjoint I.val r) :
    ∑ v ∈ I.val.powerset, parityWord D F (v ∪ r) = F I := by
  obtain ⟨si,ni⟩ := mem_powersetCard.mp I.property
  unfold parityWord
  rw [sum_comm, sum_eq_single I]
  · obtain ⟨w,ew⟩ := card_eq_one.mp (b.sharp.2.2.1 _ si ni)
    have ws : w ⊆ I.val := (gap_iff.mp (ew.symm ▸ mem_singleton_self w : w ∈ gaps D I.val)).1
    have eq (v) (hv : v ∈ I.val.powerset) : I.val ∩ (v ∪ r) = v := by
      rw [inter_union_distrib_left, inter_eq_right.mpr (mem_powerset.mp hv),
        disjoint_iff_inter_eq_empty.mp hr, union_empty]
    calc
      _ = ∑ v ∈ I.val.powerset, if v = w then F I else 0 := by
        refine sum_congr rfl fun v hv => ?_
        simp only [eq v hv, ew, mem_singleton]
      _ = F I := by rw [sum_ite_eq', ite_eq_left (mem_powerset.mpr ws)]
  · intro J _ ne
    have nj := (mem_powersetCard.mp J.property).2
    have ns : ¬ I.val ⊆ J.val := fun s =>
      ne (Subtype.ext (eq_of_subset_of_card_le s (by omega)).symm)
    obtain ⟨i,hi,hj⟩ := not_subset.mp ns
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase i I.val), ← sum_add_distrib]
    apply sum_eq_zero
    intro v _
    have eq : J.val ∩ (insert i v ∪ r) = J.val ∩ (v ∪ r) := by
      ext y
      by_cases h : y = i
      · simp [h,hj]
      · simp [h]
    rw [eq]
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
  · simp

private theorem parityWord_card (a : MaximalSize U (d+1) C) (b : MaximalSize U d D)
    (dc : D ⊆ C) : (C \ D).card = (U.powersetCard d).card := by
  have s : small U d ⊆ small U (d+1) := by
    intro I hi
    obtain ⟨su,hu⟩ := mem_small.mp hi
    exact mem_small.mpr ⟨su,by omega⟩
  have e : small U (d+1) \ small U d = U.powersetCard d := by
    ext I
    simp only [mem_sdiff,mem_small,mem_powersetCard]
    constructor
    · rintro ⟨⟨h,t⟩,ne⟩
      have nl : ¬ I.card < d := fun g => ne ⟨h,g⟩
      exact ⟨h,by omega⟩
    · rintro ⟨h,t⟩
      exact ⟨⟨h,by omega⟩, fun lt => by have := lt.2; omega⟩
  rw [← e, card_sdiff_of_subset s, card_sdiff_of_subset dc, a.2, b.2]

theorem source {x : Finset X} (a : MaximalSize U (d+1) C) (b : MaximalSize U d D)
    (dc : D ⊆ C) (_room : d ≤ U.card) (xc : x ∈ C) (xd : x ∉ D) :
    ∃ I ⊆ U, I.card = d ∧ I ∩ x ∈ gaps D I ∧ ∃ r, Box C I r ∧ ∃ v ⊆ I, v ∪ r = x := by
  let A := U.powersetCard d
  let B := C \ D
  let op : (↥A → ZMod 2) → (↥B → ZMod 2) := fun F v => parityWord D F v.val
  have inj : Function.Injective op := by
    intro F G eq
    funext I
    obtain ⟨si,ni⟩ := mem_powersetCard.mp I.property
    obtain ⟨r,hr⟩ := a.rich I.val si ni
    rw [← parityWord_cube b F I r hr.1, ← parityWord_cube b G I r hr.1]
    refine sum_congr rfl fun v hv => ?_
    by_cases h : v ∪ r ∈ D
    · rw [parityWord_zero F h, parityWord_zero G h]
    exact congrFun eq ⟨v ∪ r,mem_sdiff.mpr ⟨hr.2 v (mem_powerset.mp hv),h⟩⟩
  have onto : Function.Surjective op := by
    refine ((Fintype.bijective_iff_injective_and_card op).mpr ⟨inj,?_⟩).2
    have card : B.card = A.card := parityWord_card a b dc
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, card]
  obtain ⟨F,hF⟩ := onto (fun v => if v.val = x then 1 else 0)
  have dx (v : Finset X) (hv : v ∈ C) :
      parityWord D F v = if v = x then 1 else 0 := by
    by_cases h : v ∈ D
    · rw [parityWord_zero F h, ite_eq_right (fun e : v = x => xd (e ▸ h))]
    exact congrFun hF ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩
  have nonzero : parityWord D F x ≠ 0 := by rw [dx x xc, ite_eq_left rfl]; exact one_ne_zero
  obtain ⟨I,_,hi⟩ := exists_ne_zero_of_sum_ne_zero nonzero
  have gap : I.val ∩ x ∈ gaps D I.val := by_contra fun h => hi (ite_eq_right h)
  have nz : F I ≠ 0 := by rwa [ite_eq_left gap] at hi
  obtain ⟨si,ni⟩ := mem_powersetCard.mp I.property
  obtain ⟨r,hr⟩ := a.rich I.val si ni
  refine ⟨I.val,si,ni,gap,r,hr,?_⟩
  by_contra! none
  apply nz
  rw [← parityWord_cube b F I r hr.1]
  exact sum_eq_zero fun v hv => (dx _ (hr.2 v (mem_powerset.mp hv))).trans
    (ite_eq_right (none v (mem_powerset.mp hv)))

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

variable {g : Finset X → Finset X → Finset X}
  {x y b L v : Finset X} {W B : Finset (Finset X)} {k : X}

theorem lift_edge (f : Chosen U (d+1) H m)
    (gl : Lifted g d m H V)
    (tv : T ⊆ V) (vu : V ⊆ U)
    (room : d ≤ T.card) (mt : MaximalSize T (d+1) (project T H))
    (hx : T ∩ h ∈ project T H) (hy : y ∈ project T H)
    (dif : T ∩ h ≠ y) (same : (T ∩ h).erase k = y.erase k) :
    ∃ I ⊆ T, I.card = d ∧ k ∈ I ∧
      T ∩ g I (I ∩ h) = T ∩ h ∧ T ∩ g I (I ∩ y) = y ∧
      V.erase k ∩ g I (I ∩ h) = V.erase k ∩ g I (I ∩ y) := by
  obtain ⟨I,s,n,ki,b,c,v,q,e⟩ := grow_edge mt room hx hy dif same
  have sy := mt.1.owned hy
  have ey : I ∩ y ∪ b = T ∩ y := by
    rw [inter_eq_right.mpr sy]
    ext z
    by_cases zl : z ∈ I
    · have nb : z ∉ b := fun a => disjoint_left.mp c.1 zl a
      simp [zl,nb]
    have zk : z ≠ k := fun t => zl (t.symm ▸ ki)
    have t := Finset.ext_iff.mp same z
    rw [← e] at t
    simpa [zk,zl,away zl q] using t
  have gx := key_agree f gl tv vu s n c q e rfl
  have gy := key_agree f gl tv vu s n c inter_subset_left ey rfl
  rw [inter_eq_right.mpr sy] at gy
  refine ⟨I,s,n,ki,gx,gy,?_⟩
  have rx := (gl I (s.trans tv) n (I ∩ h) inter_subset_left).2.2
  have ry := (gl I (s.trans tv) n (I ∩ y) inter_subset_left).2.2
  ext z
  by_cases zv : z ∈ V.erase k
  · simp only [mem_inter,zv,true_and]
    obtain ⟨zk,hz⟩ := mem_erase.mp zv
    by_cases zi : z ∈ I
    · have a := Finset.ext_iff.mp gx z
      have b := Finset.ext_iff.mp gy z
      have u := Finset.ext_iff.mp same z
      simp [s zi,zk] at a b u
      tauto
    have p := rx z hz zi
    have t := ry z hz zi
    tauto
  simp only [mem_inter,zv,false_and]

theorem force_wrong (f : Chosen S (d+1) W m) (mt : W ⊆ S.powerset)
    (et : T = (S.erase i).erase j) (x : Fits S (d+1) m h)
    (lj : j ∈ S → ∃ J ⊆ S.erase j, J.card = d ∧ J ∩ h = (m (insert j J)).erase j)
    (hb : b ∈ W) (tb : T ∩ b = T ∩ h) (ne : b ≠ S ∩ h) :
    i ∈ b ↔ i ∉ h := by
  have ci : ¬ (i ∈ b ↔ i ∈ h) := by
    intro e
    have u := two_forced (et.trans erase_right_comm) lj x (f.fits hb) tb (fun _ => e)
    apply ne
    ext z
    by_cases zs : z ∈ S
    · simp [zs,u z zs]
    simp [zs,away zs (mem_powerset.mp (mt hb))]
  tauto

theorem same_if_out (it : i ∉ T)
    (notin : y ∉ twin i T (project (insert i T) W))
    (ha : a ∈ W) (hb : b ∈ W) (ta : T ∩ a = y) (tb : T ∩ b = y) :
    i ∈ a ↔ i ∈ b := by
  by_contra bad
  exact notin (both_bits it ha hb ta tb (by tauto))

theorem wrong_missing
    (f : Chosen S (d+1+1) W m) (x : Fits S (d+1+1) m h)
    (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (et : T = (S.erase i).erase j)
    (lt : L ⊆ T) (n : L.card = d)
    (gap : L ∩ m (insert j (insert i L)) = L ∩ (T ∩ h))
    (tag : j ∈ m (insert j (insert i L)) ↔ j ∈ h)
    (ha : a ∈ W) (eq : L ∩ a = L ∩ (T ∩ h)) (ja : j ∈ a ↔ j ∈ h)
    (ia : i ∈ a ↔ i ∉ h) : False := by
  have it : i ∉ T := et ▸ away (notMem_erase i S) (erase_subset ..)
  have jt : j ∉ T := et ▸ notMem_erase _ _
  have ts : T ⊆ S := et ▸ (erase_subset j _).trans (erase_subset i S)
  have ls := lt.trans ts
  have ml : L ∩ m (insert j (insert i L)) = L ∩ h := gap.trans (trim_row lt h)
  have la := eq.trans (trim_row lt h)
  have ji : j ∉ insert i L := by simp [ij.symm,away jt lt]
  have size : (insert j (insert i L)).card = d+1+1 := by
    rw [card_insert_of_notMem ji,card_insert_of_notMem (away it lt),n]
  have sub := insert_subset hj (insert_subset hi ls)
  have ms := (gap_iff.mp (f _ sub size)).1
  have imp : ∀ r : Finset X, Fits S (d+1+1) m r → L ∩ r = L ∩ h →
      (j ∈ r ↔ j ∈ h) → ¬ (i ∈ r ↔ i ∈ m (insert j (insert i L))) := by
    intro r ok er jr hr
    apply ok _ sub size
    ext z
    by_cases zj : z = j
    · subst z
      simpa only [mem_inter,mem_insert_self,true_and] using jr.trans tag.symm
    by_cases zi : z = i
    · subst z
      simpa [ij] using hr
    by_cases zl : z ∈ L
    · simpa [zl] using eq_on (er.trans ml.symm) zl
    have q : z ∉ insert j (insert i L) := by simp [zj,zi,zl]
    simp only [mem_inter,q,away q ms,false_and]
  have u := imp h x rfl Iff.rfl
  have r := imp a (f.fits ha) la ja
  tauto

end PivotCompression

namespace PivotCompression
open Finset GapFaces
open scoped Classical

namespace Xfer

variable {X : Type*} [DecidableEq X] {U V T : Finset X} {d : ℕ} {i k : X}
  {H A C : Finset (Finset X)} {x : Finset X}

theorem proj_mono (s : A ⊆ C) (T : Finset X) : project T A ⊆ project T C :=
  image_mono _ s

/-- Projecting before taking both extensions can only create new edges. -/
theorem twin_incl (hi : i ∉ U) (_s : V ⊆ U) :
    project V (twin i U H) ⊆ twin i V (project (insert i V) H) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨sv,hv,ev⟩ := mem_twin.mp hv
  refine mem_twin.mpr ⟨inter_subset_left,mem_image.mpr ⟨v,hv,?_⟩,
    mem_image.mpr ⟨insert i v,ev,inter_both i V v⟩⟩
  rw [insert_inter_of_notMem (away hi sv)]

theorem lift_max (low : Low U d C) (s : A ⊆ C) (m : MaximalSize U d A) :
    MaximalSize U d C :=
  ⟨low, le_antisymm low.sauer (m.2.ge.trans (card_le_card s))⟩

theorem deficit_collide (low : Low U d C) (ne : ¬ MaximalSize U d C)
    (s : A ⊆ C) (near : (small U d).card ≤ A.card + 1) : A = C := by
  have lt : C.card < (small U d).card :=
    lt_of_le_of_ne low.sauer (fun h => ne ⟨low,h⟩)
  exact eq_of_subset_of_card_le s (by omega)

theorem proj_twin_max (lo : Low (insert i U) (d+1) H) (hi : i ∉ U)
    (tv : T ⊆ U) (mx : MaximalSize U d (twin i U H)) :
    MaximalSize T d (twin i T (project (insert i T) H)) := by
  have l := Low.twin (away hi tv) (lo.project (insert_subset_insert i tv))
  exact lift_max l (twin_incl hi tv) (mx.project tv)

/-- If the one-row deficit survives on T but disappears on deleting k
    from T, then deleting k already removes the deficit on U. -/
theorem forget (lo : Low U (d+1) H) (near : (small U (d+1)).card ≤ H.card + 1)
    (sub : T ⊆ U) (kt : k ∈ T)
    (loss : ¬ MaximalSize T (d+1) (project T H))
    (full : MaximalSize (T.erase k) (d+1) (project (T.erase k) H)) :
    MaximalSize (U.erase k) (d+1) (project (U.erase k) H) := by
  by_contra bad
  have ku := sub kt
  have h : Low (insert k (U.erase k)) (d+1) H := by rwa [insert_erase ku]
  have g := lo.project (erase_subset k U)
  have miss : (project (U.erase k) H).card < (small (U.erase k) (d+1)).card :=
    lt_of_le_of_ne g.sauer (fun e => bad ⟨g,e⟩)
  have edge : MaximalSize (U.erase k) d (twin k (U.erase k) H) := by
    rw [← insert_erase ku, small_card (notMem_erase k U),
      split_card (notMem_erase k U) h.1] at near
    have l := Low.twin (notMem_erase k U) h
    exact ⟨l,le_antisymm l.sauer (by omega)⟩
  have sub' := erase_subset_erase k sub
  have m := proj_twin_max h (notMem_erase k U) sub' edge
  rw [insert_erase kt] at m
  have t : Low (insert k (T.erase k)) (d+1) (project T H) := by
    rw [insert_erase kt]
    exact lo.project sub
  apply loss
  refine ⟨lo.project sub,?_⟩
  rw [split_card (notMem_erase k T) t.1, project_project (erase_subset k T),
    full.2,m.2, ← small_card (notMem_erase k T), insert_erase kt]

theorem gap_one (h : MaximalSize T d (insert x A)) (xA : x ∉ A) :
    Low T d A ∧ ¬ MaximalSize T d A := by
  refine ⟨h.1.restrict (subset_insert ..), fun ma => ?_⟩
  have eq := h.2
  rw [card_insert_of_notMem xA,ma.2] at eq
  omega

theorem project_insert (h : MaximalSize T d (insert x A)) (kt : k ∈ T)
    (hx : x.erase k ∈ project (T.erase k) A) :
    MaximalSize (T.erase k) d (project (T.erase k) A) := by
  have m := h.project (erase_subset k T)
  have s : x ⊆ insert k (T.erase k) := by
    rw [insert_erase kt]
    exact h.1.owned (mem_insert_self _ _)
  have e : project (T.erase k) (insert x A) = project (T.erase k) A := by
    unfold project
    rw [image_insert, inter_layer (notMem_erase k T) s]
    exact insert_eq_of_mem hx
  rwa [e] at m

theorem global_info (lo : Low U (d+1+1) H) (size : (small U (d+1+1)).card ≤ H.card + 2)
    (no : ¬ MaximalSize (U.erase i) (d+1+1) (project (U.erase i) H))
    (iu : i ∈ U) (sv : V ⊆ U.erase i) (tv : T ⊆ V)
    (ea : A = twin i V (project (insert i V) H))
    (hm : MaximalSize T (d+1) (insert x (project T A))) (hx : x ∉ project T A) :
    Low (U.erase i) (d+1) (twin i (U.erase i) H) ∧
    (small (U.erase i) (d+1)).card ≤ (twin i (U.erase i) H).card + 1 ∧
    project T (twin i (U.erase i) H) = project T A := by
  have g : Low (insert i (U.erase i)) (d+1+1) H := by rwa [insert_erase iu]
  have l := Low.twin (notMem_erase i U) g
  have pr := lo.project (erase_subset i U)
  have loss : (project (U.erase i) H).card < (small (U.erase i) (d+1+1)).card :=
    lt_of_le_of_ne pr.sauer (fun e => no ⟨pr,e⟩)
  have near : (small (U.erase i) (d+1)).card ≤ (twin i (U.erase i) H).card + 1 := by
    rw [← insert_erase iu, small_card (notMem_erase i U),
      split_card (notMem_erase i U) g.1] at size
    omega
  refine ⟨l,near,deficit_collide (gap_one hm hx).1 (gap_one hm hx).2 ?_
    (l.deficit near (tv.trans sv))⟩
  rw [ea, ← project_project tv]
  exact proj_mono (twin_incl (notMem_erase i U) sv) T

theorem drop_full (lo : Low U (d+1) H) (near : (small U (d+1)).card ≤ H.card + 1)
    (sub : T ⊆ U) (kt : k ∈ T)
    (e : project T H = project T A)
    (hm : MaximalSize T (d+1) (insert x (project T A))) (hx : x ∉ project T A)
    (h : x.erase k ∈ project (T.erase k) A) :
    MaximalSize (U.erase k) (d+1) (project (U.erase k) H) := by
  apply forget lo near sub kt
  · rw [e]
    exact (gap_one hm hx).2
  · have m := project_insert hm kt (by rwa [project_project (erase_subset k T)])
    rwa [← e, project_project (erase_subset k T)] at m

theorem combine (lo : Low (insert i U) (d+1) H) (hi : i ∉ U)
    (a : MaximalSize U (d+1) (project U H)) (b : MaximalSize U d (twin i U H)) :
    MaximalSize (insert i U) (d+1) H := by
  refine ⟨lo,?_⟩
  rw [small_card hi,split_card hi lo.1,a.2,b.2]

theorem glued (lo : Low (insert i U) (d+1) H) (hi : i ∉ U)
    (tv : T ⊆ U)
    (a : MaximalSize T (d+1) (project T H))
    (b : MaximalSize T d (project T (twin i U H))) :
    MaximalSize (insert i T) (d+1) (project (insert i T) H) := by
  have l := lo.project (insert_subset_insert i tv)
  have it := away hi tv
  apply combine l it
  · rwa [project_project (subset_insert i T)]
  · exact lift_max (Low.twin it l) (twin_incl hi tv) b

theorem cut_mem (kt : k ∈ T) (h : x ∈ project T H) :
    x.erase k ∈ project (T.erase k) H := by
  have s : x ⊆ insert k (T.erase k) := by
    rw [insert_erase kt]
    exact mem_powerset.mp (project_sub h)
  rw [← project_project (H := H) (erase_subset k T)]
  exact mem_image.mpr ⟨x,h,inter_layer (notMem_erase k T) s⟩

end Xfer

open Xfer

/-- Exchange a missing face between the two one-row-deficient directions.
The j-twin gains its last row on dropping k. Thus the i-twin must keep
its deficit, even if k is dropped before forming that twin. -/
theorem exchange {X : Type*} [DecidableEq X] {U V S T x y : Finset X} {d : ℕ}
    {i j k : X} {H Bi Bj : Finset (Finset X)}
    (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (su : S ⊆ U) (is' : i ∈ S) (js : j ∈ S) (ij : i ≠ j)
    (ev : V = (U.erase i).erase j) (et : T = (S.erase i).erase j) (kt : k ∈ T)
    (mx : MaximalSize V (d+1) (project V H))
    (ei : Bi = twin i V (project (insert i V) H))
    (ej : Bj = twin j V (project (insert j V) H))
    (mi : MaximalSize T d (insert x (project T Bi))) (xi : x ∉ project T Bi)
    (mj : MaximalSize T d (insert x (project T Bj))) (xj : x ∉ project T Bj)
    (yb : y ∈ project T Bj) (_dif : x ≠ y) (same : x.erase k = y.erase k) :
    x.erase k ∉ project (T.erase k) (twin i (V.erase k) (project (insert i (V.erase k)) H))
    ∧ y ∉ project T Bi := by
  cases d with
  | zero => exact (lt_irrefl _ p).elim
  | succ d =>
    have iu := su is'
    have ju := su js
    have tv : T ⊆ V := by rw [et,ev]; exact erase_subset_erase _ (erase_subset_erase _ su)
    have vi : V ⊆ U.erase i := by rw [ev]; exact erase_subset ..
    have vj : V ⊆ U.erase j := by rw [ev, erase_right_comm]; exact erase_subset ..
    have kv := tv kt
    have ku := (mem_erase.mp (vi kv)).2
    have ki := (mem_erase.mp (vi kv)).1
    have kj := (mem_erase.mp (vj kv)).1
    have iw : insert i (V.erase k) = (U.erase j).erase k := by
      rw [ev, erase_right_comm (s := U) (a := i) (b := j),
        erase_right_comm (s := U.erase j) (a := i) (b := k)]
      exact insert_erase (mem_erase.mpr ⟨ki.symm,mem_erase.mpr ⟨ij,iu⟩⟩)
    have jw : insert j ((U.erase j).erase k) = U.erase k := by
      rw [erase_right_comm (s := U) (a := j) (b := k)]
      exact insert_erase (mem_erase.mpr ⟨kj.symm,ju⟩)
    obtain ⟨lj,nj,aj⟩ := global_info lo size (no j ju) ju vj tv ej mj xj
    obtain ⟨li,ni,ai⟩ := global_info lo size (no i iu) iu vi tv ei mi xi
    have xe : x.erase k ∈ project (T.erase k) Bj := by rw [same]; exact cut_mem kt yb
    have mj' := drop_full lj nj (tv.trans vj) kt aj mj xj xe
    have bad : ¬ MaximalSize (insert i (V.erase k)) (d+1+1)
        (project (insert i (V.erase k)) H) := by
      rw [iw]
      intro top
      have lj' : Low (insert j (U.erase j)) (d+1+1) H := by rwa [insert_erase ju]
      have m := glued lj' (notMem_erase j U) (erase_subset k (U.erase j)) top mj'
      rw [jw] at m
      exact no k ku m
    let Y := V.erase k
    let L := twin i Y (project (insert i Y) H)
    have yi : Y ⊆ U.erase i := (erase_subset k V).trans vi
    have ey : insert i Y ⊆ U := insert_subset iu (yi.trans (erase_subset ..))
    have hy : i ∉ Y := away (notMem_erase i U) yi
    have lL : Low Y (d+1) L := Low.twin hy (lo.project ey)
    have badL : ¬ MaximalSize Y (d+1) L := by
      intro hh
      apply bad
      apply combine (lo.project ey) hy _ hh
      rw [project_project (subset_insert i Y)]
      have m := mx.project (erase_subset k V)
      rwa [project_project (erase_subset k V)] at m
    have subL : project Y (twin i (U.erase i) H) ⊆ L :=
      twin_incl (notMem_erase i U) yi
    have eqL : project Y (twin i (U.erase i) H) = L :=
      deficit_collide lL badL subL (li.deficit ni yi)
    have lost : x.erase k ∉ project (T.erase k) Bi := by
      intro h
      have m := drop_full li ni (tv.trans vi) kt ai mi xi h
      have s : Y ⊆ (U.erase i).erase k := erase_subset_erase _ vi
      have old := m.project s
      rw [project_project s,eqL] at old
      exact badL old
    constructor
    · change x.erase k ∉ project (T.erase k) L
      rw [← eqL, project_project (show T.erase k ⊆ Y from erase_subset_erase k tv),
        ← project_project (erase_subset k T), ai, project_project (erase_subset k T)]
      exact lost
    · intro h
      apply lost
      rw [same]
      exact cut_mem kt h

end PivotCompression

namespace PivotCompression
open Finset GapFaces Xfer
open scoped Classical

variable {X : Type*} [DecidableEq X] {U V S T x : Finset X} {d : ℕ}
  {i j : X} {H Bi W : Finset (Finset X)}

/-- Every actual edge family loses at most one row, even on smaller domains. -/
theorem near_twin (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (iu : i ∈ U) (tu : T ⊆ U.erase i) :
    (small T d).card ≤ (project T (twin i (U.erase i) H)).card + 1 := by
  cases d with
  | zero => exact (lt_irrefl _ p).elim
  | succ d =>
    have h : Low (insert i (U.erase i)) (d+1+1) H := by rwa [insert_erase iu]
    have l := Low.twin (notMem_erase i U) h
    have pr := lo.project (erase_subset i U)
    have loss : (project (U.erase i) H).card < (small (U.erase i) (d+1+1)).card :=
      lt_of_le_of_ne pr.sauer (fun e => no i iu ⟨pr,e⟩)
    refine l.deficit ?_ tu
    rw [← insert_erase iu,small_card (notMem_erase i U),
      split_card (notMem_erase i U) h.1] at size
    omega

theorem delete_nonmax (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (su : S ⊆ U) (hi : i ∈ S)
    (sizeS : (small S (d+1)).card = (project S H).card + 2) :
    ¬ MaximalSize (S.erase i) (d+1) (project (S.erase i) (project S H)) := by
  intro m
  have t := erase_subset_erase i su
  have n := near_twin lo size no p (su hi) t
  have sub := twin_incl (H := H) (notMem_erase i U) t
  rw [insert_erase hi] at sub
  have c := card_le_card sub
  have h : project S H ⊆ (insert i (S.erase i)).powerset := by
    rw [insert_erase hi]
    exact project_sub
  have e : (small S (d+1)).card = (small (S.erase i) (d+1)).card +
      (small (S.erase i) d).card := by
    simpa only [insert_erase hi] using small_card (k := d) (notMem_erase i S)
  rw [e,split_card (notMem_erase i S) h,m.2] at sizeS
  omega

theorem localMax (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (su : S ⊆ U) (is' : i ∈ S) (_js : j ∈ S) (_ij : i ≠ j)
    (ev : V = (U.erase i).erase j) (et : T = (S.erase i).erase j)
    (_mx : MaximalSize V (d+1) (project V H))
    (ei : Bi = twin i V (project (insert i V) H))
    (w : project S H ⊆ W) (lw : Low S (d+1) W)
    (_smx : MaximalSize (S.erase j) (d+1) (project (S.erase j) W))
    (hx : x ∈ twin i T (project (insert i T) W)) (nx : x ∉ project T Bi) :
    insert x (project T Bi) = twin i T (project (insert i T) W) ∧
    MaximalSize T d (insert x (project T Bi)) := by
  have tv : T ⊆ V := by rw [et,ev]; exact erase_subset_erase _ (erase_subset_erase _ su)
  have vi : V ⊆ U.erase i := by rw [ev]; exact erase_subset ..
  have ts : T ⊆ S.erase i := by rw [et]; exact erase_subset ..
  have ic : insert i T ⊆ S := insert_subset is' (ts.trans (erase_subset ..))
  have n := near_twin lo size no p (su is') (tv.trans vi)
  have inc : project T (twin i (U.erase i) H) ⊆ project T Bi := by
    rw [ei, ← project_project tv]
    exact proj_mono (twin_incl (notMem_erase i U) vi) T
  have cap := n.trans (Nat.add_le_add_right (card_le_card inc) 1)
  have low := Low.twin (away (notMem_erase i S) ts) (lw.project ic)
  have s : project T Bi ⊆ twin i T (project (insert i T) W) := by
    have old := twin_incl (H := project (insert i V) H) (away (notMem_erase i U) vi) tv
    rw [project_project (insert_subset_insert i tv)] at old
    have h := proj_mono w (insert i T)
    rw [project_project ic] at h
    rw [ei]
    intro a ha
    obtain ⟨at',l,r⟩ := mem_twin.mp (old ha)
    exact mem_twin.mpr ⟨at', h l,h r⟩
  have sub := insert_subset hx s
  have eq := eq_of_subset_of_card_le sub (low.sauer.trans
    ((card_insert_of_notMem nx).symm ▸ cap))
  refine ⟨eq,low.restrict sub,le_antisymm (low.restrict sub).sauer ?_⟩
  rwa [card_insert_of_notMem nx]

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

variable {g : Finset X → Finset X → Finset X}
  {x y b L v : Finset X} {W B Bi Bj D : Finset (Finset X)} {k : X}

theorem one_fails
    (f : Chosen S 2 W m) (su : S ⊆ U) (hi : i ∈ S)
    (et : T = (S.erase i).erase j)
    (gi : Anchored g 1 m i U) (fail : ¬wins g 1 S h)
    (mi : MaximalSize T 1 (twin i T (project (insert i T) W)))
    (xi : T ∩ h ∈ twin i T (project (insert i T) W)) :
    j ∈ m (insert j ({i} : Finset X)) ↔ j ∈ h := by
  obtain ⟨L,s,n,b,c,v,q,e⟩ := MaximalSize.through (d:=0) mi (Nat.zero_le _) xi
  have p := fail_key f su hi et gi fail s n c q e
  simpa only [card_eq_zero.mp n, insert_empty_eq] using p

theorem rank_one
    (f : Chosen S 2 W m) (su : S ⊆ U) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (et : T = (S.erase i).erase j)
    (gi : Anchored g 1 m i U) (gj : Anchored g 1 m j U)
    (fail : ¬wins g 1 S h) (fh : Fits S 2 m h)
    (mi : MaximalSize T 1 (twin i T (project (insert i T) W)))
    (xi : T ∩ h ∈ twin i T (project (insert i T) W))
    (mj : MaximalSize T 1 (twin j T (project (insert j T) W)))
    (xj : T ∩ h ∈ twin j T (project (insert j T) W)) : False := by
  have a := one_fails f su hi et gi fail mi xi
  have b := one_fails f su hj (et.trans erase_right_comm) gj fail mj xj
  rw [show (insert i ({j} : Finset X)) = insert j ({i} : Finset X) from pair_comm ..] at b
  have t := insert_subset hj (singleton_subset_iff.mpr hi)
  have size : (insert j ({i} : Finset X)).card = 2 := by simp [ij.symm]
  apply fh _ t size
  have s := (gap_iff.mp (f _ t size)).1
  ext z
  by_cases q : z ∈ insert j ({i} : Finset X)
  · simp only [mem_inter,q,true_and]
    rcases mem_insert.mp q with e|e
    · exact e ▸ a.symm
    · exact (mem_singleton.mp e) ▸ b.symm
  simp only [mem_inter,q,away q s,false_and]

theorem rank_many
    (lo : Low U (d+2+1) H) (size : (small U (d+2+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+2+1) (project (U.erase l) H))
    (f : Chosen U (d+2+1) H m)
    (su : S ⊆ U) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ev : V = (U.erase i).erase j) (et : T = (S.erase i).erase j)
    (mx : MaximalSize V (d+2+1) (project V H))
    (ei : Bi = twin i V (project (insert i V) H))
    (ej : Bj = twin j V (project (insert j V) H))
    (mi : MaximalSize T (d+2) (insert (T ∩ h) (project T Bi)))
    (xi : T ∩ h ∉ project T Bi)
    (mj : MaximalSize T (d+2) (insert (T ∩ h) (project T Bj)))
    (xj : T ∩ h ∉ project T Bj)
    (wi : insert (T ∩ h) (project T Bi) = twin i T (project (insert i T) W))
    (wj : insert (T ∩ h) (project T Bj) = twin j T (project (insert j T) W))
    (sub : project S H ⊆ W) (ow : W ⊆ S.powerset)
    (fw : Chosen S (d+2+1) W m) (fh : Fits S (d+2+1) m h)
    (gl : Lifted g (d+2) m H V) (gi : Anchored g (d+2) m i U)
    (fail : ¬wins g (d+2) S h)
    (lj : j ∈ S → ∃ J ⊆ S.erase j, J.card = d+2 ∧ J ∩ h = (m (insert j J)).erase j)
    (room : d+2 ≤ T.card)
    (base : MaximalSize T (d+1) D) (db : D ⊆ project T Bi)
    (dg : ∀ L ⊆ T, L.card = d+1 → L ∩ m (insert j (insert i L)) ∈ gaps D L) :
    False := by
  have p : 0 < d+2 := Nat.succ_pos _
  have tv : T ⊆ V := by rw [ev,et]; exact erase_subset_erase _ (erase_subset_erase _ su)
  have vu : V ⊆ U := ev ▸ (erase_subset j _).trans (erase_subset i U)
  have ts : T ⊆ S := et ▸ (erase_subset j _).trans (erase_subset i S)
  have iv : i ∉ V := ev ▸ away (notMem_erase i U) (erase_subset ..)
  have it : i ∉ T := away iv tv
  have jt : j ∉ T := et ▸ notMem_erase _ _
  have mt := mx.project tv
  rw [project_project tv] at mt
  have hx := Fits.in_max_projection fh
    (show Chosen S (d+2+1) H m from fun J s r => f J (s.trans su) r) ts mt
  obtain ⟨k,kt,y,yj,dif,same⟩ :=
    get_edge (d:=d) mj (by omega) (mem_insert_self ..)
  have yb := (mem_insert.mp yj).resolve_left (Ne.symm dif)
  obtain ⟨bad,yi⟩ := exchange lo size no p su hi hj ij ev et kt mx ei ej mi xi mj xj yb dif same
  have yj' : y ∈ twin j T (project (insert j T) W) := wj ▸ yj
  have hy : y ∈ project T H := by
    rw [ej] at yb
    obtain ⟨w,hw,e⟩ := mem_image.mp yb
    have r : T ⊆ insert j V := tv.trans (subset_insert ..)
    rw [← project_project r]
    exact mem_image.mpr ⟨_,(mem_twin.mp hw).2.1,e⟩
  obtain ⟨I,s,n,_,gx,gy,eq⟩ := lift_edge f gl tv vu room mt hx hy dif same
  have ha := (gl I (s.trans tv) n (I ∩ h) inter_subset_left).1
  have hb := (gl I (s.trans tv) n (I ∩ y) inter_subset_left).1
  have ha' := sub (show S ∩ g I (I ∩ h) ∈ project S H from mem_image.mpr ⟨_,ha,rfl⟩)
  have hb' := sub (show S ∩ g I (I ∩ y) ∈ project S H from mem_image.mpr ⟨_,hb,rfl⟩)
  have ne : S ∩ g I (I ∩ h) ≠ S ∩ h := fun q => fail ⟨I,s.trans ts,n,q⟩
  have aa := force_wrong fw ow et fh lj ha' ((trim_row ts _).trans gx) ne
  simp only [mem_inter,hi,true_and] at aa
  have ab := change_one tv gx eq ha hb iv bad
  obtain ⟨r,hr,tr,jr⟩ := set_other jt yj' h
  have ni : y ∉ insert (T ∩ h) (project T Bi) := by simp [Ne.symm dif,yi]
  have ba := same_if_out it (wi ▸ ni) hr hb' tr ((trim_row ts _).trans gy)
  simp only [mem_inter,hi,true_and] at ba
  have ir := ba.trans (ab.symm.trans aa)
  obtain ⟨L,lt,nl,gap,b,c,v,q,e⟩ := source (d:=d+1) mi base (db.trans (subset_insert ..))
    (by omega) (mem_insert_self ..) (fun w => xi (db w))
  have kl := edge_bound lt c q e ni (mt.1.owned hy) same
  have tag := fail_key fw su hi et gi fail lt nl (wi ▸ c) q e
  have gapEq : L ∩ m (insert j (insert i L)) = L ∩ (T ∩ h) := by
    obtain ⟨u,hu⟩ := card_eq_one.mp (base.sharp.2.2.1 L lt nl)
    have gt := dg L lt nl
    rw [hu,mem_singleton] at gap gt
    exact gt.trans gap.symm
  have agree : L ∩ r = L ∩ (T ∩ h) := by
    rw [← trim_row lt r,tr]
    ext w
    by_cases wl : w ∈ L
    · have wk : w ≠ k := fun t => kl (t ▸ wl)
      simpa only [mem_inter,wl,true_and,mem_erase,Ne, wk, not_false_eq_true]
        using (Finset.ext_iff.mp same w).symm
    simp only [mem_inter,wl,false_and]
  exact wrong_missing fw fh hi hj ij et lt nl gapEq tag hr agree jr ir

end PivotCompression

/- We use the Sauer-count and projection lemmas of GapFaces
   from the verified MissingWordDefect proof. -/

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {U V : Finset X} {H : Finset (Finset X)}
  {d : ℕ} {i j : X}

theorem exists_pair (lo : Low U (d+1) H) (p : 0 < d) (room : d+1 ≤ U.card)
    (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ i ∈ U, ¬ MaximalSize (U.erase i) (d+1) (project (U.erase i) H)) :
    ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ MaximalSize ((U.erase i).erase j) (d+1)
      (project ((U.erase i).erase j) H) := by
  by_contra fail
  have rich : Rich U d H := by
    apply rich_of_twins p
    intro i hi
    have proj := lo.project (erase_subset i U)
    have hdef : (project (U.erase i) H).card + 1 < (small (U.erase i) (d+1)).card := by
      by_contra! smallGap
      obtain ⟨j,hj,mx⟩ := max_deletion proj p (by rw [card_erase_of_mem hi]; omega) smallGap
      rw [project_project (erase_subset j (U.erase i))] at mx
      exact fail ⟨i,hi,j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm,mx⟩
    have extLo : Low (insert i (U.erase i)) (d+1) H := by rwa [insert_erase hi]
    have twinLo := Low.twin (notMem_erase i U) extLo
    have hsize := size
    rw [← insert_erase hi, small_card (notMem_erase i U),
        split_card (notMem_erase i U) extLo.1] at hsize
    have ub := twinLo.sauer
    cases d with
    | zero => omega
    | succ d => exact (show MaximalSize _ (d+1) _ from ⟨twinLo,by omega⟩).rich
  obtain ⟨i,hi⟩ := card_pos.mp (p.trans_le (by omega : d ≤ U.card))
  have maxU : MaximalSize U (d+1) H :=
    ⟨lo,le_antisymm lo.sauer (rich.count lo.1 (by omega))⟩
  exact no i hi (maxU.project (erase_subset ..))

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {U V T : Finset X} {H : Finset (Finset X)}
  {d : ℕ} {i j : X} {a b : Finset X}

theorem splitAt (hi : i ∈ U) (hs : H ⊆ U.powerset) :
    H.card = (project (U.erase i) H).card + (twin i (U.erase i) H).card := by
  apply split_card (notMem_erase i U)
  rwa [insert_erase hi]

theorem smallAt (hi : i ∈ U) (n : ℕ) :
    (small U (n+1)).card = (small (U.erase i) (n+1)).card +
      (small (U.erase i) n).card := by
  simpa only [insert_erase hi] using small_card (k := n) (notMem_erase i U)

theorem twinLow (hi : i ∈ U) (lo : Low U (d+1) H) :
    Low (U.erase i) d (twin i (U.erase i) H) := by
  apply Low.twin (notMem_erase i U)
  rwa [insert_erase hi]

theorem twinProjectSub (hj : j ∈ U) (ne : i ≠ j) :
    project ((U.erase i).erase j) (twin j (U.erase j) H) ⊆
    twin j ((U.erase i).erase j) (project (U.erase i) H) := by
  have s : j ∈ U.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨sb,v,w⟩ := mem_twin.mp hb
  refine mem_twin.mpr ⟨inter_subset_left,?_,?_⟩
  · have t : insert j ((U.erase i).erase j) ∩ b = (U.erase i).erase j ∩ b :=
      insert_inter_of_notMem (away (notMem_erase j U) sb)
    rw [insert_erase s] at t
    exact mem_image.mpr ⟨b,v,t⟩
  · have t := inter_both j ((U.erase i).erase j) b
    rw [insert_erase s] at t
    exact mem_image.mpr ⟨_,w,t⟩

theorem diagonal_missing (hj : j ∈ U) (ne : i ≠ j)
    (ha : a ∈ H) (hb : b ∈ H)
    (same : (U.erase i).erase j ∩ a = (U.erase i).erase j ∩ b)
    (di : i ∈ a ↔ i ∉ b) (dj : j ∈ a ↔ j ∉ b)
    (pairOnly : ∀ r ∈ H, (U.erase i).erase j ∩ r = (U.erase i).erase j ∩ a → r=a ∨ r=b) :
    (U.erase i).erase j ∩ a ∈ twin j ((U.erase i).erase j) (project (U.erase i) H) ∧
    (U.erase i).erase j ∩ a ∉ project ((U.erase i).erase j) (twin j (U.erase j) H) := by
  have s : j ∈ U.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  let V := (U.erase i).erase j
  have pick0 : ∀ r ∈ H, j ∉ r → V ∩ r ∈ project (U.erase i) H := by
    intro r hr jr
    refine mem_image.mpr ⟨r,hr,?_⟩
    have e : insert j V ∩ r = V ∩ r := insert_inter_of_notMem jr
    rwa [show insert j V = U.erase i from insert_erase s] at e
  have pick1 : ∀ r ∈ H, j ∈ r → insert j (V ∩ r) ∈ project (U.erase i) H := by
    intro r hr jr
    refine mem_image.mpr ⟨r,hr,?_⟩
    have e := inter_both j V r
    rwa [show insert j V = U.erase i from insert_erase s,insert_eq_of_mem jr] at e
  constructor
  · refine mem_twin.mpr ⟨inter_subset_left,?_,?_⟩
    · by_cases h : j ∈ a
      · rw [same]
        exact pick0 b hb (dj.mp h)
      exact pick0 a ha h
    · by_cases h : j ∈ a
      · exact pick1 a ha h
      rw [same]
      exact pick1 b hb (by by_contra h'; exact h (dj.mpr h'))
  intro h
  obtain ⟨r,hr,eq⟩ := mem_image.mp h
  change V ∩ r = V ∩ a at eq
  obtain ⟨sr,one,two⟩ := mem_twin.mp hr
  have ez : V ∩ insert j r = V ∩ r := by
    ext z
    by_cases e : z = j
    · subst z; simp [V]
    simp [e]
  have ha' := pairOnly r one eq
  have hb' := pairOnly _ two (ez.trans eq)
  have jr := away (notMem_erase j U) sr
  have jr' := mem_insert_self j r
  have ir : i ∈ insert j r ↔ i ∈ r := by simp [ne]
  rcases ha' with h|h <;> rcases hb' with k|k <;> rw [k] at ir jr' <;>
    rw [h] at ir jr <;> tauto

theorem twin_gap_le (lo : Low U (d+1) H) (p : 0 < d) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1) (project ((U.erase i).erase j) H)) :
    (small (U.erase i) (d+1)).card - (project (U.erase i) H).card +
    ((small (U.erase j) (d+1)).card - (project (U.erase j) H).card) +
    (twin j ((U.erase i).erase j) (project (U.erase i) H)).card +
    ((small ((U.erase i).erase j) (d-1)).card -
      (twin i ((U.erase i).erase j) (twin j (U.erase j) H)).card) ≤
    ((small U (d+1)).card - H.card) +
    (project ((U.erase i).erase j) (twin j (U.erase j) H)).card := by
  have hji : j ∈ U.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have hij : i ∈ U.erase j := mem_erase.mpr ⟨ne,hi⟩
  have ll := lo.project (erase_subset i U)
  have bl := ll.sauer
  have br := (lo.project (erase_subset j U)).sauer
  have hpi := splitAt hji ll.1
  rw [project_project (erase_subset j (U.erase i))] at hpi
  have hs := splitAt hj lo.1
  have tlo := twinLow hj lo
  have ts := splitAt hij tlo.1
  have sw : (U.erase j).erase i = (U.erase i).erase j := by ext; simp; tauto
  rw [sw] at ts
  have hu := smallAt hj d
  have hv := smallAt hji d
  have hvx := mx.2
  cases d with
  | zero => omega
  | succ d =>
    have sa := (twinLow hij tlo).sauer
    have sv := smallAt hij d
    rw [sw] at sa sv
    simp only [Nat.add_sub_cancel]
    omega

theorem diagonal_bound (lo : Low U (d+1) H) (p : 0 < d) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1) (project ((U.erase i).erase j) H))
    (ha : a ∈ H) (hb : b ∈ H)
    (same : (U.erase i).erase j ∩ a = (U.erase i).erase j ∩ b)
    (di : i ∈ a ↔ i ∉ b) (dj : j ∈ a ↔ j ∉ b)
    (pairOnly : ∀ r ∈ H, (U.erase i).erase j ∩ r = (U.erase i).erase j ∩ a → r=a ∨ r=b) :
    (small (U.erase i) (d+1)).card - (project (U.erase i) H).card +
    ((small (U.erase j) (d+1)).card - (project (U.erase j) H).card) + 1 ≤
    (small U (d+1)).card - H.card := by
  obtain ⟨hin,hout⟩ := diagonal_missing hj ne ha hb same di dj pairOnly
  have hsub := twinProjectSub (H := H) hj ne
  have lt := card_lt_card (show project ((U.erase i).erase j) (twin j (U.erase j) H) ⊂
      twin j ((U.erase i).erase j) (project (U.erase i) H) from
      ⟨hsub,fun h => hout (h hin)⟩)
  have gap := twin_gap_le lo p hi hj ne mx
  omega

theorem diagonal_erase (lo : Low U (d+1) H) (p : 0 < d) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1) (project ((U.erase i).erase j) H))
    (ha : a ∈ H) (hb : b ∈ H)
    (same : (U.erase i).erase j ∩ a = (U.erase i).erase j ∩ b)
    (di : i ∈ a ↔ i ∉ b) (dj : j ∈ a ↔ j ∉ b)
    (pairOnly : ∀ r ∈ H, (U.erase i).erase j ∩ r = (U.erase i).erase j ∩ a → r=a ∨ r=b)
    (mi : MaximalSize (U.erase i) (d+1) (project (U.erase i) H))
    (mj : MaximalSize (U.erase j) (d+1) (project (U.erase j) H))
    (size : (small U (d+1)).card ≤ H.card + 1) :
    (twin j ((U.erase i).erase j) (project (U.erase i) H)).erase ((U.erase i).erase j ∩ a) =
    project ((U.erase i).erase j) (twin j (U.erase j) H) := by
  obtain ⟨hin,hout⟩ := diagonal_missing hj ne ha hb same di dj pairOnly
  have hsub := twinProjectSub (H := H) hj ne
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_erase.mpr ⟨fun he => hout (he ▸ hx), hsub hx⟩
  · rw [card_erase_of_mem hin]
    have gap := twin_gap_le lo p hi hj ne mx
    have ai := mi.2
    have aj := mj.2
    omega

end PivotCompression

namespace PivotCompression
open Finset GapFaces Xfer
open scoped Classical

variable {X : Type*} [DecidableEq X] {U V S T a b h : Finset X} {d : ℕ}
  {i j : X} {H W : Finset (Finset X)}

/-- The projected i-edges over V come from actual edges (no loss in the
second deleted coordinate). A diagonal fiber cannot contain such an edge. -/
theorem absent (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (su : S ⊆ U) (is' : i ∈ S) (js : j ∈ S) (ij : i ≠ j)
    (ev : V = (U.erase i).erase j) (et : T = (S.erase i).erase j)
    (mx : MaximalSize V (d+1) (project V H))
    (w : project S H ⊆ W) (_sw : W ⊆ S.powerset)
    (ha : a ∈ W) (hb : b ∈ W) (same : T ∩ a = T ∩ b)
    (di : i ∈ a ↔ i ∉ b) (dj : j ∈ a ↔ j ∉ b)
    (pairOnly : ∀ r ∈ W, T ∩ r = T ∩ a → r = a ∨ r = b) :
    T ∩ a ∉ project T (twin i V (project (insert i V) H)) := by
  have iu := su is'
  have ju := su js
  have vs : V ⊆ U.erase i := by rw [ev]; exact erase_subset ..
  have iv := away (notMem_erase i U) vs
  have tv : T ⊆ V := by rw [et,ev]; exact erase_subset_erase _ (erase_subset_erase _ su)
  have ti : T ⊆ S.erase i := by rw [et]; exact erase_subset ..
  have isv : insert i V = U.erase j := by
    rw [ev,erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨ij,iu⟩)
  have lv := lo.project (insert_subset iu (vs.trans (erase_subset ..)))
  have bad : ¬ MaximalSize V d (twin i V (project (insert i V) H)) := by
    intro full
    have h := combine lv iv (by rwa [project_project (subset_insert i V)]) full
    rw [isv] at h
    exact no j ju h
  have eq := deficit_collide (Low.twin iv lv) bad (twin_incl (notMem_erase i U) vs)
    (near_twin lo size no p iu vs)
  have changeOrder : T = (S.erase j).erase i := et.trans erase_right_comm
  have miss : T ∩ a ∉ project T (twin i (S.erase i) W) := by
    rw [changeOrder] at same pairOnly ⊢
    exact (diagonal_missing is' ij.symm ha hb same dj di pairOnly).2
  have incl := twin_incl (H := H) (notMem_erase i U) (erase_subset_erase i su)
  rw [insert_erase is'] at incl
  have actual : project (S.erase i) (twin i (U.erase i) H) ⊆ twin i (S.erase i) W := by
    intro v hv
    obtain ⟨sv,l,r⟩ := mem_twin.mp (incl hv)
    exact mem_twin.mpr ⟨sv,w l,w r⟩
  rw [← eq,project_project tv,← project_project ti]
  exact fun h => miss (proj_mono actual T h)

/-- A diagonal fiber consumes the last unit of deficit in W. -/
theorem pairMax (lo : Low U (d+1) H) (size : (small U (d+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1) (project (U.erase l) H))
    (p : 0 < d) (su : S ⊆ U) (is' : i ∈ S) (js : j ∈ S) (ij : i ≠ j)
    (et : T = (S.erase i).erase j)
    (ew : W = insert (S ∩ h) (project S H)) (lw : Low S (d+1) W)
    (mt : MaximalSize T (d+1) (project T W))
    (ha : a ∈ W) (hb : b ∈ W) (same : T ∩ a = T ∩ b)
    (di : i ∈ a ↔ i ∉ b) (dj : j ∈ a ↔ j ∉ b)
    (pairOnly : ∀ r ∈ W, T ∩ r = T ∩ a → r = a ∨ r = b) :
    MaximalSize (S.erase i) (d+1) (project (S.erase i) W) ∧
    MaximalSize (S.erase j) (d+1) (project (S.erase j) W) := by
  subst T
  have db := diagonal_bound lw p is' js ij mt ha hb same di dj pairOnly
  have cap := lo.deficit size su
  have il := lw.project (erase_subset i S)
  have jl := lw.project (erase_subset j S)
  have ic := il.sauer
  have jc := jl.sauer
  have bound : (small S (d+1)).card ≤ W.card + 1 := by
    by_cases added : S ∩ h ∈ project S H
    · rw [insert_eq_of_mem added] at ew
      have cw := congrArg Finset.card ew
      by_contra bad
      have fullLoss : (small S (d+1)).card = (project S H).card + 2 := by omega
      have ni := delete_nonmax lo size no p su is' fullLoss
      have nj := delete_nonmax lo size no p su js fullLoss
      rw [← ew] at ni nj
      have ii := lt_of_le_of_ne ic (fun e => ni ⟨il,e⟩)
      have jj := lt_of_le_of_ne jc (fun e => nj ⟨jl,e⟩)
      omega
    rw [ew,card_insert_of_notMem added]
    omega
  exact ⟨⟨il,by omega⟩,⟨jl,by omega⟩⟩


end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {U T : Finset X} {H : Finset (Finset X)}
  {d : ℕ} {i j : X} {m : Finset X → Finset X}

theorem double_max (lo : Low U (d+1+1) H)
    (size : (small U (d+1+1)).card ≤ H.card+2)
    (no : ∀ z ∈ U, ¬ MaximalSize (U.erase z) (d+1+1) (project (U.erase z) H))
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1+1) (project ((U.erase i).erase j) H)) :
    MaximalSize ((U.erase i).erase j) d
      (twin i ((U.erase i).erase j) (twin j (U.erase j) H)) := by
  have hij : i ∈ U.erase j := mem_erase.mpr ⟨ne,hi⟩
  have s := twinLow hij (twinLow hj lo)
  have sw : (U.erase j).erase i = (U.erase i).erase j := by ext; simp; tauto
  rw [sw] at s
  refine ⟨s, le_antisymm s.sauer ?_⟩
  have gap := twin_gap_le lo (Nat.succ_pos d) hi hj ne mx
  rw [Nat.add_sub_cancel] at gap
  have lt : ∀ z ∈ U, (project (U.erase z) H).card < (small (U.erase z) (d+1+1)).card := by
    intro z hz
    have zlo := lo.project (erase_subset z U)
    exact lt_of_le_of_ne zlo.sauer (fun e => no z hz ⟨zlo,e⟩)
  have vi := lt i hi
  have vj := lt j hj
  have sub := card_le_card (twinProjectSub (H := H) hj ne)
  omega

theorem double_base (lo : Low U (d+1+1) H)
    (size : (small U (d+1+1)).card ≤ H.card+2)
    (no : ∀ z ∈ U, ¬ MaximalSize (U.erase z) (d+1+1) (project (U.erase z) H))
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1+1) (project ((U.erase i).erase j) H))
    (t : T ⊆ (U.erase i).erase j) (f : Chosen U (d+1+1) H m) :
    ∃ D : Finset (Finset X), MaximalSize T d D ∧
      D ⊆ project T (twin i ((U.erase i).erase j) (project (insert i ((U.erase i).erase j)) H)) ∧
      ∀ L ⊆ T, L.card=d → L ∩ m (insert j (insert i L)) ∈ gaps D L := by
  let V := (U.erase i).erase j
  have iv : i ∉ V := away (notMem_erase i U) (erase_subset ..)
  have jv : j ∉ V := notMem_erase j (U.erase i)
  have vU : V ⊆ U := (erase_subset ..).trans (erase_subset ..)
  have dd := double_max lo size no hi hj ne mx
  refine ⟨_,dd.project t,?_,?_⟩
  · have u : insert i V = U.erase j := by
      have sw : V = (U.erase j).erase i := by ext; simp [V]; tauto
      rw [sw,insert_erase (show i ∈ U.erase j from mem_erase.mpr ⟨ne,hi⟩)]
    have keep : twin j (U.erase j) H ⊆ project (insert i V) H := by
      intro r hr
      obtain ⟨ss,sr,_⟩ := mem_twin.mp hr
      rw [u]
      exact mem_image.mpr ⟨r,sr,inter_eq_right.mpr ss⟩
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨ss,sr,si⟩ := mem_twin.mp hr
    exact mem_image.mpr ⟨r,mem_twin.mpr ⟨ss,keep sr,keep si⟩,rfl⟩
  intro L lt n
  have l : L ⊆ V := lt.trans t
  have li := away iv l
  have lj := away jv l
  have jj : j ∉ insert i L := by simp [ne.symm,lj]
  have z := f (insert j (insert i L)) (insert_subset hj (insert_subset hi (l.trans vU)))
    (by rw [card_insert_of_notMem jj,card_insert_of_notMem li,n])
  rw [project_gap lt]
  have g := gap_twin iv (gap_twin (notMem_erase j U) z)
  have w := (gap_iff.mp z).1
  have em : ((m (insert j (insert i L))).erase j).erase i =
      L ∩ m (insert j (insert i L)) := by
    ext k
    by_cases e : k = i
    · subst k; simp [li]
    by_cases e' : k = j
    · subst k; simp [lj]
    simp only [mem_erase,mem_inter]
    exact ⟨fun h => ⟨by simpa [e,e'] using w h.2.2,h.2.2⟩, fun h => ⟨e,e',h.2⟩⟩
  rwa [em] at g

end PivotCompression

namespace PivotCompression

open Finset GapFaces
open scoped Classical

variable {X : Type*} [DecidableEq X] {i j z : X} {d : ℕ}
  {H : Finset (Finset X)} {U V T I A h a S : Finset X} {m : Finset X → Finset X}

/- Keys touching either deleted point keep the default decoder. Other keys
lift a vertex of a cube of the two-point projection into the original family. -/
set_option maxHeartbeats 800000 in
theorem solve_pair (lo : Low U (d+1+1) H)
    (size : (small U (d+1+1)).card ≤ H.card + 2)
    (no : ∀ l ∈ U, ¬ MaximalSize (U.erase l) (d+1+1) (project (U.erase l) H))
    (f : Chosen U (d+1+1) H m) (hi : i ∈ U) (hj : j ∈ U) (ij : i ≠ j)
    (mx : MaximalSize ((U.erase i).erase j) (d+1+1) (project ((U.erase i).erase j) H)) :
    Adaptive U (d+1) m := by
  let V := (U.erase i).erase j
  have ev : V = (U.erase i).erase j := rfl
  have iv : i ∉ V := away (notMem_erase i U) (erase_subset ..)
  have jv : j ∉ V := notMem_erase _ _
  have vu : V ⊆ U := (erase_subset ..).trans (erase_subset ..)
  obtain ⟨g,gl,guard,correct⟩ := exists_g f vu mx
  refine ⟨g,correct,?_⟩
  intro S su room h fh
  change wins g (d+1) S h
  by_contra fail
  have gi := guard i iv
  have gj := guard j jv
  have li := lock_or_win lo size no f gi su room fail
  have lj := lock_or_win lo size no f gj su room fail
  let T := (S.erase i).erase j
  have et : T = (S.erase i).erase j := rfl
  have tv : T ⊆ V := erase_subset_erase _ (erase_subset_erase _ su)
  have ts : T ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have rt := lock_room f gi gj su ij et room fh fail li lj
  obtain ⟨is',js,b,b0,same,di,dj,only⟩ :=
    get_bad f gl su et tv vu rt fh fail mx li lj
  let W := insert (S ∩ h) (project S H)
  have ew : W = insert (S ∩ h) (project S H) := rfl
  have sub : project S H ⊆ W := subset_insert ..
  have ow : W ⊆ S.powerset := insert_subset (mem_powerset.mpr inter_subset_left) project_sub
  have ha : S ∩ h ∈ W := mem_insert_self ..
  have hb := sub b0
  have fw : Chosen S (d+1+1) W m := sub_chosen f su fh
  have lw := fw.low ow
  have mt := mx.project tv
  rw [project_project tv] at mt
  have mw : MaximalSize T (d+1+1) (project T W) := by
    apply Xfer.lift_max (lw.project ts) _ mt
    rw [← project_project ts]
    exact Xfer.proj_mono sub _
  have p := Nat.succ_pos d
  obtain ⟨pi,pj⟩ := pairMax lo size no p su is' js ij et ew lw mw ha hb same di dj only
  let Bi := twin i V (project (insert i V) H)
  let Bj := twin j V (project (insert j V) H)
  have eit : Bi = twin i V (project (insert i V) H) := rfl
  have ejt : Bj = twin j V (project (insert j V) H) := rfl
  have xi : T ∩ h ∉ project T Bi := by
    rw [← trim_row ts h]
    exact absent lo size no p su is' js ij ev et mx sub ow ha hb same di dj only
  have xj : T ∩ h ∉ project T Bj := by
    rw [← trim_row ts h]
    exact absent lo size no p su js is' ij.symm (ev.trans erase_right_comm)
      (et.trans erase_right_comm) mx sub ow ha hb same dj di only
  have aa := trim_row ts h
  have bb := same.symm.trans aa
  have ri := both_bits (away iv tv) ha hb aa bb di
  have rj := both_bits (away jv tv) ha hb aa bb dj
  obtain ⟨wi,mi⟩ := localMax lo size no p su is' js ij ev et mx eit sub lw pj ri xi
  obtain ⟨wj,mj⟩ := localMax lo size no p su js is' ij.symm (ev.trans erase_right_comm)
    (et.trans erase_right_comm) mx ejt sub lw pi rj xj
  cases d with
  | zero =>
    exact rank_one fw su is' js ij et gi gj fail fh (wi ▸ mi) ri (wj ▸ mj) rj
  | succ d =>
    obtain ⟨D,base,db,dg⟩ := double_base lo size no hi hj ij mx tv f
    exact rank_many lo size no f su is' js ij ev et mx eit ejt mi xi mj xj wi wj sub ow fw fh
      gl gi fail lj rt base db dg

theorem zero_rank (f : Chosen U 1 H m) : Adaptive U 0 m := by
  let b := U.filter (fun z => z ∉ m {z})
  refine ⟨fun _ _ => b,?_,?_⟩
  · intro I _ n A q
    have : I = ∅ := card_eq_zero.mp n
    subst I
    have : A = ∅ := Finset.subset_empty.mp q
    subst A
    refine ⟨empty_inter _,?_⟩
    intro z hz _ _
    simp [b,hz]
  intro S su _ h x
  refine ⟨∅,empty_subset _,rfl,?_⟩
  ext z
  by_cases zs : z ∈ S
  · have s := insert_subset zs (empty_subset _)
    have r : (insert z (∅ : Finset X)).card = 0+1 := by simp
    have l := peel_row (gap_iff.mp (f _ (s.trans su) r)).1
    have t := opposite (x _ s r) ((empty_inter h).trans (Finset.subset_empty.mp l).symm)
    simp [zs,b,su zs]
    change z ∈ m {z} ↔ z ∉ h at t
    exact (not_congr t).trans not_not
  simp [zs]


/-- Two missing rows suffice when the decoder is allowed to use the received labels. -/
theorem two_rows (f : Chosen U (d+1) H m)
    (own : H ⊆ U.powerset) (room : d+1 ≤ U.card)
    (size : (small U (d+1)).card ≤ H.card + 2) : Adaptive U d m := by
  induction d generalizing U H m with
  | zero => exact zero_rank f
  | succ d ih =>
    have lo := f.low own
    by_cases single : ∃ i ∈ U, MaximalSize (U.erase i) (d+1+1) (project (U.erase i) H)
    · obtain ⟨i,hi,mx⟩ := single
      apply via_pivot f mx
      have ni := notMem_erase i U
      have lu : Low (insert i (U.erase i)) (d+1+1) H := by rwa [insert_erase hi]
      have sz := Low.twin_bound ni lu (r := 2) (by rwa [insert_erase hi])
      apply ih _ (filter_subset ..) (by rw [card_erase_of_mem hi]; omega) sz
      intro T t n
      exact gap_twin ni (f _ (insert_subset hi (t.trans (erase_subset ..)))
        ((card_insert_of_notMem (away ni t)).trans (congrArg Nat.succ n)))
    push Not at single
    obtain ⟨i,hi,j,hj,ij,mx⟩ := exists_pair lo (Nat.succ_pos _) room size single
    exact solve_pair lo size single f hi hj ij mx

theorem complete (X : Type) [DecidableEq X] (U : Finset X) (d : ℕ)
    (H : Finset (Finset X)) (m : Finset X → Finset X) (_p : 1 ≤ d) (room : d+1 ≤ U.card)
    (own : H ⊆ U.powerset) (size : H.card + 2 = (small U (d+1)).card)
    (f : Chosen U (d+1) H m) : Adaptive U d m :=
  two_rows f own room size.ge

end PivotCompression

theorem Conjectures.SampleCompression.AdaptiveDefectTwo : (by
  classical
  let M {X : Type} (U : Finset X) (d : ℕ) :=
    (U.powerset.filter fun T => T.card < d+1).card
  let G {X : Type} (H : Finset (Finset X)) (T : Finset X) :=
    T.powerset \ H.image (fun h => T ∩ h)
  exact ∀ (X : Type) (U : Finset X) (d : ℕ) (H : Finset (Finset X))
      (m : Finset X → Finset X), 1 ≤ d → d+1 ≤ U.card →
    H ⊆ U.powerset → H.card + 2 = M U d →
    (∀ T ⊆ U, T.card = d+1 → m T ∈ G H T) →
    ∃ g : Finset X → Finset X → Finset X,
      (∀ I ⊆ U, I.card = d → ∀ A ⊆ I, I ∩ g I A = A ∧
        ∀ z ∈ U, z ∉ I → I ∩ m (insert z I) = A →
          (z ∈ g I A ↔ z ∉ m (insert z I))) ∧
      ∀ S ⊆ U, d ≤ S.card → ∀ h : Finset X,
        (∀ T ⊆ S, T.card = d+1 → T ∩ h ≠ m T) →
        ∃ I ⊆ S, I.card = d ∧ S ∩ g I (I ∩ h) = S ∩ h) := by
  classical
  exact fun X U d H m => PivotCompression.complete X U d H m
