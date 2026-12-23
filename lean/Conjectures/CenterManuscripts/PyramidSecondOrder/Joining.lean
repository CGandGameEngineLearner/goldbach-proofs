import Conjectures.CenterManuscripts.PyramidSecondOrder.Paths
import Conjectures.CenterManuscripts.PyramidSecondOrder.Matchings
import Conjectures.CenterManuscripts.PyramidSecondOrder.Analysis
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Original formalization. Community results from goldbach-proofs are used
under Apache-2.0. -/

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Each orbit spends either its length or a distinguished point, and costs
one exceptional successor when attached to the reserved segment. -/
namespace PyramidCount
open Finset

variable {n m b r : ℕ} {σ : Equiv.Perm (Fin n)} {X P A Z : Finset (Fin n)}
  {a z : Fin n} {S : Finset (Fin m)} {x y : Fin m} {E : Fin m → Fin m → Prop}

lemma short_return (h : Route (step σ) P a z) (hz : z ∉ P)
    (hd : Disjoint (insert z P) A) (hc : P.card < b) :
    closes σ (σ z) b A a := by
  induction h generalizing b A with
  | nil =>
    cases b with
    | zero => omega
    | succ b => exact ⟨(disjoint_insert_left.mp hd).1,Or.inl rfl⟩
  | @cons i j z T hi he _ ih =>
    rw [card_insert_of_notMem hi] at hc
    cases b with
    | zero => omega
    | succ b =>
      change σ i = j at he
      subst j
      rw [closes]
      simp only [mem_insert,not_or] at hz
      rw [disjoint_insert_left,disjoint_insert_left] at hd
      exact ⟨hd.2.1,.inr (ih hz.2 (by
        simp only [disjoint_left,mem_insert] at hd ⊢; grind) (by omega))⟩

lemma pay_orbit (h : Route (step σ) P a z) (hz : z ∉ P) (ha : σ z = a)
    (hbad : ∀ i ∉ Z, ¬ closes σ i b A i) :
    b ≤ (insert z P).card + ((insert z P ∩ (A ∪ Z)).card)*b := by
  by_cases hs : (insert z P).card ≤ b
  · have he : (insert z P ∩ (A ∪ Z)).Nonempty := by
      by_contra hn
      have hd : Disjoint (insert z P) (A ∪ Z) := disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hn)
      have hm : a ∈ insert z P := mem_insert.mpr h.start
      rw [disjoint_union_right] at hd
      have h' := short_return h hz hd.1 (b := b) (by rw [card_insert_of_notMem hz] at hs; omega)
      rw [ha] at h'
      exact hbad a (disjoint_left.mp hd.2 hm) h'
    exact le_add_left (Nat.le_mul_of_pos_left b (card_pos.mpr he))
  omega

lemma rest_budget (h : Route (step σ) P a z) (hz : z ∉ P) (ha : σ z = a)
    (hbad : ∀ i ∉ Z, ¬ closes σ i b A i)
    (hd : Disjoint (insert z P) X)
    (hc : (insert z P ∪ X).card + ((insert z P ∪ X) ∩ (A ∪ Z)).card * b ≤ (r+1)*b) :
    X.card + (X ∩ (A ∪ Z)).card*b ≤ r*b := by
  have hd' : Disjoint (insert z P ∩ (A ∪ Z)) (X ∩ (A ∪ Z)) :=
    hd.mono inter_subset_left inter_subset_left
  rw [card_union_of_disjoint hd,union_inter_distrib_right,card_union_of_disjoint hd',
    Nat.add_mul,Nat.succ_mul] at hc
  have := pay_orbit h hz ha hbad
  omega

set_option maxHeartbeats 800000 in
lemma Bank.fill (h : Bank E r S x y) (u : Fin n ↪ Fin m)
    (hbad : ∀ i ∉ Z, ¬ closes σ i b A i)
    (hc : X.card + (X ∩ (A ∪ Z)).card*b ≤ r*b)
    (hs : ∀ i ∈ X, σ i ∈ X) (hd : Disjoint S (X.map u)) :
    ∃ B : Finset (Fin n), B.card ≤ r ∧ ∀ D : Fin m → Fin m → Prop,
      Free E D S → Free E D (B.map u) → (∀ i, D (u i) (u (σ i))) →
      Route D (S ∪ X.map u) x y := by
  induction r generalizing S X x with
  | zero =>
    have hx : X = ∅ := card_eq_zero.mp (by rw [Nat.zero_mul] at hc; omega)
    refine ⟨∅,by simp,fun D hf _ _ => ?_⟩
    simpa [hx] using h.normal.change hf
  | succ r ih =>
    rcases eq_empty_or_nonempty X with rfl|hx
    · refine ⟨∅,by simp,fun D hf _ _ => ?_⟩
      simpa using h.normal.change hf
    obtain ⟨P,Y,a,z,rfl,dp,hz,hp,ha,hy⟩ := orbit_split hs hx
    obtain ⟨T,U,w,rfl,dt,ht,hu⟩ := h
    rw [map_union,disjoint_union_left,disjoint_union_right,disjoint_union_right] at hd
    obtain ⟨B,cb,hb⟩ := ih hu (rest_budget hp hz ha hbad dp hc) hy hd.2.2
    refine ⟨insert z B,(card_insert_le ..).trans (by omega),?_⟩
    intro D hf hf' he
    rw [map_insert] at hf'
    have q := hb D (hf.sub subset_union_right)
      (hf'.sub (subset_insert ..)) he
    have p := ht.2.2 D (hf.sub subset_union_left) (u a) (u z) (notMem_empty _)
      (hf' _ (mem_insert_self ..)) (P.map u) (by simpa using hz)
      (by rw [← map_insert]; exact hd.1.1.symm)
      (hp.map u fun i _ j hij => by rw [← show σ i = j from hij]; exact he i)
    rw [← map_insert] at p
    have hd' := (disjoint_map u).mpr dp
    rw [map_union,union_union_union_comm]
    exact p.join q (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dt,hd.1.2⟩,disjoint_union_right.mpr ⟨hd.2.1.symm,hd'⟩⟩)

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The tour remembers every successor of the second matching except for
at most one vertex per orbit. -/
namespace PyramidCount
open Finset

variable {m n b r : ℕ} {S : Finset (Fin m)} {E : Fin m → Fin m → Prop}
  {u : Fin n ↪ Fin m} {σ : Equiv.Perm (Fin n)}

def Kept (E : Fin m → Fin m → Prop) (u : Fin n ↪ Fin m) (σ : Equiv.Perm (Fin n))
    (B : Finset (Fin n)) (x y : Fin m) :=
  E x y ∧ ∀ i, u i = x → i ∉ B → u (σ i) = y

lemma Reserve.tour (h : Reserve E r S) (hu : univ.map u = Sᶜ)
    (he : ∀ i, E (u i) (u (σ i))) (hf : Few σ b)
    (hc : n + (b*b + b*b)*b ≤ r*b) (c : Fin m) :
    ∃ B : Finset (Fin n), B.card ≤ r ∧ Route (Kept E u σ B) univ c c := by
  obtain ⟨x,y,T,U,rfl,hd,hb,hq⟩ := h
  obtain ⟨A,Z,ca,cz,hz⟩ := hf
  have hd' : Disjoint (T ∪ U) (univ.map u) := by rw [hu]; exact disjoint_compl_right
  rw [disjoint_union_left] at hd'
  obtain ⟨B,cb,hp⟩ := hb.fill u hz (X := univ) (by
    rw [card_univ,Fintype.card_fin,univ_inter]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right b
      ((card_union_le A Z).trans (by omega))) n) hc) (fun _ _ => mem_univ _) hd'.1
  have free : Free E (Kept E u σ B) (T ∪ U) := by
    intro i hi j hij
    refine ⟨hij,?_⟩
    rintro a rfl _
    exact False.elim (mem_compl.mp (hu ▸ mem_map.mpr ⟨a,mem_univ _,rfl⟩ :
      u a ∈ (T ∪ U)ᶜ) hi)
  have free' : Free E (Kept E u σ B) (B.map u) := by
    intro i hi j hij
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    exact ⟨hij,fun b he' hn => False.elim (hn (u.injective he' ▸ ha))⟩
  have p := hp _ (free.sub subset_union_left) free'
    (fun i => ⟨he i,fun j hj _ => by rw [u.injective hj]⟩)
  have q := p.join (hq.change (free.sub subset_union_right))
    (disjoint_union_left.mpr ⟨hd,hd'.2.symm⟩)
  rw [union_right_comm,hu,union_compl] at q
  exact ⟨B,cb,q.rotate (mem_univ _)⟩

lemma Route.number {I : Type} [DecidableEq I] {D : I → I → Prop}
    {T : Finset I} {x y : I} (h : Route D T x y) :
    ∃ f : ℕ → I, f 0 = x ∧ f T.card = y ∧
      (∀ i < T.card, D (f i) (f (i+1))) ∧ (∀ a ∈ T, ∃ i < T.card, f i = a) := by
  induction h with
  | nil => exact ⟨fun _ => _,rfl,rfl,by simp,by simp⟩
  | @cons a b z U ha he _ ih =>
    obtain ⟨f,hf,hf',hf'',hs⟩ := ih
    rw [card_insert_of_notMem ha]
    let g : ℕ → _ := fun i => match i with
      | 0 => a
      | j+1 => f j
    refine ⟨g,rfl,hf',?_,?_⟩
    · rintro (_|j) hj
      · exact show D a (f 0) by rwa [hf]
      exact hf'' j (by omega)
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨0,by omega,rfl⟩
    obtain ⟨i,hi,he⟩ := hs v hv
    exact ⟨i+1,by omega,he⟩

end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Uncontract the marked matching and read the two kinds of steps. -/
namespace PyramidCount
open Finset
noncomputable section

variable {N n m : ℕ} {ρ : Equiv.Perm (Fin m)} {B : Fin m}

def arcs (ρ : Equiv.Perm (Fin m)) (i j : Fin m) : Prop := edge (ρ i) j = 1

def Terminal (N : ℕ) (B : Fin m) :=
  (N = 2*m ∧ B.val+1 = m) ∨ (N = 2*m+1 ∧ Nat.Prime (evenLabel B + N))

def Marked (ρ : Equiv.Perm (Fin m)) (B : Fin m) :=
  (ρ B).val = 0 ∧ ∀ i, i ≠ B → edge i (ρ i) = 1

def Hop (q : Rows N) (x y : ℕ) :=
  ∃ i j : Fin N, i.val+1 = j.val ∧ (q.val i).val = x ∧ (q.val j).val = y

lemma Hop.unique {q : Rows N} {x y z : ℕ} (h : Hop q x y) (h' : Hop q x z) : y = z := by
  obtain ⟨i,j,hi,hx,rfl⟩ := h
  obtain ⟨i',j',hi',hx',rfl⟩ := h'
  have he := q.val.injective (Fin.ext (hx.trans hx'.symm))
  rw [show j = j' from Fin.ext (by rw [← hi,← hi',he])]

def Reads (q : Rows N) (ρ : Equiv.Perm (Fin m)) (B : Fin m) :=
  ∀ i : Fin m, i ≠ B → Hop q (2*i.val+1) (2*(ρ i).val)

def Tracks (q : Rows N) (ρ : Equiv.Perm (Fin m)) (u : Fin n ↪ Fin m)
    (σ : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) :=
  ∀ i ∉ Z, Hop q (2*(ρ (u i)).val) (2*(u (σ i)).val+1)

lemma Reads.unique {q : Rows N} {τ : Equiv.Perm (Fin m)}
    (h : Reads q ρ B) (h' : Reads q τ B) (ha : Marked ρ B) (hb : Marked τ B) : ρ = τ := by
  ext i
  by_cases he : i = B
  · rw [he,ha.1,hb.1]
  have := (h i he).unique (h' i he)
  omega

def unfoldPairs (ρ : Equiv.Perm (Fin m)) (f : ℕ → Fin m) (i : ℕ) :=
  if 2*m ≤ i then i else if i = 2*(i/2) then 2*(ρ (f (i/2))).val
    else 2*(f (i/2+1)).val+1

lemma unfold_lo (ρ : Equiv.Perm (Fin m)) (f : ℕ → Fin m) (i : ℕ) (hi : i < m) :
    unfoldPairs ρ f (2*i) = 2*(ρ (f i)).val := by
  unfold unfoldPairs
  rw [ite_eq_right (by omega),ite_eq_left (by omega),show 2*i/2 = i by omega]

lemma unfold_hi (ρ : Equiv.Perm (Fin m)) (f : ℕ → Fin m) (i : ℕ) (hi : i < m) :
    unfoldPairs ρ f (2*i+1) = 2*(f (i+1)).val+1 := by
  unfold unfoldPairs
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

lemma follows {f : ℕ → Fin m} (h0 : f 0 = B) (hm : f m = B)
    (hs : ∀ i : Fin m, ∃ j < m, f j = i) (a : Fin m) :
    ∃ i < m, f (i+1) = a := by
  obtain ⟨_|i,hi,rfl⟩ := hs a
  · exact ⟨m-1,by omega,by rw [show m-1+1 = m by omega,hm,h0]⟩
  exact ⟨i,by omega,rfl⟩

lemma arrange_perm {f : ℕ → Fin m} (h0 : f 0 = B) (hm : f m = B)
    (hs : ∀ i : Fin m, ∃ j < m, f j = i) (ρ : Equiv.Perm (Fin m)) (hn : 2*m ≤ N) :
    ∃ q : Equiv.Perm (Fin N), ∀ i, (q i).val = unfoldPairs ρ f i.val := by
  have hg (i : Fin N) : unfoldPairs ρ f i.val < N := by
    unfold unfoldPairs
    split
    · exact i.isLt
    split <;> omega
  let g (i : Fin N) : Fin N := ⟨_,hg i⟩
  have sur : Function.Surjective g := by
    intro j
    by_cases hj : 2*m ≤ j.val
    · exact ⟨j,Fin.ext (ite_eq_left hj)⟩
    let a : Fin m := ⟨j.val/2, by omega⟩
    by_cases he : j.val = 2*(j.val/2)
    · obtain ⟨i,hi,heq⟩ := hs (ρ.symm a)
      refine ⟨⟨2*i,by omega⟩, Fin.ext ?_⟩
      change unfoldPairs ρ f (2*i) = j.val
      rw [unfold_lo _ _ _ hi,heq,ρ.apply_symm_apply]
      exact he.symm
    obtain ⟨i,hi,heq⟩ := follows h0 hm hs a
    refine ⟨⟨2*i+1,by omega⟩,Fin.ext ?_⟩
    change unfoldPairs ρ f (2*i+1) = j.val
    rw [unfold_hi _ _ _ hi,heq]
    change 2*(j.val/2)+1 = j.val; omega
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp sur),fun _ => rfl⟩

lemma edge_prime {i j : Fin m} (h : edge i j = 1) :
    Nat.Prime (2*i.val+2+(2*j.val+1)) := by
  unfold edge indicator at h
  split at h
  · assumption
  · norm_num at h

lemma arrange_step {f : ℕ → Fin m} (hb : Terminal N B) (ha : Marked ρ B)
    (hm : f m = B) (hz : ∀ j < m, j ≠ 0 → f j ≠ B)
    (he : ∀ j < m, arcs ρ (f j) (f (j+1))) (i : ℕ) (hi : i+1 < N) :
    Nat.Prime (unfoldPairs ρ f i + unfoldPairs ρ f (i+1) + 2) := by
  have hn : N ≤ 2*m+1 := by unfold Terminal at hb; omega
  let j := i/2
  have hj : j < m := by unfold j; omega
  rcases show i = 2*j ∨ i = 2*j+1 by unfold j; omega with hj'|hj'
  · rw [hj',unfold_lo _ _ _ hj,unfold_hi _ _ _ hj]
    convert edge_prime ((edge_symm _ _).trans (he j hj)) using 1
    omega
  rw [hj',unfold_hi _ _ _ hj,show 2*j+1+1 = 2*(j+1) by omega]
  by_cases h : j+1 < m
  · rw [unfold_lo _ _ _ h]
    convert edge_prime (ha.2 _ (hz _ h (by omega))) using 1
    omega
  have h' : j+1 = m := by omega
  rw [h',hm,unfoldPairs,ite_eq_left le_rfl]
  rcases hb with ⟨hn,_⟩|⟨hn,hp⟩
  · omega
  convert hp using 1
  unfold evenLabel; omega

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The two injections into the space of rows are read at opposite parities. -/
namespace PyramidCount
open Finset
noncomputable section

variable {N n m : ℕ} {ρ : Equiv.Perm (Fin m)} {B : Fin m}
    {σ : Equiv.Perm (Fin n)} {u : Fin n ↪ Fin m} {Z : Finset (Fin n)}

lemma tour_row (hb : Terminal N B) (ha : Marked ρ B)
    (p : Route (Kept (arcs ρ) u σ Z) univ B B) :
    ∃ q : Rows N, Reads q ρ B ∧ Tracks q ρ u σ Z := by
  obtain ⟨f,h0,hm,he,hs⟩ := p.number
  rw [card_univ,Fintype.card_fin] at hm he hs
  have hs' := fun a => hs a (mem_univ _)
  have hn : 2*m ≤ N := by unfold Terminal at hb; omega
  have hpos : 0 < m := Nat.zero_lt_of_lt B.isLt
  obtain ⟨q,hq⟩ := arrange_perm h0 hm hs' ρ hn
  have hz (j : ℕ) (hj : j < m) (hne : j ≠ 0) (heq : f j = B) : False := by
    let i : Fin N := ⟨0,by omega⟩
    let k : Fin N := ⟨2*j,by omega⟩
    have h : q i = q k := by
      apply Fin.ext
      rw [hq,hq]
      change unfoldPairs ρ f (2*0) = unfoldPairs ρ f (2*j)
      rw [unfold_lo _ _ _ hpos,unfold_lo _ _ _ hj,heq,h0]
    have := congrArg Fin.val (q.injective h)
    change 0 = 2*j at this; omega
  have hq' : (∀ i : Fin N, i.val = 0 → (q i).val = 0) ∧
      (∀ i : Fin N, i.val+1 = N → (q i).val+1 = N) ∧
      ∀ i j : Fin N, i.val+1 = j.val → Nat.Prime ((q i).val + (q j).val + 2) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [hq,hi,show 0 = 2*0 by rfl,unfold_lo _ _ _ hpos,h0,ha.1]
    · intro i hi
      rw [hq]
      rcases hb with ⟨hn',hb'⟩|⟨hn',_⟩
      · rw [show i.val = 2*(m-1)+1 by omega,unfold_hi _ _ _ (by omega),
          show m-1+1 = m by omega,hm]; omega
      · rw [unfoldPairs,ite_eq_left (by omega)]; omega
    · intro i j hij
      rw [hq,hq,← hij]
      exact arrange_step hb ha hm hz (fun j hj => (he j hj).1) _ (by omega)
  let row : Rows N := ⟨q,hq'⟩
  have hop (i : ℕ) (hi : i+1 < N) :
      Hop row (unfoldPairs ρ f i) (unfoldPairs ρ f (i+1)) :=
    ⟨⟨i,by omega⟩,⟨i+1,hi⟩,rfl,hq _,hq _⟩
  refine ⟨row,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := follows h0 hm hs' a
    have hj' : j+1 < m := by
      by_contra! h
      exact ha ((congrArg f (show j+1=m by omega)).trans hm)
    have hh := hop (2*j+1) (by omega)
    rw [unfold_hi _ _ _ hj,show 2*j+1+1 = 2*(j+1) by omega,unfold_lo _ _ _ hj'] at hh
    exact hh
  intro i hi
  obtain ⟨j,hj,hj'⟩ := hs' (u i)
  have hh := hop (2*j) (by omega)
  rw [unfold_lo _ _ _ hj,unfold_hi _ _ _ hj,hj',← (he j hj).2 i hj'.symm hi] at hh
  exact hh

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The order of the exceptional arcs in the auxiliary array is immaterial. -/
namespace PyramidCount
open Finset
open scoped Classical
noncomputable section
variable {m n N r : ℕ} {ρ : Equiv.Perm (Fin m)} {B : Fin m}
  {u : Fin n ↪ Fin m}

def recorded (N : ℕ) (ρ : Equiv.Perm (Fin m)) (B : Fin m) : Finset (Rows N) :=
  univ.filter fun q => Reads q ρ B

lemma supplement (hn : 0 < n) (Z : Finset (Fin n)) (hc : Z.card ≤ r) :
    ∃ f : Fin r → Fin n, ∀ i ∈ Z, ∃ j, f j = i := by
  let e : Z ↪ Fin r := Z.equivFin.toEmbedding.trans (Fin.castLEEmb hc)
  let a : Fin n := ⟨0,hn⟩
  refine ⟨Function.extend e (fun z => z.val) (fun _ => a),?_⟩
  intro i hi
  exact ⟨e ⟨i,hi⟩,e.injective.extend_apply _ _ _⟩

def Evidence (u : Fin n ↪ Fin m) (ρ : Equiv.Perm (Fin m)) (B : Fin m)
    (σ : Equiv.Perm (Fin n)) (w : ↥(recorded N ρ B) × (Fin r → Fin n × Fin n)) :=
  (∀ j, σ (w.2 j).1 = (w.2 j).2) ∧
  ∀ i, (∀ j, (w.2 j).1 ≠ i) →
    Hop w.1.val (2*(ρ (u i)).val) (2*(u (σ i)).val+1)

lemma Evidence.unique {σ τ : Equiv.Perm (Fin n)}
    {w : ↥(recorded N ρ B) × (Fin r → Fin n × Fin n)}
    (hs : Evidence u ρ B σ w) (ht : Evidence u ρ B τ w) : σ = τ := by
  apply Equiv.ext
  intro i
  by_cases h : ∀ j, (w.2 j).1 ≠ i
  · have := (hs.2 i h).unique (ht.2 i h)
    apply u.injective
    apply Fin.ext
    omega
  push Not at h
  obtain ⟨j,rfl⟩ := h
  exact (hs.1 j).trans (ht.1 j).symm

lemma code_count (hb : Terminal N B) (ha : Marked ρ B) (hn : 0 < n)
    {S : Finset (Fin m)} (h : Reserve (arcs ρ) r S) (hu : univ.map u = Sᶜ)
    (hc : n + (horizon m*horizon m + horizon m*horizon m)*horizon m ≤ r*horizon m) :
    (covers (u.trans ρ.toEmbedding) u).card ≤ (recorded N ρ B).card * (n*n)^r := by
  let C := covers (u.trans ρ.toEmbedding) u
  let W := ↥(recorded N ρ B) × (Fin r → Fin n × Fin n)
  have ex (σ : C) : ∃ w : W, Evidence u ρ B σ.val w := by
    obtain ⟨he,hf⟩ := (mem_filter.mp σ.property).2
    obtain ⟨Z,cz,hp⟩ := h.tour hu (σ := σ.val) he hf hc B
    obtain ⟨q,hq,ht⟩ := tour_row hb ha hp
    obtain ⟨f,hs⟩ := supplement hn Z cz
    refine ⟨(⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩,fun j => (f j,σ.val (f j))),
      fun _ => rfl,fun i hi => ht i ?_⟩
    intro h
    obtain ⟨j,hj⟩ := hs i h
    exact hi j hj
  choose f hf using ex
  have hin : Function.Injective f := by
    intro σ τ he
    have hσ := hf σ
    rw [he] at hσ
    exact Subtype.ext (hσ.unique (hf τ))
  simpa [W,C,Fintype.card_fun] using Fintype.card_le_of_injective f hin

lemma enumerate (S : Finset (Fin m)) :
    ∃ u : Fin S.card ↪ Fin m, univ.map u = S := by
  let u : Fin S.card ↪ Fin m := ⟨fun i => S.equivFin.symm i,
    fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)⟩
  refine ⟨u,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (S.equivFin.symm j).property
  · intro hi
    refine mem_map.mpr ⟨S.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
Attach the marked edge and separate the disjoint families of rows. -/
namespace PyramidCount
open Finset
open scoped Classical
noncomputable section

variable {n m N : ℕ}

def firsts (B : Fin (n+1)) := covers B.succAboveEmb (0 : Fin (n+1)).succAboveEmb

lemma first_extension (B : Fin (n+1)) (σ : firsts B) :
    ∃ ρ : Equiv.Perm (Fin (n+1)), Marked ρ B ∧
      ∀ j : Fin n, ρ (B.succAbove j) = (0 : Fin (n+1)).succAbove (σ.val j) := by
  let z : Fin (n+1) := 0
  let f : Fin (n+1) → Fin (n+1) :=
    B.insertNth (α := fun _ => Fin (n+1)) z (fun j => z.succAbove (σ.val j))
  have h₀ : f B = z := by simp [f]
  have h₁ (j : Fin n) : f (B.succAbove j) = z.succAbove (σ.val j) := by simp [f]
  have hs : Function.Surjective f := by
    intro i
    rcases z.eq_self_or_eq_succAbove i with rfl|⟨j,rfl⟩
    · exact ⟨B,h₀⟩
    exact ⟨B.succAbove (σ.val.symm j),by rw [h₁,σ.val.apply_symm_apply]⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs),⟨?_,?_⟩,h₁⟩
  · change (f B).val = 0
    rw [h₀]; rfl
  intro i hi
  obtain ⟨j,rfl⟩ := (B.eq_self_or_eq_succAbove i).resolve_left hi
  change edge _ (f _) = 1
  rw [h₁]
  exact (mem_filter.mp σ.property).2.1 j

lemma first_total (B : Fin (n+1)) (N : ℕ) (K : ℝ)
    (h : ∀ ρ : Equiv.Perm (Fin (n+1)), Marked ρ B → K ≤ (recorded N ρ B).card) :
    (firsts B).card * K ≤ count N := by
  choose f hf hf' using first_extension B
  let R (σ : firsts B) := recorded N (f σ) B
  have hd : Set.PairwiseDisjoint (↑(univ : Finset ↥(firsts B))) R := by
    intro σ _ τ _ hst
    apply disjoint_left.mpr
    intro q hσ hτ
    have hq : Reads q (f σ) B := (mem_filter.mp hσ).2
    have he := hq.unique (τ := f τ) (mem_filter.mp hτ).2 (hf σ) (hf τ)
    apply hst
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply (0 : Fin (n+1)).succAboveEmb.injective
    exact (hf' σ j).symm.trans (by rw [he,hf' τ]; rfl)
  have hc : (∑ σ, (R σ).card) ≤ count N := by
    rw [← card_biUnion hd,count,Nat.card_eq_fintype_card]
    exact card_le_univ _
  calc
    (firsts B).card * K = ∑ _σ : firsts B, K := by simp
    _ ≤ ∑ σ, ((R σ).card : ℝ) := sum_le_sum fun σ _ => h _ (hf σ)
    _ ≤ count N := by exact_mod_cast hc

end
end PyramidCount

/- Mathematics from Ziyu Neroli, Counting prime pyramids, Dec 2026.
The cut bound obtained from the goldbach-proofs community arc estimates,
Apache-2.0, works after any permutation of one side of the graph. -/
namespace PyramidCount
open Finset Filter Real
open scoped Classical
noncomputable section

variable {m : ℕ}

theorem terminals : ∀ᶠ m : ℕ in atTop, ∀ N, 2*m ≤ N → N ≤ 2*m+1 →
    ∃ B : Fin m, Terminal N B := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually prime_cut,eventually_ge_atTop 1]
    with m hc hm
  intro N hn hn'
  rcases show N = 2*m ∨ N = 2*m+1 by omega with rfl|rfl
  · exact ⟨⟨m-1,by omega⟩,.inl ⟨rfl,by simp; omega⟩⟩
  let y := Fin.last m
  let X := univ.erase y
  have hx : X.card = m := by simp [X]
  have hu := hc X {y} (by rw [hx,card_singleton])
  have he : ∃ i ∈ X, edge i y = 1 := by
    by_contra! h
    have h0 : block edge X {y} = 0 := by
      simp only [block,sum_singleton]
      exact sum_eq_zero fun i hi => (edge_values i y).resolve_right (h i hi)
    rw [h0,hx,card_singleton] at hu
    have hm' : 0 < (m:ℝ) := by positivity
    simp at hu
    linarith
  obtain ⟨i,hi,hp⟩ := he
  have hn : i.val ≠ m := fun he => (mem_erase.mp hi).1 (Fin.ext he)
  exact ⟨⟨i.val,by omega⟩,.inr ⟨rfl,edge_prime hp⟩⟩

lemma prime_dense : ∀ᶠ m : ℕ in atTop, ∀ ρ : Equiv.Perm (Fin m),
    DenseArcs (arcs ρ) (height m) := by
  filter_upwards [prime_cut] with m hc
  intro ρ X Y h
  have hh := hc (X.map ρ.toEmbedding) Y (by rwa [card_map])
  rw [card_map,block,sum_map] at hh
  rw [height_eq]
  refine hh.trans (ge_of_eq (congrArg (fun x => log (4*(m:ℝ)) * x) ?_))
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (if edge (ρ i) j = 1 then (1:ℝ) else 0) = edge (ρ i) j
  rcases edge_values (ρ i) j with he|he <;> simp [he]

def Ready (m r : ℕ) :=
  height m^3 * r ≤ m ∧
  m + (horizon m*horizon m + horizon m*horizon m)*horizon m ≤ r*horizon m ∧
  ∀ ρ : Equiv.Perm (Fin m), ∃ S, Reserve (arcs ρ) r S ∧ height m^3*S.card ≤ m

theorem ready : ∀ᶠ m : ℕ in atTop, ∃ r, Ready m r := by
  filter_upwards [prime_dense,height_large,height_small 65 64,eventually_ge_atTop 1]
    with m h hh ht hm
  obtain ⟨hd0,hd,hd'⟩ := rank_bounds hm hh.1 hh.2
  obtain ⟨f,r,hf,hf',hf0,hr,hr',hrf,hr0⟩ := reserve_size hh.1 ht
  have hp : 0 < height m := by linarith [hh.1]
  have h1 : 1 ≤ height m := by linarith [hh.1]
  have hdel (i : ℕ) (hi : i ≤ f) : height m^3*i ≤ m := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (pow_pos hp 3).le).trans hf
  obtain ⟨_,_,hb,hb'⟩ := horizon_bounds hh.1
  refine ⟨r,hdel _ hrf,orbit_budget hh.1 ht hb hb' hr,?_⟩
  intro ρ
  obtain ⟨hl,hl'⟩ := ceil_pair (one_le_pow₀ h1 (n := 3))
  obtain ⟨hu,hu'⟩ := ceil_pair (one_le_pow₀ h1 (n := 4))
  obtain ⟨hf1,hdm,hg,hs,hk⟩ := layer_numbers hh.1 hd hd' hf hf' hf0 hl hl'
  have hn := (h ρ).network hp hd hd' hf1 hdm hg hs hk
  have hm' : log m ≤ height m := by
    rw [height_eq]
    exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hu0 : 0 < ⌈height m^4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨S,q,c⟩ := hn.reserve hu0 (slot_decay hm hh.1 hm' hu) hr0
    (slot_numbers hh.1 hf' hf0 hl' hu' hr')
  exact ⟨S,q,hdel _ c⟩

end
end PyramidCount
