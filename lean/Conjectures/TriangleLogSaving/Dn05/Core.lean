import Mathlib
namespace DC1429
abbrev Row := ℕ × ℕ
abbrev Col := ℕ × ℕ × ℕ × ℕ
abbrev num : ℕ := 82990547640
abbrev lim : ℕ := 9218586
abbrev stride : ℕ := 6973568802
def items (c : Col) : List Row :=
  [(c.1,c.2.1), (c.1+stride,c.2.2.1), (c.1+2*stride,c.2.2.2)]
def chk (r : Row) : Bool :=
  let x := r.1
  let p := r.2
  decide (num ≤ 4*x ∧ x < num/2 ∧
    (p = 0 ∨ (p < x/p ∧ p ≤ lim ∧ num < p^3 ∧ x = p*(x/p))))
def facs (r : Row) : List ℕ :=
  (num-r.1) :: (if r.2 = 0 then [r.1] else [r.2, r.1/r.2])
def need (c : Col) : List ℕ := (items c).flatMap facs
def vis (r : Row) : List ℕ :=
  if r.2 = 0 then [] else if r.1/r.2 ≤ lim then [r.2,r.1/r.2] else [r.2]
def ok (r : Row) := chk r = true ∧ ∀ p ∈ facs r, Nat.Prime p

lemma dv {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : 1 < d) (hle : d < p*q) :
    d ∣ p*q ↔ d = p ∨ d = q := by
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨j,hj⟩ := hpd
      rw [hj] at h
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos h) with rfl|rfl
      · exact Or.inl (by simpa using hj)
      · omega
    exact Or.inr (((Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left h)).resolve_left (by omega))
  rintro (rfl|rfl)
  · exact dvd_mul_right _ _
  exact dvd_mul_left _ _

lemma sqne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬∃ r : ℕ, r^2 = p*q := by
  rintro ⟨r,hr⟩
  have hr' : p ∣ r := hp.dvd_of_dvd_pow (n:=2) (hr ▸ dvd_mul_right _ _)
  have hpp : p^2 ∣ p*q := hr ▸ pow_dvd_pow_of_dvd hr' 2
  rw [sq] at hpp
  have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hpp)).resolve_left hp.ne_one
  omega

set_option maxHeartbeats 900000 in
lemma rowFacts (r : Row) (ho : ok r) :
    (1 ≤ r.1 ∧ r.1 ≤ num ∧ num ≤ 4*r.1 ∧ r.1 < num/2 ∧ (num-r.1).Prime ∧
      num < r.1.minFac^3 ∧ ¬∃ t : ℕ, t^2 = r.1) ∧
    (r.1.Prime ↔ r.2 = 0) ∧
    ∀ d : ℕ, 1 < d → d ≤ lim → (vis r).count d = if d ∣ r.1 then 1 else 0 := by
  rcases r with ⟨x,p⟩
  obtain ⟨hc,hp⟩ := ho
  simp only [chk,decide_eq_true_eq] at hc
  simp only [facs,List.mem_cons] at hp
  obtain ⟨hx,hy,hc⟩ := hc
  have hn := hp (num-x) (Or.inl rfl)
  have nlo : 4*lim < num := by decide
  have llo : 4363 ≤ lim := by decide
  refine ⟨⟨by omega,by omega,hx,hy,hn,?_⟩,?_⟩
  · rcases hc with rfl|⟨hlt,_,hb,he⟩
    · have pr := hp x (Or.inr (by simp))
      constructor
      · rw [pr.minFac_eq]
        exact lt_of_lt_of_le (by decide : num < 4363^3) (Nat.pow_le_pow_left (by omega) 3)
      rintro ⟨t,ht⟩
      rw [sq] at ht
      by_cases ht' : t = 1
      · rw [ht',one_mul] at ht
        omega
      exact Nat.not_prime_mul ht' ht' (ht ▸ pr)
    · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
      have pp := hp p (Or.inr (by simp [pn]))
      have pq := hp (x/p) (Or.inr (by simp [pn]))
      have fac : x.minFac = p ∨ x.minFac = x/p := by
        apply ((Nat.minFac_prime (show x ≠ 1 by omega)).dvd_mul.mp (he ▸ Nat.minFac_dvd x : x.minFac ∣ p*(x/p))).imp
        · intro h
          exact ((Nat.dvd_prime pp).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
        · intro h
          exact ((Nat.dvd_prime pq).mp h).resolve_left (Nat.minFac_prime (by omega : x ≠ 1)).ne_one
      exact ⟨hb.trans_le (Nat.pow_le_pow_left (by omega : p ≤ x.minFac) _), he.symm ▸ sqne pp pq hlt⟩
  rcases hc with rfl|⟨hlt,_,_,he⟩
  · have pr := hp x (Or.inr (by simp))
    refine ⟨iff_of_true pr rfl,?_⟩
    intro d hd hD
    have nd : ¬d ∣ x := by rw [Nat.dvd_prime pr]; omega
    simp [vis,nd]
  · have pn : p ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
    have pp := hp p (Or.inr (by simp [pn]))
    have pq := hp (x/p) (Or.inr (by simp [pn]))
    have np : ¬Nat.Prime x := fun h => Nat.not_prime_mul pp.ne_one pq.ne_one (he ▸ h)
    refine ⟨iff_of_false np pn,?_⟩
    intro d hd hD
    have hv : d ∣ x ↔ d = p ∨ d = x/p := by
      exact (Iff.of_eq (congrArg (d ∣ ·) he)).trans (dv pp pq hd (by omega))
    simp only [vis,pn,ite_false,hv]
    split_ifs <;> simp only [List.count_cons,List.count_nil,beq_iff_eq] <;> split_ifs <;> omega
end DC1429
namespace DC1429
def Valid (L : List Col) := ∀ p ∈ L.flatMap need, Nat.Prime p
def RowPr (r : Row) := ∀ p ∈ facs r, Nat.Prime p

lemma p1 {x : ℕ} (h1 : Nat.Prime (num-x)) (h2 : x.Prime) : RowPr (x,0) := by
  intro p hp
  simp only [facs,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> assumption

lemma p2 {x p : ℕ} (h1 : Nat.Prime (num-x)) (h2 : p.Prime) (h3 : Nat.Prime (x/p)) :
    RowPr (x,p) := by
  intro q hq
  simp only [facs,h2.ne_zero,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl <;> assumption

lemma joinP {A B : List Col} (ha : Valid A) (hb : Valid B) : Valid (A ++ B) := by
  intro p hp
  rw [List.flatMap_append,List.mem_append] at hp
  exact hp.elim (ha _) (hb _)
lemma emptyP : Valid [] := by simp [Valid]
lemma nextP {x a b c : ℕ} {L : List Col} (ha : RowPr (x,a)) (hb : RowPr (x+stride,b))
    (hc : RowPr (x+2*stride,c)) (hl : Valid L) : Valid ((x,a,b,c)::L) := by
  intro p hp
  rw [List.flatMap_cons,List.mem_append] at hp
  rcases hp with hp|hp
  · obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp hp
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ha _ hp
    · exact hb _ hp
    exact hc _ hp
  exact hl _ hp
end DC1429
namespace DC1429
def blend : List ℕ → List ℕ → List ℕ
  | [], r => r
  | a::l, r => r.takeWhile (· < a) ++ (a :: blend l (r.dropWhile (· < a)))

def phase : List (List ℕ) → List (List ℕ)
  | a::b::c => blend a b :: phase c
  | l => l

def phases : ℕ → List (List ℕ) → List (List ℕ)
  | 0, x => x
  | n+1, x => phases n (phase x)

def ranking (l : List ℕ) : List ℕ := (phases 16 (l.map fun x => [x])).flatten


theorem blend_perm (l r : List ℕ) : (blend l r).Perm (l ++ r) := by
  induction l generalizing r with
  | nil => simp [blend]
  | cons a l ih =>
    rw [blend]
    refine ((((ih _).cons a).append_left _).trans (List.perm_append_comm.trans ?_))
    simp only [List.cons_append,List.append_assoc]
    refine List.Perm.cons _ (List.Perm.append_left _ (List.perm_append_comm.trans ?_))
    rw [List.takeWhile_append_dropWhile]

lemma phase_perm (l : List (List ℕ)) : (phase l).flatten.Perm l.flatten := by
  match l with
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | a::b::c =>
    simp only [phase,List.flatten_cons]
    rw [← List.append_assoc]
    exact (blend_perm _ _).append (phase_perm c)

lemma phases_perm (n : ℕ) (l : List (List ℕ)) : (phases n l).flatten.Perm l.flatten := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (ih (phase l)).trans (phase_perm l)

lemma ranking_perm (l : List ℕ) : (ranking l).Perm l := by
  refine (phases_perm 16 _).trans ?_
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact ih.cons _
end DC1429
namespace DC1429
def base (L : List Col) := (L.map Prod.fst).toFinset
def cloud (L : List Row) := (L.map Prod.fst).toFinset
def column (x : ℕ) := Finset.image (fun i => x + (2 * 3^21 / 3)*i) (Finset.range 3)
def countP (L : List Row) := (L.filter fun r => decide (r.2 = 0)).length

lemma cloud_eq (L : List Col) : (base L).biUnion column = cloud (L.flatMap items) := by
  have he (x : ℕ) : column x = {x,x+stride,x+2*stride} := by
    unfold column
    rw [show Finset.range 3 = {0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton, Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    rfl
  ext x
  simp only [Finset.mem_biUnion,base,List.mem_toFinset,List.mem_map,cloud,List.mem_flatMap]
  constructor
  · rintro ⟨a,⟨c,hc,rfl⟩,hx⟩
    rw [he,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨_,⟨c,hc,List.mem_cons_self⟩,rfl⟩
    · exact ⟨_,⟨c,hc,List.mem_cons_of_mem _ List.mem_cons_self⟩,rfl⟩
    · exact ⟨_,⟨c,hc,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,rfl⟩
  rintro ⟨r,⟨c,hc,hr⟩,rfl⟩
  refine ⟨_,⟨c,hc,rfl⟩,?_⟩
  rw [he]
  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp

lemma cardP (L : List Row) (okL : ∀ r ∈ L, ok r) (nod : (L.map Prod.fst).Nodup) :
    ((cloud L).filter Nat.Prime).card = countP L := by
  rw [cloud,List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _), List.filter_map,List.length_map]
  unfold countP
  congr 1
  apply List.filter_congr
  intro r hr
  simp [(rowFacts _ (okL _ hr)).2.1]

lemma cardD (L : List Row) (okL : ∀ r ∈ L, ok r) (nod : (L.map Prod.fst).Nodup)
    (d : ℕ) (hd : 1 < d) (hD : d ≤ lim) :
    ((cloud L).filter (d ∣ ·)).card = (L.flatMap vis).count d := by
  rw [cloud,List.filter_toFinset,List.toFinset_card_of_nodup (nod.filter _)]
  clear nod
  induction L with
  | nil => simp
  | cons r l ih =>
    have eq := (rowFacts _ (okL r (by simp))).2.2 d hd hD
    have rec' := ih fun a ha => okL a (by simp [ha])
    rw [List.map_cons,List.flatMap_cons,List.count_append,eq,List.filter_cons]
    split <;> simp_all [Nat.add_comm]


def increases : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::t => decide (a < b) && increases (b::t)

lemma chain {l : List ℕ} (h : increases l = true) : l.IsChain (· < ·) := by
  match l with
  | [] => exact List.isChain_nil
  | [a] => exact List.isChain_singleton _
  | a::b::t =>
    simp only [increases,Bool.and_eq_true,decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, chain h.2⟩

end DC1429

namespace DN1439

lemma parity {r : ℕ} (hr : r < 4) (f g : Fin 4 → Fin r → ℕ) :
    ∃ B : Finset (Fin 4), B.Nonempty ∧ ∀ i,
      (∑ j ∈ B, f j i) % 2 = (∑ j ∈ B, g j i) % 2 := by
  let a (i : Fin r) (j : Fin 4) := f j i + g j i
  let c (S : Finset (Fin 4)) (i : Fin r) : Fin 2 :=
    ⟨(∑ j ∈ S, a i j) % 2, Nat.mod_lt _ (by decide)⟩
  have hv : Fintype.card (Fin r → Fin 2) < Fintype.card (Finset (Fin 4)) := by
    rw [Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) hr
  obtain ⟨S,T,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt c hv
  have sub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  refine ⟨(S ∪ T) \ (S ∩ T),?_,?_⟩
  · apply Finset.sdiff_nonempty.mpr
    intro h
    apply ne
    exact Finset.Subset.antisymm
      (Finset.subset_union_left.trans (h.trans Finset.inter_subset_right))
      (Finset.subset_union_right.trans (h.trans Finset.inter_subset_left))
  intro i
  have he : (∑ j ∈ S, a i j) % 2 = (∑ j ∈ T, a i j) % 2 :=
    congrArg Fin.val (congrFun e i)
  have hi := Finset.sum_union_inter (f := a i) (s₁ := S) (s₂ := T)
  have hd := Finset.sum_sdiff (f := a i) sub
  have ha : (∑ j ∈ (S ∪ T) \ (S ∩ T), a i j) % 2 = 0 := by omega
  unfold a at ha
  rw [Finset.sum_add_distrib] at ha
  omega

lemma pigeon (A : Finset ℕ) (col : ℕ → Finset ℕ)
    (hne : ∀ x, (col x).Nonempty) (S T : Fin 4 → Finset ℕ)
    (hs : ∀ j, S j ⊆ A) (ht : ∀ j, T j ⊆ A)
    (ps : Pairwise fun j k => Disjoint ((S j).biUnion col) ((S k).biUnion col))
    (pt : Pairwise fun j k => Disjoint ((T j).biUnion col) ((T k).biUnion col))
    (same : ∀ j, ∀ d ∈ Finset.Icc 1 9218586, (((S j).biUnion col).filter (d ∣ ·)).card =
      (((T j).biUnion col).filter (d ∣ ·)).card)
    (glt : ∀ j, (((T j).biUnion col).filter Nat.Prime).card <
      (((S j).biUnion col).filter Nat.Prime).card)
    (r : ℕ) (U : Fin r → Finset ℕ)
    (det : ∀ P Q : Finset ℕ, P ⊆ A → Q ⊆ A →
      (∀ d ∈ Finset.Icc 1 9218586, ((P.biUnion col).filter (d ∣ ·)).card =
        ((Q.biUnion col).filter (d ∣ ·)).card) →
      (∀ i, (P ∩ U i).card % 2 = (Q ∩ U i).card % 2) →
      ((P.biUnion col).filter Nat.Prime).card = ((Q.biUnion col).filter Nat.Prime).card) :
    4 ≤ r := by
  by_contra! hr
  obtain ⟨B,hB,hp⟩ := parity hr (fun j i => (S j ∩ U i).card)
    (fun j i => (T j ∩ U i).card)
  have rows (F : Fin 4 → Finset ℕ)
      (p : Pairwise fun j k => Disjoint ((F j).biUnion col) ((F k).biUnion col))
      (f : ℕ → Prop) [DecidablePred f] :
      (((B.biUnion F).biUnion col).filter f).card =
        ∑ j ∈ B, (((F j).biUnion col).filter f).card := by
    rw [Finset.biUnion_biUnion,Finset.filter_biUnion]
    exact Finset.card_biUnion (fun _ _ _ _ h => (p h).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have cnt (F : Fin 4 → Finset ℕ)
      (p : Pairwise fun j k => Disjoint ((F j).biUnion col) ((F k).biUnion col))
      (i : Fin r) : (B.biUnion F ∩ U i).card = ∑ j ∈ B, (F j ∩ U i).card := by
    rw [Finset.biUnion_inter]
    apply Finset.card_biUnion
    intro j _ k _ hjk
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨y,hy'⟩ := hne x
    exact Finset.disjoint_left.mp (p hjk)
      (Finset.mem_biUnion.mpr ⟨x,(Finset.mem_inter.mp hx).1,hy'⟩)
      (Finset.mem_biUnion.mpr ⟨x,(Finset.mem_inter.mp hy).1,hy'⟩)
  have he := det (B.biUnion S) (B.biUnion T) (Finset.biUnion_subset.mpr fun j _ => hs j)
    (Finset.biUnion_subset.mpr fun j _ => ht j) (by
      intro d hd
      rw [rows S ps,rows T pt]
      exact Finset.sum_congr rfl fun j _ => same j d hd) (by
      intro i
      rw [cnt S ps,cnt T pt]
      exact hp i)
  rw [rows S ps,rows T pt] at he
  exact (Finset.sum_lt_sum_of_nonempty hB (fun j _ => glt j)).ne he.symm
end DN1439
namespace DN1439
open DC1429

abbrev k : ℕ := 3^20
def col (j : ℕ) : Finset ℕ :=
  (Finset.range 3).image (fun i => num/4 + 1 + 2*(j+k*i))
def A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  num ≤ 4*x ∧ 2*x < num ∧ (num-x).Prime ∧ num < x.minFac^3 ∧ x.sqrt^2 ≠ x
def inputs (L : List Col) := (base L).image (fun x => (x-(num/4+1))/2)
def cloudL (L : List Col) := cloud (L.flatMap items)
def seen (L : List Col) := (L.flatMap items).flatMap vis
def sorted (L : List Col) := ranking ((L.flatMap items).map Prod.fst)
def primeCount (L : List Col) := countP (L.flatMap items)

lemma sparse (L : List Col) (hL : ∀ r ∈ L.flatMap items, ok r) :
    inputs L ⊆ A ∧ (inputs L).biUnion col = cloudL L := by
  have data (x : ℕ) (hx : x ∈ cloudL L) :
      num ≤ 4*x ∧ 2*x < num ∧ (num-x).Prime ∧ num < x.minFac^3 ∧ x.sqrt^2 ≠ x := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨_,_,hl,hu,hp,hf,hs⟩ := (rowFacts r (hL r hr)).1
    exact ⟨hl,by omega,hp,hf,fun h => hs ⟨_,h⟩⟩
  have sub (x : ℕ) (hx : x ∈ base L) : column x ⊆ cloudL L := by
    intro y hy
    rw [cloudL,←cloud_eq]
    exact Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  have eq (x : ℕ) (hx : x ∈ base L) :
      (x-(num/4+1))/2 < k ∧ col ((x-(num/4+1))/2) = column x := by
    have hm : ∀ i < 3, x+stride*i ∈ cloudL L := by
      intro i hi
      exact sub x hx (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,by rfl⟩)
    have lo := data x (by simpa using hm 0 (by decide))
    have hi := (data _ (hm 2 (by decide))).2.1
    have hp := lo.2.2.1.eq_two_or_odd
    have hl := lo.1
    have en : num/4+1+2*((x-(num/4+1))/2) = x := by
      unfold num stride at *
      omega
    constructor
    · change (x-(num/4+1))/2 < 3486784401
      unfold num stride at *
      omega
    unfold col column
    apply Finset.image_congr
    intro i _
    dsimp only
    rw [show 2 * 3^21 / 3 = 2*k by decide,Nat.mul_add,←Nat.add_assoc,en,Nat.mul_assoc]
  constructor
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (eq x hx).1,?_⟩
    rw [(eq _ hx).2]
    exact fun y hy => data y (sub x hx hy)
  ext y
  rw [cloudL,←cloud_eq]
  constructor
  · intro h
    obtain ⟨j,hj,hy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    rw [(eq _ hx).2] at hy
    exact Finset.mem_biUnion.mpr ⟨x,hx,hy⟩
  · intro h
    obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,by rwa [(eq _ hx).2]⟩

def Sound (L : List Col) : Prop :=
  (∀ r ∈ L.flatMap items, ok r) ∧ ((L.flatMap items).map Prod.fst).Nodup

theorem unpack (L : List Col) (hp : Valid L) (hchk : (L.flatMap items).all chk = true)
    (hg : increases (sorted L) = true) : Sound L := by
  refine ⟨?_,(ranking_perm _).nodup_iff.mp (List.isChain_iff_pairwise.mp (chain hg)).nodup⟩
  intro r hr
  refine ⟨List.all_eq_true.mp hchk _ hr,fun p h => hp p ?_⟩
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr ⟨r,hr,h⟩⟩

theorem matched (L M : List Col) (hl : Sound L) (hm : Sound M)
    (hLen : (L.flatMap items).length = (M.flatMap items).length)
    (hVis : ranking (seen L) = ranking (seen M)) :
    ∀ d ∈ Finset.Icc 1 lim, ((cloudL L).filter (d ∣ ·)).card =
      ((cloudL M).filter (d ∣ ·)).card := by
  intro d hd
  obtain ⟨hd,hD⟩ := Finset.mem_Icc.mp hd
  rcases hd.eq_or_lt with rfl | hd
  · simp only [one_dvd,Finset.filter_true,cloudL,cloud,List.toFinset_card_of_nodup hl.2,
      List.toFinset_card_of_nodup hm.2,List.length_map,hLen]
  rw [cloudL,cloudL,cardD _ hl.1 hl.2 d hd hD,cardD _ hm.1 hm.2 d hd hD]
  have e (l : List ℕ) : (ranking l).count d = l.count d := (ranking_perm _).count_eq d
  unfold seen at hVis
  rw [← e,← e ((M.flatMap items).flatMap vis),←hVis]
end DN1439

namespace DN1439
open DC1429

def serial (L : Fin 4 → List Col) :=
  (List.ofFn (fun i => ((L i).flatMap items).map Prod.fst)).flatten

lemma separate (L : Fin 4 → List Col) (hs : increases (ranking (serial L)) = true) :
    Pairwise fun i j => Disjoint (cloudL (L i)) (cloudL (L j)) := by
  have h : (serial L).Nodup :=
    (ranking_perm _).nodup_iff.mp (List.isChain_iff_pairwise.mp (chain hs)).nodup
  have p := List.pairwise_ofFn.mp (List.nodup_flatten.mp h).2
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain hj|hi := lt_or_gt_of_ne hij
  · exact p hj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  · exact p hi (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)

theorem solve (L M : Fin 4 → List Col) (hl : ∀ i, Sound (L i)) (hm : ∀ i, Sound (M i))
    (pl : increases (ranking (serial L)) = true)
    (pm : increases (ranking (serial M)) = true)
    (hlens : ∀ i, ((L i).flatMap items).length = ((M i).flatMap items).length)
    (hvs : ∀ i, ranking (seen (L i)) = ranking (seen (M i)))
    (hds : ∀ i, primeCount (M i) < primeCount (L i)) :
    ∀ (r : ℕ) (U : Fin r → Finset ℕ), (∀ i, U i ⊆ A) →
      (∀ S T : Finset ℕ, S ⊆ A → T ⊆ A →
        (∀ d ∈ Finset.Icc 1 lim, ((S.biUnion col).filter (d ∣ ·)).card =
          ((T.biUnion col).filter (d ∣ ·)).card) →
        (∀ i, (S ∩ U i).card % 2 = (T ∩ U i).card % 2) →
        ((S.biUnion col).filter Nat.Prime).card = ((T.biUnion col).filter Nat.Prime).card) →
      4 ≤ r := by
  intro r U _ hd
  have hs (i) := sparse _ (hl i).1
  have ht (i) := sparse _ (hm i).1
  refine pigeon A col (fun j => ⟨_,Finset.mem_image.mpr ⟨0,by decide,rfl⟩⟩)
    (fun i => inputs (L i)) (fun i => inputs (M i))
    (fun i => (hs i).1) (fun i => (ht i).1) ?_ ?_ ?_ ?_ r U hd
  · intro i j hij
    rw [(hs i).2,(hs j).2]
    exact separate L pl hij
  · intro i j hij
    rw [(ht i).2,(ht j).2]
    exact separate M pm hij
  · intro i d hd
    rw [(hs i).2,(ht i).2]
    exact matched _ _ (hl i) (hm i) (hlens i) (hvs i) _ hd
  · intro i
    rw [(hs i).2,(ht i).2,cloudL,cloudL,cardP _ (hm i).1 (hm i).2,cardP _ (hl i).1 (hl i).2]
    exact hds i
end DN1439
