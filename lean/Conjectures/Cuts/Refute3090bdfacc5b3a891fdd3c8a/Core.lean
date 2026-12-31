import Mathlib
namespace R3090DC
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
end R3090DC
namespace R3090DC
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
end R3090DC
namespace R3090DC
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
end R3090DC
namespace R3090DC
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

end R3090DC

namespace R3090DN
open R3090DC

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
end R3090DN

namespace R3090LP
def upper (p : ℕ → ℕ) (i : Fin 20) : List ℕ :=
  if i.val < 10 then [] else if i.val < 15 then [p (i.val-10)] else []
def lower (p : ℕ → ℕ) (i : Fin 20) : List ℕ :=
  if i.val < 15 then [] else [p (i.val-15),p ((i.val-14) % 5)]
def gain (i : Fin 20) : ℕ := if i.val < 10 then 1 else if i.val < 15 then 0 else 1
def rows (S : Finset ℕ) := S.biUnion R3090DN.col
def mass (S : Finset ℕ) := ((rows S).filter Nat.Prime).card
def divs (S : Finset ℕ) (d : ℕ) := ((rows S).filter (d ∣ ·)).card
end R3090LP

namespace R3090LP
open R3090DC R3090DN

def serial (L M : Fin 20 → List Col) :=
  (List.ofFn (fun i => ((L i ++ M i).map Prod.fst))).flatten

lemma sep_base (L M : List Col)
    (hl : ∀ r ∈ L.flatMap items, ok r) (hm : ∀ r ∈ M.flatMap items, ok r)
    (h : Disjoint (base L) (base M)) : Disjoint (cloudL L) (cloudL M) := by
  have bound (B : List Col) (hb : ∀ r ∈ B.flatMap items, ok r) (x) (hx : x ∈ base B) :
      num ≤ 4*x ∧ x+2*stride < num/2 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have h₀ := (rowFacts _ (hb _ (List.mem_flatMap.mpr
      ⟨c,hc,List.mem_cons_self⟩))).1.2.2.1
    have h₂ := (rowFacts _ (hb _ (List.mem_flatMap.mpr
      ⟨c,hc,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))).1.2.2.2.1
    exact ⟨h₀,h₂⟩
  rw [cloudL,cloudL,←cloud_eq,←cloud_eq]
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨y,hy,hyz⟩ := Finset.mem_biUnion.mp hz'
  have b₁ := bound L hl x hx
  have b₂ := bound M hm y hy
  obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hxz
  obtain ⟨j,hj,hjy⟩ := Finset.mem_image.mp hyz
  have eq : x = y := by
    change x+6973568802*i=z at hix
    change y+6973568802*j=z at hjy
    unfold num stride at b₁ b₂
    omega
  exact Finset.disjoint_left.mp h hx (eq.symm ▸ hy)

def Packed (p : ℕ → ℕ) (i : Fin 20) (L M : List Col) : Prop :=
  Sound L ∧ Sound M ∧
  (L.flatMap items).length = (M.flatMap items).length ∧
  ranking (seen L ++ lower p i) = ranking (seen M ++ upper p i) ∧
  (lower p i).count 1 = (upper p i).count 1 ∧
  primeCount L = primeCount M + gain i

lemma divisors (p : ℕ → ℕ) (i : Fin 20) (L M : List Col) (h : Packed p i L M) :
    ∀ d ∈ Finset.Icc 1 lim, divs (inputs L) d + (lower p i).count d =
      divs (inputs M) d + (upper p i).count d := by
  obtain ⟨hl,hm,hLen,hVis,h₁,_⟩ := h
  intro d hd
  unfold divs rows
  rw [(sparse _ hl.1).2,(sparse _ hm.1).2]
  obtain ⟨hd,hD⟩ := Finset.mem_Icc.mp hd
  rcases hd.eq_or_lt with rfl | hd
  · simp only [one_dvd,Finset.filter_true,cloudL,cloud,List.toFinset_card_of_nodup hl.2,
      List.toFinset_card_of_nodup hm.2,List.length_map,hLen,h₁]
  rw [cloudL,cloudL,cardD _ hl.1 hl.2 d hd hD,cardD _ hm.1 hm.2 d hd hD]
  have e (l : List ℕ) : (ranking l).count d = l.count d := (ranking_perm _).count_eq d
  change (seen L).count d + _ = (seen M).count d + _
  rw [← List.count_append,← List.count_append,← e,hVis,e]

end R3090LP
namespace R3090LP
open R3090DC R3090DN
lemma union_cloud (L M : List Col) : cloudL (L ++ M) = cloudL L ∪ cloudL M := by
  simp [cloudL,cloud,List.flatMap_append]
lemma union_ok (L M : List Col) (hl : Sound L) (hm : Sound M) :
    ∀ r ∈ (L ++ M).flatMap items, ok r := by
  intro r hr
  rw [List.flatMap_append,List.mem_append] at hr
  exact hr.elim (hl.1 _) (hm.1 _)

set_option maxHeartbeats 900000 in
lemma summary (p : ℕ → ℕ) (L M : Fin 20 → List Col)
    (h : ∀ i, Packed p i (L i) (M i))
    (hs : increases (ranking (serial L M)) = true) :
    let S := fun i => inputs (L i)
    let T := fun i => inputs (M i)
    (∀ i, S i ⊆ A) ∧ (∀ i, T i ⊆ A) ∧
    (∀ i, Disjoint (rows (S i)) (rows (T i))) ∧
    (Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j))) ∧
    (∀ i d, d ∈ Finset.Icc 1 lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d) ∧
    (∀ i, mass (S i) = mass (T i) + gain i) := by
  have hn : (serial L M).Nodup :=
    (ranking_perm _).nodup_iff.mp (List.isChain_iff_pairwise.mp (chain hs)).nodup
  have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp hn).2
  have hl (i) := (h i).1
  have hm (i) := (h i).2.1
  have ol (i) := sparse _ (hl i).1
  have om (i) := sparse _ (hm i).1
  have ou (i) := union_ok _ _ (hl i) (hm i)
  refine ⟨fun i => (ol i).1,fun i => (om i).1,?_,?_,
    fun i => divisors _ _ _ _ (h i),?_⟩
  · intro i
    unfold rows
    rw [(ol i).2,(om i).2]
    have hd : ((L i ++ M i).map Prod.fst).Nodup :=
      (List.nodup_flatten.mp hn).1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [List.map_append,List.nodup_append] at hd
    apply sep_base _ _ (hl i).1 (hm i).1
    exact Finset.disjoint_left.mpr fun x hx hy =>
      hd.2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · intro i j hij
    unfold rows
    rw [(ol i).2,(om i).2,(ol j).2,(om j).2,←union_cloud,←union_cloud]
    apply sep_base _ _ (ou i) (ou j)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain hij|hji := lt_or_gt_of_ne hij
    · exact hp hij (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    exact hp hji (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)
  · intro i
    unfold mass rows
    rw [(ol i).2,(om i).2,cloudL,cloudL,cardP _ (hl i).1 (hl i).2,
      cardP _ (hm i).1 (hm i).2]
    exact (h i).2.2.2.2.2
end R3090LP

namespace R3090LP
def roots : ℕ → ℕ
  | 0 => 655471
  | 1 => 696079
  | 2 => 465317
  | 3 => 359837
  | 4 => 418813
  | _ => 0
end R3090LP

namespace R3090LP
open Finset
private def joint (k h : ℕ) (S T : Finset ℕ) : ZMod 2 :=
  ∑ x ∈ S, ∑ y ∈ T, if (x+h) % k = y then 1 else 0

private lemma joint_split (k h : ℕ) {S A : Finset ℕ} (hs : S ⊆ A) (R : Finset ℕ) :
    joint k h (A \ S) R + joint k h S R = joint k h A R ∧
    joint k h R (A \ S) + joint k h R S = joint k h R A := by
  unfold joint
  refine ⟨sum_sdiff hs,?_⟩
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => sum_sdiff hs)

private lemma joint_self (k h : ℕ) (S : Finset ℕ) :
    (((S.filter fun j => (j+h) % k ∈ S).card : ℕ) : ZMod 2) = joint k h S S := by
  unfold joint
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole,filter_eq]
  split <;> simp

theorem linear (A : Finset ℕ) (k : ℕ) :
    let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
    let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
    ∃ v : ℕ → ℕ → ZMod 2, ∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → ∀ h,
      b S h = b T h ↔ (∑ j ∈ S, v j h) = (∑ j ∈ T, v j h) := by
  intro C b
  let v (j h : ℕ) : ZMod 2 :=
    (∑ y ∈ A, if (j+h) % k = y then 1 else 0) +
    (∑ x ∈ A, if (x+h) % k = j then 1 else 0)
  have eq (S : Finset ℕ) (hs : S ⊆ A) (h : ℕ) :
      ((C S h + C (A \ S) h : ℕ) : ZMod 2) = joint k h A A + ∑ j ∈ S, v j h := by
    unfold C v
    rw [Nat.cast_add,joint_self,joint_self,sum_add_distrib,
      sum_comm (s:=S) (t:=A) (f:=fun j x => if (x+h) % k = j then (1:ZMod 2) else 0)]
    change _ = joint k h A A + (joint k h S A + joint k h A S)
    rw [←(joint_split k h hs A).1,←(joint_split k h hs (A \ S)).2,←(joint_split k h hs S).1]
    have two (x : ZMod 2) : x+x=0 := by
      rw [←two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]
    calc
      _ = joint k h S S + joint k h (A \ S) (A \ S) +
        (joint k h S A + joint k h S A) +
        (joint k h (A \ S) S + joint k h (A \ S) S) := by rw [two,two,add_zero,add_zero]
      _ = _ := by abel
  refine ⟨v, fun S T hs ht h => ?_⟩
  unfold b
  rw [←ZMod.natCast_eq_natCast_iff',eq S hs,eq T ht]
  exact add_right_inj _
end R3090LP


namespace R3090LP

def matching (C : Finset (Fin 5)) := ∀ i ∈ C, i+1 ∉ C

private abbrev V := Fin 12 → ZMod 2
private abbrev W := Fin 10 → ZMod 2

private def encode (f : Fin 10 → V) : W →ₗ[ZMod 2] V where
  toFun w := ∑ i, w i • f i
  map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c w; simp [Finset.smul_sum,mul_smul]

private def cols (w : W) : Finset (Fin 10) := Finset.univ.filter fun i => w i = 1

private lemma bit (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide
private lemma evenV (x : V) : x+x=0 := by
  ext i
  exact (show ∀ a : ZMod 2, a+a=0 by decide) (x i)

private lemma sumcols (f : Fin 10 → V) (w : W) :
    (∑ i ∈ cols w, f i) = encode f w := by
  rw [cols,Finset.sum_filter]
  change _ = ∑ i, w i • f i
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bit (w i) with h|h <;> simp [h]

private def matrix (f : Fin 10 → V) (g : Fin 5 → V) :
    (W × ZMod 2 × ZMod 2) →ₗ[ZMod 2] V where
  toFun t := encode f t.1 + (t.2.1 • g 0 + t.2.2 • g 2)
  map_add' := by intro a b; simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel
  map_smul' := by intro a b; simp [smul_add,mul_smul]

set_option maxHeartbeats 1200000 in
theorem pigeon (f : Fin 10 → (Fin 12 → ZMod 2)) (g : Fin 5 → (Fin 12 → ZMod 2)) :
    ∃ (D : Finset (Fin 10)) (C B : Finset (Fin 5)), matching C ∧ matching B ∧
      (∑ i ∈ D, f i) + (∑ i ∈ C, g i) = ∑ i ∈ B, g i ∧ D.card + C.card ≠ B.card := by
  by_contra! h
  have zero (w : W) (C : Finset (Fin 5)) (hc : matching C)
      (e : encode f w + ∑ i ∈ C, g i = 0) : w = 0 ∧ C = ∅ := by
    have he := h (cols w) C ∅ hc (by simp [matching]) (by rw [sumcols,Finset.sum_empty,e])
    rw [Finset.card_empty] at he
    obtain ⟨hd,hh⟩ := Nat.add_eq_zero_iff.mp he
    refine ⟨?_,Finset.card_eq_zero.mp hh⟩
    ext i
    rcases bit (w i) with l|l
    · exact l
    · have hi : i ∈ cols w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩
      rw [Finset.card_eq_zero.mp hd] at hi
      exact False.elim (Finset.notMem_empty _ hi)
  have ker (x : W × ZMod 2 × ZMod 2) (hx : matrix f g x = 0) : x = 0 := by
    rcases x with ⟨w,a,b⟩
    change encode f w + (a • g 0 + b • g 2) = 0 at hx
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp only
      [zero_smul,one_smul,zero_add,add_zero] at hx
    · have z := (zero w ∅ (by simp [matching]) (by simpa using hx)).1
      exact Prod.ext z rfl
    · have z := (zero w {2} (by unfold matching; decide) (by simpa using hx)).2
      simp at z
    · have z := (zero w {0} (by unfold matching; decide) (by simpa using hx)).2
      simp at z
    · have z := (zero w {0,2} (by unfold matching; decide)
        (by rw [Finset.sum_pair (by decide : (0:Fin 5) ≠ 2)]; exact hx)).2
      simp at z
  have sur : Function.Surjective (matrix f g) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩).2
    · intro x y e
      exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))
    · simp [V,W,ZMod.card]
  have color (i : Fin 5) :
      ∃ (w : W) (c : Bool), g i = encode f w + (if c then g 0 else g 2) := by
    obtain ⟨⟨w,a,b⟩,he⟩ := sur (g i)
    change encode f w + (a • g 0 + b • g 2) = g i at he
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp only
      [zero_smul,one_smul,zero_add,add_zero] at he
    · have z := (zero w {i} (by
        simp [matching,show i + 1 ≠ i by exact (show ∀ j : Fin 5, j+1 ≠ j by decide) i])
        (by rw [Finset.sum_singleton,he,evenV])).2
      simp at z
    · exact ⟨w,false,he.symm⟩
    · exact ⟨w,true,he.symm⟩
    · have z := h (cols w) {0,2} {i} (by unfold matching;decide)
        (by simp [matching,show i + 1 ≠ i by exact (show ∀ j : Fin 5, j+1 ≠ j by decide) i])
        (by rw [sumcols,Finset.sum_pair (by decide : (0:Fin 5) ≠ 2),Finset.sum_singleton,he])
      rw [Finset.card_pair (by decide : (0:Fin 5) ≠ 2),Finset.card_singleton] at z
      omega
  choose w c hc using color
  have edge (i j : Fin 5) (ne : i ≠ j) (m : matching {i,j}) : c i ≠ c j := by
    intro e
    have z := (zero (w i + w j) {i,j} m (by
      rw [Finset.sum_pair ne,map_add,hc i,hc j,e,add_add_add_comm (encode f (w i))
        (if c j then g 0 else g 2) (encode f (w j)),evenV,add_zero,evenV])).2
    simp at z
  have h₁ := edge 0 2 (by decide) (by unfold matching;decide)
  have h₂ := edge 2 4 (by decide) (by unfold matching;decide)
  have h₃ := edge 4 1 (by decide) (by unfold matching;decide)
  have h₄ := edge 1 3 (by decide) (by unfold matching;decide)
  have h₅ := edge 3 0 (by decide) (by unfold matching;decide)
  exact (show ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False by
    intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp) _ _ _ _ _ h₁ h₂ h₃ h₄ h₅

end R3090LP

namespace R3090LP
open Finset
private def alone (i : Fin 10) : Fin 20 := ⟨i.val,by omega⟩
private def vertex (i : Fin 5) : Fin 20 := ⟨10+i.val,by omega⟩
private def link (i : Fin 5) : Fin 20 := ⟨15+i.val,by omega⟩
private def activate (D : Finset (Fin 10)) (C : Finset (Fin 5)) :=
  D.image alone ∪ (C.image vertex ∪ (C.image (fun i => vertex (i+1)) ∪ C.image link))

private lemma activeSum {M : Type} [AddCommMonoid M] (D : Finset (Fin 10))
    (C : Finset (Fin 5)) (hc : matching C) (f : Fin 20 → M) :
    ∑ i ∈ activate D C, f i = (∑ i ∈ D, f (alone i)) +
      ∑ i ∈ C, (f (vertex i) + (f (vertex (i+1)) + f (link i))) := by
  have ai : Function.Injective alone := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin 20 => x.val) h)
  have vi : Function.Injective vertex := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 10+i.val = 10+j.val))
  have li : Function.Injective link := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 15+i.val = 15+j.val))
  have ni : Function.Injective (fun i => vertex (i+1)) :=
    fun _ _ h => add_right_cancel (vi h)
  have left (i : Fin 10) (j : Fin 5) : alone i ≠ vertex j := by
    intro e
    have : i.val = 10+j.val := congrArg Fin.val e
    omega
  have right (i : Fin 10) (j : Fin 5) : alone i ≠ link j := by
    intro e
    have : i.val = 15+j.val := congrArg Fin.val e
    omega
  have apart (i j : Fin 5) : vertex i ≠ link j := by
    intro e
    have : 10+i.val = 15+j.val := congrArg Fin.val e
    omega
  have sep (A B : Finset (Fin 5)) :
      Disjoint (A.image vertex) (B.image link) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp k
    exact apart i j e.symm
  have h₁ : Disjoint (D.image alone)
      (C.image vertex ∪ (C.image (fun i => vertex (i+1)) ∪ C.image link)) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp only [mem_union,mem_image] at k
    rcases k with ⟨j,_,e⟩ | ⟨j,_,e⟩ | ⟨j,_,e⟩
    · exact left i j e.symm
    · exact left i (j+1) e.symm
    · exact right i j e.symm
  have h₂ : Disjoint (C.image vertex) (C.image (fun i => vertex (i+1)) ∪ C.image link) := by
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,sep C C⟩
    intro x h k
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,e⟩ := mem_image.mp k
    exact hc j hj ((vi e).symm ▸ hi)
  have h₃ : Disjoint (C.image (fun i => vertex (i+1))) (C.image link) := by
    refine disjoint_left.mpr fun x h k => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp k
    exact apart (i+1) j e.symm
  rw [activate,sum_union h₁,sum_union h₂,sum_union h₃,sum_image ai.injOn,
    sum_image vi.injOn,sum_image ni.injOn,sum_image li.injOn,sum_add_distrib,sum_add_distrib]

private lemma activeGain (D : Finset (Fin 10)) (C : Finset (Fin 5)) (hc : matching C) :
    ∑ i ∈ activate D C, gain i = D.card + C.card := by
  have x (i : Fin 10) : gain (alone i) = 1 := by simp [gain,alone]
  have y (i : Fin 5) : gain (vertex i) = 0 := by
    simp [gain,vertex,show 10+i.val < 15 by omega]
  have z (i : Fin 5) : gain (link i) = 1 := by
    simp [gain,link,show ¬15+i.val < 10 by omega]
  rw [activeSum D C hc]
  simp [x,y,z]

private lemma activeBalance (D : Finset (Fin 10)) (C : Finset (Fin 5)) (hc : matching C)
    (p : ℕ → ℕ) (d : ℕ) :
    (∑ i ∈ activate D C, (lower p i).count d) = ∑ i ∈ activate D C, (upper p i).count d := by
  rw [activeSum D C hc,activeSum D C hc]
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i _
    simp [lower,upper,alone,show i.val < 15 by omega]
  intro i _
  have y (j : Fin 5) : upper p (vertex j) = [p j.val] ∧ lower p (vertex j) = [] := by
    simp [lower,upper,vertex,show 10+j.val < 15 by omega]
  have z : lower p (link i) = [p i.val, p (i+1).val] ∧ upper p (link i) = [] := by
    have h : (i+1).val = (15+i.val-14) % 5 := by
      rw [Fin.val_add];congr 1;change i.val + 1 = _;omega
    simp [h,lower,upper,link,show ¬15+i.val < 10 by omega]
  rw [(y i).1,(y i).2,(y (i+1)).1,(y (i+1)).2,z.1,z.2]
  simp only [List.count_cons,List.count_nil,zero_add,add_zero]
  exact add_comm _ _
end R3090LP

namespace R3090LP
open Finset R3090DN R3090DC
private def selectSide (S T : Fin 20 → Finset ℕ) (E : Finset (Fin 20)) (i : Fin 20) :=
  if i ∈ E then S i else T i
private def chooseSide (S T : Fin 20 → Finset ℕ) (E : Finset (Fin 20)) :=
  univ.biUnion (selectSide S T E)
private lemma everySum {M : Type} [AddCommMonoid M] (S T : Fin 20 → Finset ℕ)
    (E : Finset (Fin 20)) (f : Finset ℕ → M) (l r : Fin 20 → M)
    (h : ∀ i, f (S i) + l i = f (T i) + r i) :
    (∑ i, f (selectSide S T E i)) + (∑ i ∈ E, l i) =
    (∑ i, f (T i)) + (∑ i ∈ E, r i) := by
  have narrow (w : Fin 20 → M) :
      (∑ i, if i ∈ E then w i else 0) = ∑ i ∈ E, w i := by
    rw [← sum_filter]
    simp
  rw [← narrow l,← narrow r,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ E
  · simpa [selectSide,hi] using h i
  · simp [selectSide,hi]

private lemma signatures {M : Type} [AddCommGroup M] (S T : Fin 20 → Finset ℕ)
    (E : Finset (Fin 20)) (w : ℕ → M)
    (dis : Pairwise fun i j => Disjoint (selectSide S T E i) (selectSide S T E j)) :
    (∑ j ∈ chooseSide S T E, w j) =
      (∑ i, ∑ j ∈ T i, w j) + ∑ i ∈ E, ((∑ j ∈ S i, w j) - (∑ j ∈ T i, w j)) := by
  rw [chooseSide,sum_biUnion (fun _ _ _ _ h => dis h)]
  simpa only [add_zero,sum_const_zero] using
    everySum S T E (fun Y => ∑ j ∈ Y, w j) (fun _ => 0)
      (fun i => (∑ j ∈ S i, w j) - ∑ j ∈ T i, w j) (fun i => by simp)

private lemma sideFacts (p : ℕ → ℕ) (S T : Fin 20 → Finset ℕ)
    (subS : ∀ i, S i ⊆ A) (subT : ∀ i, T i ⊆ A)
    (sep : Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j)))
    (hv : ∀ i d, d ∈ Finset.Icc 1 lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d)
    (hg : ∀ i, mass (S i) = mass (T i) + gain i)
    (D : Finset (Fin 10)) (C : Finset (Fin 5)) (hc : matching C) :
    let E := activate D C
    chooseSide S T E ⊆ A ∧
    (Pairwise fun i j => Disjoint (selectSide S T E i) (selectSide S T E j)) ∧
    (∀ d ∈ Finset.Icc 1 lim, divs (chooseSide S T E) d = ∑ i, divs (T i) d) ∧
    mass (chooseSide S T E) = (∑ i, mass (T i)) + (D.card+C.card) := by
  intro E
  have sub (i) : selectSide S T E i ⊆ A := by
    unfold selectSide
    split
    · exact subS _
    · exact subT _
  have cross (i) : rows (selectSide S T E i) ⊆ rows (S i) ∪ rows (T i) := by
    unfold selectSide
    split
    · exact subset_union_left
    · exact subset_union_right
  have dis : Pairwise fun i j => Disjoint (rows (selectSide S T E i)) (rows (selectSide S T E j)) :=
    fun i j h => (sep h).mono (cross i) (cross j)
  have agg (f : ℕ → Prop) [DecidablePred f] :
      ((rows (chooseSide S T E)).filter f).card =
        ∑ i, ((rows (selectSide S T E i)).filter f).card := by
    unfold chooseSide rows
    rw [biUnion_biUnion,filter_biUnion]
    exact card_biUnion fun _ _ _ _ h => (dis h).mono (filter_subset _ _) (filter_subset _ _)
  refine ⟨biUnion_subset.mpr fun i _ => sub i,?_,?_,?_⟩
  · have lift (Y : Finset ℕ) (x : ℕ) (hx : x ∈ Y) :
        num/4+1+2*(x+R3090DN.k*0) ∈ rows Y :=
      mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨0,by decide,rfl⟩⟩
    exact fun _ _ h => disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (dis h) (lift _ x hx) (lift _ x hy)
  · intro d hd
    unfold divs
    rw [agg]
    have H := everySum S T E (fun Y => divs Y d) (fun i => (lower p i).count d)
      (fun i => (upper p i).count d) (fun i => hv i d hd)
    rw [show (∑ i ∈ E, (lower p i).count d) = ∑ i ∈ E, (upper p i).count d
      from activeBalance D C hc p d] at H
    exact Nat.add_right_cancel H
  · unfold mass
    rw [agg]
    have H := everySum S T E mass (fun _ => 0) gain (fun i => by rw [add_zero,hg])
    rw [sum_const_zero,add_zero,show (∑ i ∈ E,gain i) = D.card + C.card from activeGain D C hc] at H
    exact H
end R3090LP

namespace R3090LP
open R3090DC R3090DN
set_option maxHeartbeats 3200000 in
theorem collide (p : ℕ → ℕ) (S T : Fin 20 → Finset ℕ)
    (subS : ∀ i, S i ⊆ A) (subT : ∀ i, T i ⊆ A)
    (sep : Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j)))
    (hv : ∀ i d, d ∈ Finset.Icc 1 lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d)
    (hg : ∀ i, mass (S i) = mass (T i) + gain i) :
    let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
    let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
    ∃ R : Finset ℕ, R ⊆ A ∧ ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 (k/2) → U.card = 12 →
      ∃ X Y : Finset ℕ, X ⊆ A ∧ Y ⊆ A ∧
        (∀ d ∈ Finset.Icc 1 lim, divs R d = divs X d) ∧
        (∀ d ∈ Finset.Icc 1 lim, divs R d = divs Y d) ∧
        (∀ h ∈ U, b X h = b Y h) ∧ mass X ≠ mass Y := by
  intro C b
  have props := sideFacts p S T subS subT sep hv hg
  obtain ⟨sr,_,dr,_⟩ := props ∅ ∅ (by simp [matching])
  refine ⟨_,sr,?_⟩
  intro U _ card
  let e : Fin 12 ≃ ↥U := (Fintype.equivFinOfCardEq (by simpa using card : Fintype.card ↥U = 12)).symm
  obtain ⟨v,lin⟩ := linear A k
  let w (j : ℕ) (r : Fin 12) := v j (e r).val
  let delta (i : Fin 20) : (Fin 12 → ZMod 2) :=
    (∑ j ∈ S i, w j) - ∑ j ∈ T i, w j
  let f (i : Fin 10) := delta (alone i)
  let g (i : Fin 5) := delta (vertex i) + (delta (vertex (i+1)) + delta (link i))
  obtain ⟨D,H,B,hh,hb,equal,ne⟩ := pigeon f g
  obtain ⟨sx,px,dx,mx⟩ := props D H hh
  obtain ⟨sy,py,dy,my⟩ := props ∅ B hb
  refine ⟨_,_,sx,sy,fun d hd => (dr d hd).trans (dx d hd).symm,
    fun d hd => (dr d hd).trans (dy d hd).symm,?_,?_⟩
  · have sig : (∑ j ∈ chooseSide S T (activate D H), w j) =
        ∑ j ∈ chooseSide S T (activate ∅ B), w j := by
      rw [signatures S T _ w px,signatures S T _ w py]
      apply congrArg (_ + ·)
      change (∑ i ∈ activate D H, delta i) = ∑ i ∈ activate ∅ B, delta i
      rw [activeSum D H hh,activeSum ∅ B hb,Finset.sum_empty,zero_add]
      exact equal
    intro h hu
    apply (lin _ _ sx sy h).mpr
    obtain ⟨r,hr⟩ := e.surjective (⟨h,hu⟩ : U)
    have h₀ := congrFun sig r
    simpa only [Finset.sum_apply,w,hr] using h₀
  · rw [mx,my,Finset.card_empty,zero_add]
    exact fun h => ne (Nat.add_left_cancel h)
end R3090LP

