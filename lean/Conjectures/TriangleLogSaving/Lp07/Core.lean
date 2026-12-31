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

namespace LP1446
def upper (p : ℕ → ℕ) (i : Fin 52) : List ℕ :=
  if i.val < 18 then [p i.val] else if i.val < 35 then [] else [p (i.val-34)]
def lower (p : ℕ → ℕ) (i : Fin 52) : List ℕ :=
  if i.val < 18 then [] else if i.val < 35 then [p (i.val-17), p (i.val-17)] else [p (i.val-35)]
def markN (i : Fin 52) : ℕ := if i.val < 18 then 1 else 0
end LP1446
namespace LP1446
def rows (S : Finset ℕ) := S.biUnion DN1439.col
def mass (S : Finset ℕ) := ((rows S).filter Nat.Prime).card
def divs (S : Finset ℕ) (d : ℕ) := ((rows S).filter (d ∣ ·)).card
end LP1446

namespace LP1446
open DC1429 DN1439

def indices : List ℕ := [248669423, 1044418559, 1116589593, 1707097634, 1993661154, 2139177194, 2297620964, 2502733319, 2678781569, 3017106918, 3026398274, 3104715213, 3125554089, 3131935959, 3164091663, 3191292143, 3197595809, 3251560233, 3260450529, 3311913903, 3323788844, 3332305478, 3348382343, 3349562388, 3375163584]

def labels : Finset ℕ := indices.toFinset
def keys (L : List Col) : List ℕ := L.map (fun c => (c.1-(num/4+1))/2)
def hits (L M : List Col) : ℕ := (indices.filter fun j => (keys L ++ keys M).contains j).length
def serial (L M : Fin 52 → List Col) :=
  (List.ofFn (fun i => ((L i ++ M i).map Prod.fst))).flatten

lemma counts (L M : List Col) : ((inputs L ∪ inputs M) ∩ labels).card = hits L M := by
  have key (P : List Col) : inputs P = (keys P).toFinset := by
    ext j
    simp [inputs,base,keys]
  have sub : (inputs L ∪ inputs M) ∩ labels =
      (indices.filter fun j => (keys L ++ keys M).contains j).toFinset := by
    rw [key,key]
    ext j
    simp [labels,and_comm]
  have hn : indices.Nodup :=
    (List.isChain_iff_pairwise.mp (chain (l:=indices) (by decide +kernel))).nodup
  rw [sub,hits,List.toFinset_card_of_nodup (hn.filter _)]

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

def Packed (p : ℕ → ℕ) (i : Fin 52) (L M : List Col) : Prop :=
  Sound L ∧ Sound M ∧
  (L.flatMap items).length = (M.flatMap items).length ∧
  ranking (seen L ++ lower p i) = ranking (seen M ++ upper p i) ∧
  (lower p i).count 1 = (upper p i).count 1 ∧
  2*primeCount L + (upper p i).length = 2*primeCount M + (lower p i).length + markN i ∧
  hits L M = markN i

lemma divisors (p : ℕ → ℕ) (i : Fin 52) (L M : List Col) (h : Packed p i L M) :
    ∀ d ∈ Finset.Icc 1 lim, divs (inputs L) d + (lower p i).count d =
      divs (inputs M) d + (upper p i).count d := by
  obtain ⟨hl,hm,hLen,hVis,h₁,_,_⟩ := h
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

end LP1446
namespace LP1446
open DC1429 DN1439
lemma union_cloud (L M : List Col) : cloudL (L ++ M) = cloudL L ∪ cloudL M := by
  simp [cloudL,cloud,List.flatMap_append]
lemma union_ok (L M : List Col) (hl : Sound L) (hm : Sound M) :
    ∀ r ∈ (L ++ M).flatMap items, ok r := by
  intro r hr
  rw [List.flatMap_append,List.mem_append] at hr
  exact hr.elim (hl.1 _) (hm.1 _)

set_option maxHeartbeats 900000 in
lemma summary (p : ℕ → ℕ) (L M : Fin 52 → List Col)
    (h : ∀ i, Packed p i (L i) (M i))
    (hs : increases (ranking (serial L M)) = true) :
    let S := fun i => inputs (L i)
    let T := fun i => inputs (M i)
    (∀ i, S i ⊆ A) ∧ (∀ i, T i ⊆ A) ∧
    (∀ i, Disjoint (rows (S i)) (rows (T i))) ∧
    (Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j))) ∧
    (∀ i d, d ∈ Finset.Icc 1 lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d) ∧
    (∀ i, 2*mass (S i) + (upper p i).length =
       2*mass (T i) + (lower p i).length + markN i) ∧
    (∀ i, ((S i ∪ T i) ∩ labels).card = markN i) := by
  have hn : (serial L M).Nodup :=
    (ranking_perm _).nodup_iff.mp (List.isChain_iff_pairwise.mp (chain hs)).nodup
  have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp hn).2
  have hl (i) := (h i).1
  have hm (i) := (h i).2.1
  have ol (i) := sparse _ (hl i).1
  have om (i) := sparse _ (hm i).1
  have ou (i) := union_ok _ _ (hl i) (hm i)
  refine ⟨fun i => (ol i).1,fun i => (om i).1,?_,?_,
    fun i => divisors _ _ _ _ (h i),?_,fun i => (counts _ _).trans (h i).2.2.2.2.2.2⟩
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
    exact (h i).2.2.2.2.2.1
end LP1446

namespace LP1446
open DN1439

lemma rowDisj (S T : Finset ℕ) (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T) :
    Disjoint (S.biUnion col) (T.biUnion col) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx'
  obtain ⟨a,_,ea⟩ := Finset.mem_image.mp hxi
  obtain ⟨b,_,eb⟩ := Finset.mem_image.mp hxj
  have h : i+k*a = j+k*b := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (Nat.add_left_cancel (ea.trans eb.symm))
  have ih : i < k := Finset.mem_range.mp (Finset.mem_filter.mp (hs hi)).1
  have jh : j < k := Finset.mem_range.mp (Finset.mem_filter.mp (ht hj)).1
  have e : i = j := by simpa [Nat.mod_eq_of_lt ih,Nat.mod_eq_of_lt jh] using congrArg (fun x => x % k) h
  exact Finset.disjoint_left.mp hd hi (e.symm ▸ hj)

lemma rowSum {α : Type} (S : α → Finset ℕ) (hs : ∀ i, S i ⊆ A)
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) (B : Finset α)
    (f : ℕ → Prop) [DecidablePred f] :
    (((B.biUnion S).biUnion col).filter f).card =
      ∑ j ∈ B, (((S j).biUnion col).filter f).card := by
  rw [Finset.biUnion_biUnion,Finset.filter_biUnion]
  exact Finset.card_biUnion (fun i _ j _ h =>
    (rowDisj _ _ (hs i) (hs j) (hd h)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

lemma markedSum {α : Type} (S : α → Finset ℕ)
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) (B : Finset α) (U : Finset ℕ) :
    (B.biUnion S ∩ U).card = ∑ i ∈ B, (S i ∩ U).card := by
  rw [Finset.biUnion_inter]
  exact Finset.card_biUnion fun _ _ _ _ h =>
    (hd h).mono Finset.inter_subset_left Finset.inter_subset_left

end LP1446

namespace LP1446
theorem joinChain (p : ℕ → ℕ) (Z : Finset ℕ) (S T : Fin 52 → Finset ℕ)
    (subS : ∀ i, S i ⊆ DN1439.A) (subT : ∀ i, T i ⊆ DN1439.A)
    (disj : ∀ i, Disjoint (rows (S i)) (rows (T i)))
    (sep : Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j)))
    (hv : ∀ i d, d ∈ Finset.Icc 1 DC1429.lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d)
    (hg : ∀ i, 2*mass (S i) + (upper p i).length =
       2*mass (T i) + (lower p i).length + markN i)
    (hm : ∀ i, ((S i ∪ T i) ∩ Z).card = markN i)
    (U : Fin 16 → Finset ℕ) (hu : ∀ i, U i ⊆ Z)
    (B : Finset (Fin 52))
    (hp : 0 < ∑ i ∈ B, ((S i ∪ T i) ∩ Z).card)
    (hb : ∀ j, (∑ i ∈ B, ((S i ∪ T i) ∩ Z ∩ U j).card) % 2 = 0)
    (hl : (∑ i ∈ B, (upper p i).length) = (∑ i ∈ B, (lower p i).length))
    (hc : ∀ d : ℕ, (∑ i ∈ B, (upper p i).count d) = (∑ i ∈ B, (lower p i).count d)) :
    ∃ S T : Finset ℕ, S ⊆ DN1439.A ∧ T ⊆ DN1439.A ∧
      (∀ d ∈ Finset.Icc 1 DC1429.lim, divs S d = divs T d) ∧
      (∀ j, (S ∩ U j).card % 2 = (T ∩ U j).card % 2) ∧
      mass T < mass S ∧ 2*(mass S-mass T) = (((S \ T) ∪ (T \ S)) ∩ Z).card := by
  have lift (Y : Finset ℕ) (x : ℕ) (hx : x ∈ Y) :
      DC1429.num/4+1+2*(x+DN1439.k*0) ∈ rows Y :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨0,by decide,rfl⟩⟩
  have du : Pairwise fun i j => Disjoint (S i ∪ T i) (S j ∪ T j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hm (l) (h : x ∈ S l ∪ T l) : DC1429.num/4+1+2*(x+DN1439.k*0) ∈ rows (S l) ∪ rows (T l) :=
      Finset.mem_union.mpr ((Finset.mem_union.mp h).imp (lift _ x) (lift _ x))
    exact Finset.disjoint_left.mp (sep hij) (hm i hxi) (hm j hxj)
  have ds : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ h => (du h).mono Finset.subset_union_left Finset.subset_union_left
  have dt : Pairwise fun i j => Disjoint (T i) (T j) :=
    fun _ _ h => (du h).mono Finset.subset_union_right Finset.subset_union_right
  let P := B.biUnion S
  let Q := B.biUnion T
  have pq : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hy
    by_cases h : i = j
    · subst j
      exact Finset.disjoint_left.mp (disj i) (lift _ x hi) (lift _ x hj)
    · exact Finset.disjoint_left.mp ((du h).mono Finset.subset_union_left
        Finset.subset_union_right) hi hj
  have mark (W : Finset ℕ) : ((P ∪ Q) ∩ W).card =
      ∑ i ∈ B, ((S i ∪ T i) ∩ W).card := by
    unfold P Q
    rw [← Finset.biUnion_union]
    exact markedSum _ du B W
  refine ⟨P,Q,Finset.biUnion_subset.mpr (fun i _ => subS i),
    Finset.biUnion_subset.mpr (fun i _ => subT i),?_,?_,?_⟩
  · intro d hd
    have e := Finset.sum_congr (s₁ := B) rfl (fun i _ => hv i d hd)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hc d] at e
    unfold divs rows P Q
    rw [rowSum S subS ds,rowSum T subT dt]
    exact Nat.add_right_cancel e
  · intro j
    specialize hb j
    simp only [Finset.inter_assoc,Finset.inter_eq_right.mpr (hu j)] at hb
    rw [← mark,Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (pq.mono Finset.inter_subset_left Finset.inter_subset_left)] at hb
    omega
  · have et := Finset.sum_congr (s₁ := B) rfl (fun i _ => hg i)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,hl,←hm] at et
    have ps : mass P = ∑ i ∈ B, mass (S i) := rowSum S subS ds B Nat.Prime
    have qt : mass Q = ∑ i ∈ B, mass (T i) := rowSum T subT dt B Nat.Prime
    rw [Finset.sdiff_eq_self_of_disjoint pq,Finset.sdiff_eq_self_of_disjoint pq.symm,mark Z,ps,qt]
    omega
end LP1446

namespace LP1446

private lemma terminalParity (a : Fin 16 → ℕ → ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range 18 ∧ S.Nonempty ∧ S.card % 2 = 0 ∧
      ∀ j, (∑ i ∈ S, a j i) % 2 = 0 := by
  let w (j : Option (Fin 16)) : ℕ → ℕ :=
    match j with
    | none => fun _ => 1
    | some k => a k
  let c (S : Finset ℕ) (j : Option (Fin 16)) : Fin 2 :=
    ⟨(∑ i ∈ S, w j i) % 2, Nat.mod_lt _ (by decide)⟩
  let E := (Finset.range 18).powerset
  have lim : Fintype.card (Option (Fin 16) → Fin 2) < Fintype.card E := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Finset.card_powerset, Finset.card_range]
    decide
  obtain ⟨⟨S,hS⟩,⟨T,hT⟩,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : E => c t.val) lim
  have sub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  have all (j) : (∑ i ∈ (S ∪ T) \ (S ∩ T), w j i) % 2 = 0 := by
    have he : (∑ i ∈ S, w j i) % 2 = (∑ i ∈ T, w j i) % 2 :=
      congrArg Fin.val (congrFun e j)
    have hi := Finset.sum_union_inter (f := w j) (s₁ := S) (s₂ := T)
    have hd := Finset.sum_sdiff (f := w j) sub
    omega
  refine ⟨(S ∪ T) \ (S ∩ T), Finset.sdiff_subset.trans
      (Finset.union_subset (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT)),
      ?_, ?_, fun j => all (some j)⟩
  · apply Finset.sdiff_nonempty.mpr
    intro h
    exact ne (Subtype.ext (Finset.Subset.antisymm
      (Finset.subset_union_left.trans (h.trans Finset.inter_subset_right))
      (Finset.subset_union_right.trans (h.trans Finset.inter_subset_left))))
  · simpa [w] using all none

private def bit (S : Finset ℕ) (i : ℕ) : ℕ := if i ∈ S then 1 else 0
private def flow (S : Finset ℕ) (i : ℕ) : ℕ := (∑ j ∈ Finset.range i, bit S j) % 2
private def pair (S : Finset ℕ) (i : ℕ) : ℕ := (flow S i + bit S i) / 2

private lemma terminalSum (S : Finset ℕ) (hs : S ⊆ Finset.range 18) (v : ℕ → ℕ) :
    (∑ i ∈ Finset.range 18, bit S i * v i) = ∑ i ∈ S, v i := by
  have hf : (Finset.range 18).filter (· ∈ S) = S := by
    ext i
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  conv => rhs; rw [← hf, Finset.sum_filter]
  simp [bit,ite_mul]

private lemma balanced (S : Finset ℕ) (hs : S ⊆ Finset.range 18) (hc : S.card % 2 = 0)
    (v : ℕ → ℕ) :
    (∑ i ∈ S, v i) + (∑ i ∈ Finset.range 17, flow S (i+1) * v (i+1)) =
      (∑ i ∈ Finset.range 17, pair S (i+1) * (v (i+1) + v (i+1))) +
      (∑ i ∈ Finset.range 17, flow S (i+1) * v i) := by
  have last : flow S 18 = 0 := by
    unfold flow
    have h : (∑ i ∈ Finset.range 18, bit S i) = S.card := by
      simpa using terminalSum S hs (fun _ => 1)
    rw [h,hc]
  have h0 : flow S 0 = 0 := by simp [flow]
  have p0 : pair S 0 = 0 := by simp [pair,h0,bit]; split <;> decide
  have step (i : ℕ) : bit S i + flow S i = 2 * pair S i + flow S (i+1) := by
    unfold pair flow
    rw [Finset.sum_range_succ]
    omega
  have key : (∑ i ∈ Finset.range 18, bit S i * v i) +
        (∑ i ∈ Finset.range 18, flow S i * v i) =
      (∑ i ∈ Finset.range 18, pair S i * (v i + v i)) +
        (∑ i ∈ Finset.range 18, flow S (i+1) * v i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_mul,step]
    ring
  rw [terminalSum S hs, Finset.sum_range_succ' (fun i => flow S i * v i) 17,
    Finset.sum_range_succ' (fun i => pair S i * (v i + v i)) 17,
    Finset.sum_range_succ (fun i => flow S (i+1) * v i) 17] at key
  simpa only [h0,p0,last,show 17+1 = (18:ℕ) by rfl,zero_mul,add_zero] using key


private def weight (S : Finset ℕ) (i : Fin 52) : ℕ :=
  if i.val < 18 then bit S i.val else
    if i.val < 35 then pair S (i.val-17) else flow S (i.val-34)
private def chosen (S : Finset ℕ) : Finset (Fin 52) :=
  Finset.univ.filter (fun i => weight S i = 1)

private lemma boundWeight (S : Finset ℕ) (i : Fin 52) : weight S i ≤ 1 := by
  have hb (u) : bit S u ≤ 1 := by unfold bit; split <;> decide
  have hf (u) : flow S u < 2 := Nat.mod_lt _ (by decide)
  unfold weight
  split
  · exact hb _
  split
  · unfold pair
    have := hb (i.val - 17)
    have := hf (i.val - 17)
    omega
  exact Nat.le_of_lt_succ (hf _)

private lemma totalParts (S : Finset ℕ) (hs : S ⊆ Finset.range 18)
    (f : Fin 52 → ℕ) (g h k : ℕ → ℕ)
    (first : ∀ i : Fin 52, i.val < 18 → f i = g i.val)
    (second : ∀ i : Fin 52, 18 ≤ i.val → i.val < 35 → f i = h (i.val - 17))
    (third : ∀ i : Fin 52, 35 ≤ i.val → f i = k (i.val - 35)) :
    (∑ i ∈ chosen S, f i) = (∑ i ∈ S, g i) +
      (∑ i ∈ Finset.range 17, pair S (i+1) * h (i+1)) +
      (∑ i ∈ Finset.range 17, flow S (i+1) * k i) := by
  have hm : (∑ i ∈ chosen S, f i) = ∑ i, weight S i * f i := by
    rw [chosen,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := boundWeight S i
    split
    · rename_i e; rw [e,one_mul]
    · rename_i e; rw [show weight S i = 0 by omega,zero_mul]
  rw [hm,Finset.sum_fin_eq_sum_range,← terminalSum S hs,
      Finset.sum_range_add _ (18+17) 17,Finset.sum_range_add _ 18 17]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [dite_eq_left (by omega),first _ hi,weight,ite_eq_left hi]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have lo : ¬18+i < 18 := by omega
    have up : 18+i < 35 := by omega
    rw [dite_eq_left (by omega),second _ (by exact Nat.le_add_right _ _) up,weight,
        ite_eq_right lo,ite_eq_left up]
    change pair S (18+i-17) * h (18+i-17) = _
    rw [show 18+i-17 = i+1 by omega]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have lo : ¬18+17+i < 18 := by omega
    have up : ¬18+17+i < 35 := by omega
    rw [dite_eq_left (by omega),third _ (Nat.le_of_not_gt up),weight,
        ite_eq_right lo,ite_eq_right up]
    change flow S (35+i-34) * k (35+i-35) = _
    rw [show 35+i-34 = i+1 by omega,show 35+i-35 = i by omega]


private lemma conserving (p : ℕ → ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range 18)
    (hc : S.card % 2 = 0) (F : List ℕ → ℕ) (hf : F [] = 0)
    (hd : ∀ x, F [x,x] = F [x] + F [x]) :
    (∑ i ∈ chosen S, F (upper p i)) = (∑ i ∈ chosen S, F (lower p i)) := by
  let v (i : ℕ) := F [p i]
  rw [totalParts S hs (fun i => F (upper p i)) v (fun _ => 0) (fun i => v (i+1))
      (by intro i hi; simp [upper,hi,v])
      (by intro i h₁ h₂; simp [upper, Nat.not_lt_of_ge h₁,h₂,hf])
      (by
        intro i hi
        have h₁ : ¬i.val < 18 := by omega
        simp only [upper,ite_eq_right h₁,ite_eq_right (Nat.not_lt_of_ge hi),v]
        rw [show i.val - 34 = i.val - 35 + 1 by omega]),
      totalParts S hs (fun i => F (lower p i)) (fun _ => 0) (fun i => v i + v i) v
      (by intro i hi; simp [lower,hi,hf])
      (by intro i h₁ h₂; simp [lower, Nat.not_lt_of_ge h₁,h₂,v,hd])
      (by
        intro i hi
        have h₁ : ¬i.val < 18 := by omega
        simp [lower,h₁,Nat.not_lt_of_ge hi,v])]
  simp only [mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  exact balanced S hs hc v

theorem chooseChain (p : ℕ → ℕ) (mark : Fin 52 → Finset ℕ) (hm : ∀ i, (mark i).card = markN i)
    (U : Fin 16 → Finset ℕ) :
    ∃ B : Finset (Fin 52), 0 < ∑ i ∈ B, (mark i).card ∧
      (∀ j, (∑ i ∈ B, (mark i ∩ U j).card) % 2 = 0) ∧
      (∑ i ∈ B, (upper p i).length) = (∑ i ∈ B, (lower p i).length) ∧
      ∀ d : ℕ, (∑ i ∈ B, (upper p i).count d) = (∑ i ∈ B, (lower p i).count d) := by
  let a (j : Fin 16) (u : ℕ) : ℕ :=
    if h : u < 52 then (mark ⟨u,h⟩ ∩ U j).card else 0
  obtain ⟨S,hs,hn,hc,hq⟩ := terminalParity a
  refine ⟨chosen S, ?_, ?_, conserving p S hs hc List.length rfl (fun _ => rfl),
    fun d => conserving p S hs hc (List.count d) rfl ?_⟩
  · rw [totalParts S hs (fun i => (mark i).card) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (by intro i h; simp [hm,markN,h])
        (by intro i h _; simp [hm,markN,Nat.not_lt_of_ge h])
        (by intro i h; have r : ¬i.val < 18 := by omega
            simp [hm,markN,r])]
    simpa using hn.card_pos
  · intro j
    have zero (i : Fin 52) (h : 18 ≤ i.val) : mark i = ∅ :=
      Finset.card_eq_zero.mp (by rw [hm,markN,ite_eq_right (Nat.not_lt_of_ge h)])
    rw [totalParts S hs (fun i => (mark i ∩ U j).card) (a j) (fun _ => 0) (fun _ => 0)
        (by intro i _; simp [a,i.isLt])
        (by intro i h _; simp [zero i h])
        (by intro i h; simp [zero i (by omega)])]
    simpa using hq j
  · intro x
    simp only [List.count_cons,List.count_nil,zero_add]
end LP1446

namespace LP1446
open DC1429 DN1439

set_option maxHeartbeats 1000000 in
theorem done (p : ℕ → ℕ) (L M : Fin 52 → List Col)
    (h : ∀ i, Packed p i (L i) (M i))
    (hs : increases (ranking (serial L M)) = true) :
(open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let Z : Finset ℕ := {248669423, 1044418559, 1116589593, 1707097634, 1993661154, 2139177194, 2297620964, 2502733319, 2678781569, 3017106918, 3026398274, 3104715213, 3125554089, 3131935959, 3164091663, 3191292143, 3197595809, 3251560233, 3260450529, 3311913903, 3323788844, 3332305478, 3348382343, 3349562388, 3375163584}
let p := fun S U : Finset ℕ => (S ∩ U).card % 2
let dx := fun S T : Finset ℕ => (S \ T) ∪ (T \ S)
∀ U : Fin 16 → Finset ℕ, (∀ i, U i ⊆ Z) →
  ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ same S T ∧ (∀ i, p S (U i) = p T (U i)) ∧
    G T < G S ∧ 2 * (G S - G T) = (dx S T ∩ Z).card) := by
  intro N k col A rs same G Z _ dx U hu
  have eq : Z = labels := by
    ext j
    simp [Z,labels,indices]
  rw [eq] at hu ⊢
  obtain ⟨subS,subT,disj,sep,hv,hg,hm⟩ := summary p L M h hs
  obtain ⟨B,hp,hb,hl,hc⟩ := chooseChain p _ hm U
  exact joinChain p labels _ _ subS subT disj sep hv hg hm U hu B hp hb hl hc
end LP1446

namespace LP1446
def roots : ℕ → ℕ
  | 0 => 13291
  | 1 => 11369
  | 2 => 13831
  | 3 => 26261
  | 4 => 42293
  | 5 => 19403
  | 6 => 18251
  | 7 => 32323
  | 8 => 27851
  | 9 => 17417
  | 10 => 79861
  | 11 => 82847
  | 12 => 45337
  | 13 => 37517
  | 14 => 12517
  | 15 => 83477
  | 16 => 251887
  | 17 => 30089
  | _ => 0
end LP1446

