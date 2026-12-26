import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Laws
import Conjectures.TriangleLogSaving.Oi02.Ledger
import Conjectures.TriangleLogSaving.Oi02.Sets

/- Blocks -/

namespace Orchard.Seeds
open Finset Book

/- A block consists of a seed and optional disjoint rows.
   In a parent either the set is inside one child, or every
   intersected child is taken in full. -/
abbrev Block := ℕ × List ℕ

def sums : List ℕ → List ℕ
  | [] => [0]
  | u :: l => let a := sums l; a ++ a.map (u ||| ·)
def atoms (u : ℕ) : List ℕ :=
  ((List.range 171).filter u.testBit).map fun i => 2^i
def parts (u : ℕ) := sums (atoms u)
def rest (h : ℕ) : ℕ :=
  let a := rowCode h
  a ^^^ (a &&& cover (children h))
def blocks (h : ℕ) : List Block :=
  (parts (rest h)).map (fun b => (b,children h)) ++
    (children h).flatMap fun j => (parts (rowCode j)).map (fun b => (b,[]))
def grow (b : Block) : List ℕ :=
  (sums (b.2.map rowCode)).map (b.1 ||| ·)
def permitted (u : ℕ) : Bool := lawCodes.all (lawEven u)
def marked : List ℕ := [
  2685403136,
  8933531975680,
  1125900443713536,
  9007336693694464,
  9223372037928517632,
  9223372037928648704,
  18446745173221179400,
  23058570829625294848,
  36893488147419627520,
  147573987774048501760,
  295147905179889696768,
  295149031079259668480,
  590300313992692760576,
  37778936366556789080064,
  151115727522197391020032,
  302231490932454312640512,
  10880332376531662572359680,
  19342813113869319886864384,
  1316520217560331171255025664,
  1324982698297633575477972992,
  9908356017561500720186785794,
  19807040628566084467105464320,
  79228181403731394972031647744,
  158458742880167904445571530752,
  316912650057061853973803171904,
  10141204801825835211973625659456,
  10141823771848360205872592322560,
  81129638414606681695789005209600,
  324518553658426729052548020314112,
  324518708400931637455690919837696,
  324518708400931638581590289809408,
  324518708401226785360869735792640,
  5192296858534901415506791234535424,
  20769187434144032880604854962094080,
  20769187434148755247087724741525504,
  166153499473114484112975882535305216,
  166153499473114484112975882551820288,
  10633823966279326983230460880289267712,
  85070591730234618227026897690811170816,
  85071889804449249572750784482024357888,
  340282366920938463463374607431768211968,
  340282366920938463463374625023954255872,
  2722258935367507707706996929822889869312,
  5445182484732909082276265237067606265856,
  5445182484732917544757002539471829204992,
  5445182484734223184642186338980511879168,
  5445182484734234064974562870643084230656,
  10889036390507138185460372867085789822976,
  2831149292782208016015276733832311519313921,
  2831149292782208016015276733832311519444993,
  5575186299632655785383929568162090376499200,
  5575186299632655796264261944693752948850688,
  5575186299632657101904147128493261631524864,
  5575186299632657110366627865795665854464000,
  5580631482117388694466205833399157982756864,
  5580631482117388702928686570701562205704192,
  5580631482117390008568571754501070888370176,
  23384026197297105147250527155206335928615481376768]
def red (u : ℕ) : Bool := marked.contains u
def listAll (h : ℕ) : List ℕ :=
  ((blocks h).filter fun b => permitted b.1).flatMap grow
def listBad (h : ℕ) : List ℕ :=
  ((blocks h).filter fun b => red b.1).flatMap grow
def localCodes : List ℕ := (List.range 26).flatMap listAll
def redCodes : List ℕ := (List.range 26).flatMap listBad
def bundle (l : List ℕ) : Finset (Finset ℕ) := (l.map cells).toFinset
def normal := bundle localCodes
def tinted := bundle redCodes

theorem mem_bundle {U : Finset ℕ} {l : List ℕ} :
    U ∈ bundle l ↔ ∃ u ∈ l, cells u = U := by
  simp only [bundle, List.mem_toFinset, List.mem_map]

theorem perm_iff (lawEq : laws = (lawCodes.map cells).toFinset) (u : ℕ) :
    permitted u = true ↔ allowed (cells u) := by
  simp only [allowed,lawEq,permitted,List.all_eq_true,lawEven_iff,
    List.mem_toFinset,List.mem_map,forall_exists_index,and_imp]
  constructor
  · rintro h W x hx rfl
    exact h _ hx
  · intro h x hx
    exact h _ x hx rfl
end Orchard.Seeds

/- BuildN -/

namespace Orchard.Seeds
open Finset Book

theorem assemble (l : List ℕ) (S : Finset ℕ)
    (ok : ∀ m ∈ l, cells m ⊆ S ∨ Disjoint (cells m) S) :
    ∃ u ∈ sums l, cells u = S ∩ (l.toFinset.biUnion cells) := by
  induction l with
  | nil => exact ⟨0,by simp [sums],by simp [zero_c]⟩
  | cons m l ih =>
    obtain ⟨u,hu,e⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    rw [List.toFinset_cons,biUnion_insert,inter_union_distrib_left]
    rcases ok m (List.mem_cons_self ..) with sub|dis
    · refine ⟨m ||| u,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u,hu,rfl⟩)),?_⟩
      rw [cells_or,e,inter_eq_right.mpr sub]
    · refine ⟨u,List.mem_append.mpr (.inl hu),?_⟩
      rw [disjoint_iff_inter_eq_empty.mp dis.symm,empty_union,e]

theorem atom (i : ℕ) (hi : i ∈ D) : cells (2^i) = {i} := by
  ext x
  rw [mem_cells,Nat.testBit_two_pow,decide_eq_true_eq,mem_singleton]
  constructor
  · rintro ⟨_,e⟩
    exact e.symm
  · rintro rfl
    exact ⟨hi,rfl⟩

theorem select {U : Finset ℕ} {a : ℕ} (h : U ⊆ cells a) :
    ∃ u ∈ parts a, cells u = U := by
  have all : ∀ m ∈ atoms a, cells m ⊆ U ∨ Disjoint (cells m) U := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    rw [atom i (mem_range.mpr (List.mem_range.mp (List.mem_filter.mp hi).1))]
    by_cases v : i ∈ U
    · exact .inl (singleton_subset_iff.mpr v)
    · exact .inr (disjoint_singleton_left.mpr v)
  have sub : U ⊆ ((atoms a).toFinset.biUnion cells) := by
    intro i hi
    obtain ⟨di,b⟩ := mem_cells.mp (h hi)
    refine mem_biUnion.mpr ⟨2^i,List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,?_,rfl⟩),?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp di),b⟩
    · rw [atom i di]; exact mem_singleton_self _
  obtain ⟨u,h,e⟩ := assemble _ U all
  exact ⟨u,h,e.trans (inter_eq_left.mpr sub)⟩

theorem leftover (h : ℕ) :
    cells (rest h) = cells (rowCode h) \ cells (cover (children h)) := by
  ext i
  simp only [mem_cells,mem_sdiff,rest,Nat.testBit_xor,Nat.testBit_and]
  cases (rowCode h).testBit i <;> cases (cover (children h)).testBit i <;> simp

set_option maxRecDepth 16384 in
theorem child_in : ∀ h ∈ P, ∀ j ∈ (children h).toFinset, j ∈ keep := by decide +kernel

theorem decompose (rows : ∀ i ∈ I, r i = cells (rowCode i))
    {h : ℕ} (hp : h ∈ P) {U : Finset ℕ} (hU : nested h U) :
    ∃ b ∈ blocks h, ∃ u ∈ grow b, cells u = U := by
  have child : ∀ j ∈ children h, j ∈ I := fun j hj =>
    (mem_sdiff.mp (child_in h hp j (List.mem_toFinset.mpr hj))).1
  by_cases caseA : ∃ j ∈ children h, U ⊆ r j
  · obtain ⟨j,hj,hsub⟩ := caseA
    rw [rows j (child j hj)] at hsub
    obtain ⟨u,hu,e⟩ := select hsub
    exact ⟨(u,[]),List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨j,hj,List.mem_map.mpr ⟨u,hu,rfl⟩⟩)),u,by simp [grow,sums],e⟩
  have kind : ∀ m ∈ (children h).map rowCode, cells m ⊆ U ∨ Disjoint (cells m) U := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    rw [← rows j (child j hj)]
    rcases hU.2 j hj with a|b|c
    · exact (caseA ⟨_,hj,a⟩).elim
    · exact .inl b
    · exact .inr c.symm
  let V := cells (cover (children h))
  have cov : ((children h).map rowCode).toFinset.biUnion cells = V := by
    unfold V
    rw [cover_ok rows _ child]
    ext x
    simp only [mem_biUnion,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨m,⟨j,hj,rfl⟩,hx⟩
      exact ⟨j,hj,by rw [rows j (child j hj)]; exact hx⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨_,⟨j,hj,rfl⟩,by rw [← rows j (child j hj)]; exact hx⟩
  obtain ⟨u,hu,e⟩ := assemble _ U kind
  rw [cov] at e
  have sub : U \ V ⊆ cells (rest h) := by
    rw [leftover,← rows h (par_sub hp)]
    exact sdiff_subset_sdiff hU.1 (Subset.refl _)
  obtain ⟨a,ha,ea⟩ := select sub
  refine ⟨(a,children h),List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)),
    a ||| u,List.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
  rw [cells_or,ea,e,sdiff_union_inter]
end Orchard.Seeds

/- Arrange -/

namespace Orchard.Seeds
open Finset

def fuse : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::xs, y::ys =>
    if x < y then x :: fuse n xs (y::ys)
    else if y < x then y :: fuse n (x::xs) ys
    else x :: fuse n xs ys
def pass : List (List ℕ) → List (List ℕ)
  | [] => []
  | [l] => [l]
  | l::r::q => fuse 6000 l r :: pass q
def join : ℕ → List (List ℕ) → List ℕ
  | 0, ls => ls.flatten
  | n+1, ls => join n (pass ls)
def arrange (l : List ℕ) := join 13 (l.map (fun u => [u]))
def ascending : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::l => decide (a < b) && ascending (b::l)
end Orchard.Seeds

namespace Orchard.Seeds
open Finset
theorem mem_fuse (n : ℕ) (l r : List ℕ) (u : ℕ) :
    u ∈ fuse n l r ↔ u ∈ l ∨ u ∈ r := by
  induction n generalizing l r with
  | zero => simp [fuse]
  | succ n ih =>
    cases l with
    | nil => simp [fuse]
    | cons x xs =>
      cases r with
      | nil => simp [fuse]
      | cons y ys =>
        rw [fuse]
        split
        · rw [List.mem_cons,ih,List.mem_cons,List.mem_cons]
          tauto
        · split
          · rw [List.mem_cons,ih,List.mem_cons,List.mem_cons]
            tauto
          · have eq : x = y := by omega
            subst y
            simp only [List.mem_cons,ih]
            tauto

theorem mem_pass (ls : List (List ℕ)) (x : ℕ) :
    x ∈ (pass ls).flatten ↔ x ∈ ls.flatten := by
  induction ls using pass.induct with
  | case1 => simp [pass]
  | case2 l => simp [pass]
  | case3 l r q ih =>
    rw [pass,List.flatten_cons,List.mem_append,mem_fuse,ih]
    simp only [List.flatten_cons,List.mem_append,or_assoc]

theorem mem_join (n : ℕ) (ls : List (List ℕ)) (x : ℕ) :
    x ∈ join n ls ↔ x ∈ ls.flatten := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih => rw [join,ih,mem_pass]

theorem mem_arrange (l : List ℕ) (u : ℕ) : u ∈ arrange l ↔ u ∈ l := by
  simp [arrange,mem_join,List.mem_flatten]

theorem up {l : List ℕ} (h : ascending l) : l.Pairwise (· < ·) := by
  induction l using ascending.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b l ih =>
    simp only [ascending,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := ih h.2
    refine List.pairwise_cons.mpr ⟨?_,t⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp t).1 _ hc)

theorem bundle_sorted (l : List ℕ) : bundle l = bundle (arrange l) := by
  ext U
  simp only [mem_bundle,mem_arrange]

theorem bundle_count (l : List ℕ) (ha : ascending (arrange l))
    (hl : ∀ u ∈ l, u < 2^171) : (bundle l).card = (arrange l).length := by
  rw [bundle_sorted]
  unfold bundle
  have nd : (arrange l).Nodup := (up ha).nodup
  have inj : Set.InjOn cells {u | u ∈ arrange l} := by
    intro u hu v hv e
    have eq := (Book.same u v).mp e
    rw [Nat.mod_eq_of_lt (hl u ((mem_arrange l u).mp hu)),
      Nat.mod_eq_of_lt (hl v ((mem_arrange l v).mp hv))] at eq
    exact eq
  rw [List.toFinset_card_of_nodup (nd.map_on inj),List.length_map]
end Orchard.Seeds
