import Conjectures.TriangleLogSaving.Lp06.Reserve
open Finset
namespace BandProof
lemma lcPrime (x p : ℕ) (h : ok x p = true) (r : ℕ) (hr : r ∈ ends x p) :
    r.Prime := by
  rcases (unpack h).2.2.2 with ⟨hz,_⟩|⟨hn,hp,hq,_⟩
  · simp [ends,hz] at hr
  · unfold ends at hr
    rw [ite_eq_right hn] at hr
    split_ifs at hr
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact hp
      · exact hq
    · rw [List.mem_singleton] at hr
      exact hr.symm ▸ hp

theorem lcAllPrime (book : List Rec10) (h : good ok book = true) (b : Bool) :
    ∀ p ∈ terms book b, Nat.Prime p := by
  intro p hp
  obtain ⟨⟨x,f⟩,hz,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,hf⟩ := List.mem_flatMap.mp hz
  exact lcPrime x f (List.all_eq_true.mp
    (List.all_eq_true.mp h r (List.mem_filter.mp hr).1) (x,f) hf) p hp

theorem lcBalanced (book : List Rec10) (products : (terms book true).prod = (terms book false).prod) (h : good ok book = true) (d : ℕ) :
    (terms book true).count d = (terms book false).count d := by
  have hp : List.Perm (terms book true) (terms book false) :=
    (Nat.primeFactorsList_unique products (lcAllPrime book h true)).trans
      (Nat.primeFactorsList_unique rfl (lcAllPrime book h false)).symm
  exact hp.count_eq d


def pnum (s : List Rec10) (b : Bool) := ((inRows s b).map Prod.snd).count 0

def coded (s : List Rec10) := (s.map (fun r => addr r.1))

lemma codedSet (s : List Rec10) : (coded s).toFinset = joinCols s := by
  ext i
  simp only [coded,List.mem_toFinset,List.mem_map,joinCols,indexRows,mem_union,mem_image,atRoot]
  constructor
  · rintro ⟨r,hr,rfl⟩
    cases h : r.2.1
    · exact .inr ⟨_,⟨_,hr,h,rfl⟩,rfl⟩
    · exact .inl ⟨_,⟨_,hr,h,rfl⟩,rfl⟩
  · rintro (⟨x,⟨r,hr,_,rfl⟩,rfl⟩|⟨x,⟨r,hr,_,rfl⟩,rfl⟩) <;> exact ⟨r,hr,rfl⟩

lemma codedND {s : List Rec10} (h : linearOK s = true) (ho : inc 0 s = true) :
    (coded s).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.Pairwise.and_mem.1 (ordered ho).2).imp
  intro a b h'
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp h a h'.1)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h b h'.2.1)
  have h3 := h'.2.2
  change addr a.1 ≠ addr b.1
  omega

lemma codedSize {s : List Rec10} (h : linearOK s = true) (ho : inc 0 s = true) :
    (indexRows s true ∪ indexRows s false).card = s.length := by
  change (joinCols s).card = _
  rw [← codedSet,List.toFinset_card_of_nodup (codedND h ho),coded,List.length_map]


def hlist (z : ℕ × ℕ) : List ℕ :=
  if z.2 ≠ 0 ∧ z.2^5 ≤ N^2 then [0] else []

def pct (s : List Rec10) (b : Bool) : ℕ := ((inRows s b).flatMap hlist).count 0
def sct (s : List Rec10) (b : Bool) : ℕ := (s.filter fun r => r.2.1 == b).length
def scode (s : List Rec10) (b : Bool) : ℤ :=
  30 * (pct s b : ℤ) + 10 * (pnum s b : ℤ) - 27 * (sct s b : ℤ)

theorem sizeSide {s : List Rec10} (hm : linearOK s = true) (ho : inc 0 s = true)
    (b : Bool) : (indexRows s b).card = sct s b := by
  let v := s.filter (fun r => r.2.1 == b)
  have e : indexRows s b = (coded v).toFinset := by
    ext j
    simp [v,indexRows,roots,coded]
  have hn : (coded v).Nodup :=
    (codedND hm ho).sublist ((List.filter_sublist).map _)
  rw [e,List.toFinset_card_of_nodup hn,coded,List.length_map]
  rfl

theorem gSide {s : List Rec10} (hg : good ok s = true) (hm : linearOK s = true)
    (ho : inc 0 s = true) (b : Bool) : G (indexRows s b) = pnum s b := by
  rw [G,fullRows hm]
  have nd := uniqueRows ho (geomRows hg)
  have h := tableCount (inRows s b) Nat.Prime (fun z => [z.2]) 0 (nd b) (by
    intro z hz
    by_cases hez : z.2 = 0
    · simp [hez,(prime_ok _ _ (okRows hg b z hz)).mpr hez]
    · simp [hez,mt (prime_ok _ _ (okRows hg b z hz)).mp hez])
  unfold pnum
  rw [List.map_eq_flatMap (f := Prod.snd)]
  exact h

theorem hSide {s : List Rec10} (hg : good ok s = true) (hm : linearOK s = true)
    (ho : inc 0 s = true) (b : Bool) : rough (indexRows s b) = pct s b := by
  rw [rough,fullRows hm]
  have nd := uniqueRows ho (geomRows hg)
  apply tableCount (inRows s b) (fun x => x.minFac^5 ≤ N^2) hlist 0 (nd b)
  rintro ⟨x,p⟩ hz
  obtain ⟨h1,h2,h3,hp⟩ := unpack (okRows hg b (x,p) hz)
  rcases hp with ⟨h,hp⟩|⟨hn,hp,hq,he,hl,_⟩
  · have e := (Reserve.prime_safe h1 h2 h3 hp).2.2.2.2.2
    change p = 0 at h
    simp [hlist,h,not_le.mpr e]
  · have hc := (pair_info hp hq hl).1
    change p * (x/p) = x at he
    rw [he] at hc
    change (hlist (x,p)).count 0 = if x.minFac ^ 5 ≤ N^2 then 1 else 0
    rw [hc]
    by_cases h : p^5 ≤ N^2 <;> simp [hlist,hn,h]

theorem scoreSide {s : List Rec10} (hg : good ok s = true) (hm : linearOK s = true)
    (ho : inc 0 s = true) (b : Bool) : score (indexRows s b) = scode s b := by
  rw [score,hSide hg hm ho,gSide hg hm ho,sizeSide hm ho]
  rfl

def weight (p : ℕ) : ℤ := if p^5 ≤ N^2 then 30 else 0
def valid (p : Fin 4 → ℕ) (S T : Atom → Finset ℕ) : Prop :=
  (∀ a, packet p a (S a) (T a)) ∧
  (∀ a b, a ≠ b → Disjoint (S a ∪ T a) (S b ∪ T b)) ∧
  (∀ a, score (S a) - score (T a) = 10 * ((G (S a) : ℤ) - G (T a)) +
    ∑ h, weight (p h) * ports a h) ∧
  (∑ a, (S a ∪ T a).card) ≤ 2200 ∧
  (∑ a, max (G (S a)) (G (T a))) ≤ 3000 ∧
  (∑ a, max |score (S a)| |score (T a)|) ≤ 4000

end BandProof
