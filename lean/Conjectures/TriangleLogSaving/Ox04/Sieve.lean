import Conjectures.TriangleLogSaving.Ox04.Member
namespace OX4
open F Finset F.Entry
open scoped Classical

def chosen (i : ℕ) : Bool :=
  (gMask i &&& side != 0) && (gMask i).testBit (color i) &&
    (gMask i).testBit (alt (color i))

def firstPass : List (ℕ × ℕ) :=
  [(197,21),(346,26),(408,25),(213,21),(215,21),(129,10),(184,21),(86,0),(363,26),
   (133,10),(217,21),(366,26),(134,10),(704,21),(596,23),(6,0),(146,10),(377,26)]
def secondPass : List (ℕ × ℕ) := [(689,17),(310,17),(311,17),(316,17),(700,17),(404,21)]
def flagD (i n : ℕ) := Request.check (extra i) (bad n)
def conforms (l : List (ℕ × ℕ)) (i : ℕ) := l.all fun t =>
  color i != t.2 || flagD i t.1


set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private lemma blockedPairs :
    ∀ n ∈ 547 :: ((firstPass ++ secondPass).map Prod.fst), n < 784 ∧
      ∀ k ∈ stages, ∀ U ∈ couple k, ¬hit U (bad n) := by
  unfold hit
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private lemma sieveCheck :
    ∀ i ∈ List.range 4777, chosen i = true →
      (∀ t ∈ firstPass, flagD i t.1 = true → color i = t.2) ∧
      (conforms firstPass i = true →
        (∀ t ∈ secondPass, flagD i t.1 = true → color i = t.2) ∧
        (conforms secondPass i = true → i ∈ pool (color i) ∧
          (flagD i 547 = true →
            (color i = 17 ∧ i ≠ 1856) ∨ (color i = 22 ∧ i ≠ 3085 ∧ i ≠ 3095)))) := by
  decide +kernel

def screenOK (X : Finset ℕ) :=
  ∀ n ∈ 547 :: ((firstPass ++ secondPass).map Prod.fst), ∃ i ∈ X, flagD i n = true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma gapHits {H : Cuts} {a : Finset ℕ → ℕ} {k : ℕ} (hk : k ∈ stages)
    (he : act H = couple k) (hs : sep (B ∪ H)) (ha : Encodes H a) :
    screenOK ((H \ act H).image a) := by
  intro n hn
  have g : bad n ∈ gaps := by
    rw [gaps_eq]
    exact mem_image_of_mem _ (mem_range.mpr (blockedPairs n hn).1)
  obtain ⟨C,hC,ht⟩ := Request.scarce hs g
  have nc : C ∉ act H := fun e => (blockedPairs n hn).2 k hk C (he ▸ e) ht
  exact ⟨a C,mem_image_of_mem _ (mem_sdiff.mpr ⟨hC,nc⟩),Request.flagged (ha.2 C hC) g ht⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma reduced {X : Finset ℕ}
    (hx : ∀ i ∈ X, i < 4777 ∧ chosen i = true)
    (hc : X.image color = keys.toFinset) (hi : Set.InjOn color ↑X)
    (hs : screenOK X) : ∃ q ∈ stocks, X = ids q := by
  have pass (l : List (ℕ × ℕ)) (hl : ∀ t ∈ l, t ∈ firstPass ++ secondPass)
      (check : ∀ i ∈ X, ∀ t ∈ l, flagD i t.1 = true → color i = t.2) :
      ∀ i ∈ X, conforms l i = true := by
    intro i h
    apply List.all_eq_true.mpr
    intro t ht
    rw [Bool.or_eq_true,bne_iff_ne]
    by_cases e : color i = t.2
    · obtain ⟨j,hj,he⟩ := hs t.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,hl t ht,rfl⟩))
      have je : j = i := hi hj h ((check j hj t ht he).trans e.symm)
      exact .inr (je ▸ he)
    exact .inl e
  have check (i : ℕ) (h : i ∈ X) := sieveCheck i (List.mem_range.mpr (hx i h).1) (hx i h).2
  have h1 := pass firstPass (fun _ ht => List.mem_append.mpr (.inl ht))
    (fun i h => (check i h).1)
  have h2 := pass secondPass (fun _ ht => List.mem_append.mpr (.inr ht))
    (fun i h => ((check i h).2 (h1 i h)).1)
  have final (i : ℕ) (h : i ∈ X) := ((check i h).2 (h1 i h)).2 (h2 i h)
  have member (k : ℕ) (hk : k ∈ keys) : ∃ i ∈ X, color i = k ∧ i ∈ pool k := by
    have hm : k ∈ X.image color := by rw [hc]; exact List.mem_toFinset.mpr hk
    obtain ⟨i,h,e⟩ := mem_image.mp hm
    exact ⟨i,h,e,e ▸ (final i h).1⟩
  obtain ⟨a,ha,ca,pa⟩ := member 17 (by decide)
  obtain ⟨b,hb,cb,pb⟩ := member 22 (by decide)
  obtain ⟨c,hd,cc,pc⟩ := member 23 (by decide)
  obtain ⟨d,he,cd,pd⟩ := member 25 (by decide)
  have no : ¬(a = 1856 ∧ (b = 3085 ∨ b = 3095)) := by
    obtain ⟨j,hj,f⟩ := hs 547 List.mem_cons_self
    rcases (final j hj).2 f with h|h
    · have e : j = a := hi hj ha (h.1.trans ca.symm)
      exact fun w => h.2 (e.trans w.1)
    · have e : j = b := hi hj hb (h.1.trans cb.symm)
      exact fun w => w.2.elim (fun v => h.2.1 (e.trans v)) (fun v => h.2.2 (e.trans v))
  have fixed (k i : ℕ) (hk : k ∈ keys) (hp : pool k = {i}) : i ∈ X := by
    obtain ⟨u,hu,_,hm⟩ := member k hk
    rw [hp,mem_singleton] at hm
    exact hm ▸ hu
  refine ⟨((a,b),c,d),mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨pa,pb⟩,no⟩,
    mem_product.mpr ⟨pc,pd⟩⟩,?_⟩
  have ly : ids ((a,b),c,d) ⊆ X :=
    insert_subset (fixed 0 4690 (by decide) rfl) (insert_subset (fixed 10 2672 (by decide) rfl)
      (insert_subset ha (insert_subset (fixed 21 849 (by decide) rfl) (insert_subset hb
        (insert_subset hd (insert_subset he (singleton_subset_iff.mpr (fixed 26 4117 (by decide) rfl))))))))
  have size : X.card = 8 := by
    rw [← card_image_of_injOn hi,hc]
    decide
  have hq : ((a,b),c,d) ∈ stocks := mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨pa,pb⟩,no⟩,mem_product.mpr ⟨pc,pd⟩⟩
  exact (eq_of_subset_of_card_le ly
    (size.le.trans ((dry_card hq).symm.le.trans (show (dry ((a,b),c,d)).card ≤ (ids ((a,b),c,d)).card from card_image_le)))).symm
end OX4
