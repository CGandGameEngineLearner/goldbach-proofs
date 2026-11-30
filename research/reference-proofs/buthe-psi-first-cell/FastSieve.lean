import RosterSieve
import RowCount

namespace ButheSieve

noncomputable def enc (indices : List ℕ) : ℕ :=
  List.rec 0 (fun j _ v => Nat.lor (Nat.shiftLeft 1 j) v) indices

theorem enc_spec (indices : List ℕ) (i : ℕ) :
    (enc indices).testBit i = true ↔ i ∈ indices := by
  induction indices with
  | nil => simp [enc]
  | cons j js ih =>
    change ((1 <<< j) ||| enc js).testBit i = true ↔ _
    simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    grind

def band (s : ℕ) (js : List ℕ) : List ℕ := js.map fun j => 3+2*(s+j)

structure Covers (s w : ℕ) (ds : List ℕ) : Prop where
  odd : ∀ d ∈ ds, d % 2 = 1 ∧ 3 ≤ d
  mem : ∀ i, s ≤ i → i < s+w → baseMask.testBit i = true → 3+2*i ∈ ds

theorem coverBand (s w : ℕ) (js : List ℕ)
    (v : Nat.beq (enc js) ((baseMask >>> s) &&& ones w) = true) : Covers s w (band s js) := by
  constructor
  · intro d hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    omega
  · intro i hlo hhi hb
    apply List.mem_map.mpr
    refine ⟨i-s,(enc_spec _ _).mp ?_,by omega⟩
    rw [Nat.eq_of_beq_eq_true v, ones_eq, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, show s+(i-s)=i by omega,hb]
    simp [show i-s<w by omega]

theorem Covers.join {s w k : ℕ} {xs ys : List ℕ} (h : Covers s w xs)
    (q : Covers (s+w) k ys) : Covers s (w+k) (xs++ys) := by
  constructor
  · intro d hd
    exact (List.mem_append.mp hd).elim (h.odd d) (q.odd d)
  · intro i hl hu hb
    apply List.mem_append.mpr
    by_cases hh : i < s+w
    · exact Or.inl (h.mem i hl hh hb)
    · exact Or.inr (q.mem i (by omega) (by omega) hb)

/-- Tail-recursive kernel evaluator. The test forces the accumulator before
the recursion, keeping the next reduction on a natural number literal. -/
noncomputable def loopMask (lo len : Nat) (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      let acc' := Nat.lor acc (combK lo len d)
      Bool.rec (brk (ih acc')) (brk (ih 0)) (Nat.beq acc' 0)) xs

private theorem loopCons (lo len d : ℕ) (ds : List ℕ) (acc : ℕ) :
    loopMask lo len (d::ds) acc = loopMask lo len ds (acc ||| combK lo len d) := by
  change Bool.rec (motive := fun _ => ℕ) (brk (loopMask lo len ds _)) (brk (loopMask lo len ds 0))
    (Nat.beq (acc ||| combK lo len d) 0) = _
  cases he : Nat.beq (acc ||| combK lo len d) 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true he]
    rfl

private theorem loop_eq (lo len : ℕ) (ds : List ℕ) (acc : ℕ) :
    loopMask lo len ds acc = acc ||| crossed lo len ds := by
  induction ds generalizing acc with
  | nil => simp [loopMask,crossed]
  | cons d ds ih =>
    rw [loopCons,ih]
    change (acc ||| combK lo len d) ||| crossed lo len ds = acc ||| (combK lo len d ||| crossed lo len ds)
    exact Nat.or_assoc _ _ _

noncomputable def fastPrimeBits (lo len : ℕ) (ds : List ℕ) : ℕ :=
  Nat.xor (ones len) (Nat.land (ones len) (loopMask lo len ds 0))

noncomputable def marks (lo len : ℕ) (ds : List ℕ) : ℕ :=
  Nat.land (ones len) (loopMask lo len ds 0)

private theorem crossed_append (lo len : ℕ) (xs ys : List ℕ) :
    crossed lo len (xs++ys) = crossed lo len xs ||| crossed lo len ys := by
  induction xs with
  | nil => simp [crossed]
  | cons d ds ih =>
    change combK lo len d ||| crossed lo len (ds++ys) = (combK lo len d ||| crossed lo len ds) ||| _
    rw [ih,Nat.or_assoc]

theorem marks_join {lo len : ℕ} {xs ys : List ℕ} {v w : ℕ}
    (h : marks lo len xs = v) (k : marks lo len ys = w) :
    marks lo len (xs++ys) = v ||| w := by
  rw [← h,← k]
  simp only [marks,loop_eq,Nat.zero_or,crossed_append]
  exact Nat.and_or_distrib_left _ _ _

theorem prime_word {lo len v : ℕ} {ds : List ℕ} (h : marks lo len ds = v) :
    fastPrimeBits lo len ds = (ones len) ^^^ v := by
  change (ones len) ^^^ marks lo len ds = _
  rw [h]

theorem fastBits_spec {lo len : ℕ} {ds : List ℕ} (cover : Covers 0 707106 ds)
    (hlo : lo % 2 = 1) (h3 : 3 ≤ lo) (hhi : ∀ i < len, lo+2*i ≤ 2000000000000) (i : ℕ) :
    (fastPrimeBits lo len ds).testBit i = true ↔ i < len ∧ (lo+2*i).Prime := by
  have he : fastPrimeBits lo len ds = mask lo len ds := by
    simp [fastPrimeBits,mask,ones_eq,loop_eq]
  rw [he]
  apply mask_spec hlo h3 cover.odd _ hhi
  intro p hp ho hs
  have hb := row_factor_coverage hp ho hs
  have hm := cover.mem _ (Nat.zero_le _) ((base_lookup _).mp hb).1 hb
  rwa [show 3+2*((p-3)/2)=p by have := hp.two_le; omega] at hm

theorem count_of_computation {lo w count : ℕ} {ds : List ℕ} (cover : Covers 0 707106 ds)
    (hlo : lo % 2 = 1) (h3 : 3 ≤ lo)
    (hhi : ∀ i < 2^w, lo+2*i ≤ 2000000000000)
    (h : Nat.beq (population w (fastPrimeBits lo (2^w) ds)) count = true) :
    (∑ i ∈ Finset.range (2^w), (if (lo+2*i).Prime then 1 else 0 : ℕ)) = count := by
  have hh := Nat.eq_of_beq_eq_true h
  rw [population_eq] at hh
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro i hi
  have hs := fastBits_spec cover hlo h3 hhi i
  have hlt := Finset.mem_range.mp hi
  simp only [Nat.zero_add]
  by_cases hp : (lo+2*i).Prime <;> cases he : (fastPrimeBits lo (2^w) ds).testBit i <;> simp_all

theorem count_of_marks {lo len w count v : ℕ} {ds : List ℕ}
    (cover : Covers 0 707106 ds) (hlen : 2^w = len)
    (hlo : lo % 2 = 1) (h3 : 3 ≤ lo) (hhi : ∀ i < len, lo+2*i ≤ 2000000000000)
    (marks_eq : marks lo len ds = v)
    (value : Nat.beq (population w ((ones len) ^^^ v)) count = true) :
    (∑ i ∈ Finset.range len, (if (lo+2*i).Prime then 1 else 0 : ℕ)) = count := by
  subst len
  apply count_of_computation cover hlo h3 hhi
  rwa [prime_word marks_eq]

end ButheSieve
