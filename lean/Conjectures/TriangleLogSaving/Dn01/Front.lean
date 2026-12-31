import Conjectures.TriangleLogSaving.Dn01.Odd
import Conjectures.TriangleLogSaving.Dn01.Enum47

set_option maxHeartbeats 5000000 in
private lemma lo47NoSidon :
    loFind 47 (47-2) 5 (2^1 ||| 2^2) (2^(47-2) ||| 2^(47-1)) (2^1 ||| 2^(47-1)) = false := by
  decide +kernel


private def loU (S : Finset (ZMod 47)) (x : ℕ) := S.filter fun y => y.val < x

private lemma loNew (S : Finset (ZMod 47)) (x z : ZMod 47)
    (hx : x ∉ S) (hz : z ≠ 0) :
    loD (insert x S) z = loD S z + (if x-z ∈ S then 1 else 0) + (if x+z ∈ S then 1 else 0) := by
  unfold loD
  have H : (S.filter fun y => y+z ∈ insert x S) =
      if x-z ∈ S then insert (x-z) (S.filter fun y => y+z ∈ S) else (S.filter fun y => y+z ∈ S) := by
    ext y
    split_ifs <;> simp only [Finset.mem_filter,Finset.mem_insert,eq_sub_iff_add_eq] <;> grind
  have hf : (x-z) ∉ S.filter fun y => y+z ∈ S := by simp [hx]
  have h0 : x+z ≠ x := by simpa using hz
  have he : (S.filter fun y => y+z ∈ insert x S).card =
      (S.filter fun y => y+z ∈ S).card + (if x-z ∈ S then 1 else 0) := by
    rw [H]
    split_ifs <;> simp [hf]
  rw [Finset.filter_insert]
  split_ifs with h h1 h2 <;>
    simp only [Finset.mem_insert] at * <;> grind

private lemma loPU (x i : ℕ) (hx : x < 47) (hi : 1 ≤ i) (hi' : i ≤ 23)
    (S : Finset (ZMod 47)) :
    ((x:ZMod 47) - i ∈ loU S x ↔ i ≤ x ∧ ((↑(x-i):ZMod 47) ∈ S)) ∧
    ((x:ZMod 47) + i ∈ loU S x ↔ 47 ≤ i+x ∧ ((↑(i+x-47):ZMod 47) ∈ S)) := by
  have ha : (x:ZMod 47) - i = ↑(47+x-i) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,zero_add]
  have hb : (x:ZMod 47) + i = ↑(i+x) := by rw [Nat.cast_add,add_comm]
  simp only [ha,hb,loU,Finset.mem_filter,ZMod.val_natCast]
  constructor
  · by_cases h : i ≤ x
    · have e : (↑(47+x-i):ZMod 47) = ↑(x-i) := by
        rw [show 47+x-i = 47+(x-i) by omega,Nat.cast_add,ZMod.natCast_self,zero_add]
      rw [e]
      have : (47+x-i) % 47 < x := by omega
      simp [this,h]
    · have : ¬(47+x-i) % 47 < x := by omega
      simp [this,h]
  · by_cases h : 47 ≤ i+x
    · have e : (↑(i+x-47):ZMod 47) = ↑(i+x) := by
        rw [Nat.cast_sub h,ZMod.natCast_self,sub_zero]
      rw [e]
      have : (i+x) % 47 < x := by omega
      simp [this,h]
    · have : ¬(i+x) % 47 < x := by omega
      simp [this,h]

private lemma loTbit (a b : Bool) (t : ℕ) :
    (decide (t % 2=1) ^^ a ^^ b) = decide ((t+(if a then 1 else 0)+(if b then 1 else 0)) % 2=1) := by
  cases a <;> cases b <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private lemma loStep (n : ℕ) (S : Finset (ZMod 47)) (hn : n < 47)
    (h : (n : ZMod 47) ∈ S) :
    loU S (n+1) = insert (n:ZMod 47) (loU S n) ∧ (n:ZMod 47) ∉ loU S n := by
  constructor
  · ext y
    simp only [loU,Finset.mem_filter,Finset.mem_insert]
    have he : y = n ↔ y.val = n := by
      exact (ZMod.val_injective 47).eq_iff.symm.trans (by rw [ZMod.val_natCast_of_lt hn])
    grind
  · simp [loU,ZMod.val_natCast_of_lt hn]
set_option maxHeartbeats 1500000 in
private lemma loWalk (S : Finset (ZMod 47)) (u : ℕ) (check : ℕ → ℕ → Bool)
    (hu : ∀ i : ℕ, i < 47 → (47-i = u ∨ 46-i = u) → (i:ZMod 47) ∈ S)
    (r k x b c d : ℕ) (hr : x+r=47) (hk : (loU S x).card + k = S.card)
    (hb : ∀ j, b.testBit j = true ↔ 0 < j ∧ j ≤ x ∧ (↑(x-j):ZMod 47) ∈ S)
    (hc : ∀ j, c.testBit j = true ↔ j < 47 ∧ 47 ≤ j+x ∧ (↑(j+x-47):ZMod 47) ∈ S)
    (hd : ∀ i, 1 ≤ i → i ≤ 23 → d.testBit i = decide (loD (loU S x) i % 2 = 1))
    (hok : loRec check u r k b c d = true) :
    ∃ z d : ℕ, check z d = true ∧ (∀ i < 47, z.testBit i = true ↔ (i : ZMod 47) ∈ S) ∧
      ∀ i, 1 ≤ i → i ≤ 23 → d.testBit i = decide (loD S i % 2 = 1) := by
  induction r generalizing k x b c d with
  | zero =>
    have he : loU S x = S := by
      ext y
      simp only [loU,Finset.mem_filter]
      have := y.val_lt
      exact and_iff_left (by omega)
    have h0 : k=0 := by rw [he] at hk;omega
    refine ⟨c,d,by simpa only [loRec,h0,ite_true] using hok,?_,he ▸ hd⟩
    intro i hi
    rw [hc,show i+x-47=i by omega]
    simp [hi,show 47 ≤ i+x by omega]
  | succ r ih =>
    have hx : x < 47 := by omega
    cases k with
    | zero =>
      have he : loU S x = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hn (i : ℕ) (hi : i < 47) (hs : (i:ZMod 47) ∈ S) : i < x := by
        rw [← he] at hs
        simpa [ZMod.val_natCast_of_lt hi] using (Finset.mem_filter.mp hs).2
      have hu' : ¬ r+1 ≥ u := by
        intro h
        by_cases h0 : u=0
        · have := hn 46 (by decide) (hu 46 (by decide) (Or.inr h0.symm))
          omega
        have := hn (47-u) (by omega) (hu (47-u) (by omega) (Or.inl (by omega)))
        omega
      refine ⟨c >>> (r+1),d,by simpa only [loRec,ite_eq_right hu'] using hok,?_,he ▸ hd⟩
      intro i hi
      rw [Nat.testBit_shiftRight,hc,show r+1+i+x-47=i by omega]
      exact ⟨fun h => h.2.2, fun h => ⟨by have := hn i hi h;omega,by omega,h⟩⟩
    | succ k =>
      rw [loRec,Bool.and_eq_true] at hok
      by_cases h : (x:ZMod 47) ∈ S
      · obtain ⟨hU,hx'⟩ := loStep x S hx h
        refine ih _ (x+1) _ _ _ (by omega) ?_ ?_ ?_ ?_ hok.1
        · rw [hU,Finset.card_insert_of_notMem hx']
          omega
        · intro j
          rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,
              Bool.or_eq_true,hb,show (1 : ℕ).testBit (j-1) = decide (0=j-1) from Nat.testBit_two_pow (n:=0),
              decide_eq_true_eq]
          by_cases h1 : j=1
          · subst j; simp [h]
          · by_cases h0 : j=0
            · simp [h0]
            rw [show x-(j-1)=x+1-j by omega]
            simp [show j≥1 by omega,show 0<j-1 by omega,show 0≠j-1 by omega,show 0<j by omega,show j-1≤x ↔ j≤x+1 by omega]
        · intro j
          rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,hc,Nat.testBit_two_pow,decide_eq_true_eq]
          rw [show 1+j+x-47=j+(x+1)-47 by omega]
          by_cases hj : j=46
          · subst j; rw [show 46+(x+1)-47=x by omega];simp [h,show 47 ≤ 46+(x+1) by omega]
          rw [show (1+j < 47) = (j < 47) by exact propext (by omega),show 1+j+x=j+(x+1) by omega];simp [show 47 ≠ 1+j by omega]
        · intro i hi hi'
          have hn : (i:ZMod 47) ≠ 0 := by
            have e := ZMod.val_natCast_of_lt (n:=47) (a:=i) (by omega)
            intro hz
            rw [hz,ZMod.val_zero] at e
            omega
          rw [hU, loNew _ _ _ hx' hn,Nat.testBit_xor,Nat.testBit_xor,hd i hi hi',loTbit]
          obtain ⟨ha,hc'⟩ := loPU x i hx hi hi' S
          simp only [ha,hc',hb,hc,show 0 < i by omega,show i < 47 by omega,true_and]


      · have hU : loU S (x+1) = loU S x := by
          ext y
          simp only [loU,Finset.mem_filter]
          by_cases he : y.val = x
          · have : y = ↑x := by rw [← he,ZMod.natCast_zmod_val]
            simp [this,h]
          rw [show y.val < x+1 ↔ y.val < x by omega]
        have hs : r+1 ≠ u ∧ r ≠ u := by
          constructor <;> intro e <;> apply h <;> apply hu x hx <;> omega
        have ho := hok.2
        simp only [beq_eq_false_iff_ne.mpr hs.1,beq_eq_false_iff_ne.mpr hs.2,Bool.false_or] at ho
        refine ih _ (x+1) _ _ _ (by omega) ?_ ?_ ?_ ?_ ho
        · rw [hU]; omega
        · intro j
          rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,hb]
          by_cases h0 : j=0
          · simp [h0]
          rw [show x-(j-1)=x+1-j by omega]
          by_cases h1 : j=1
          · subst j; simp [h]
          simp [show j≥1 by omega,show 0<j-1 by omega,show 0<j by omega,show j-1≤x ↔ j≤x+1 by omega]
        · intro j
          rw [Nat.testBit_shiftRight,hc]
          rw [show 1+j+x-47=j+(x+1)-47 by omega]
          by_cases hj : j=46
          · subst j; rw [show 46+(x+1)-47=x by omega];simp [h]
          rw [show (1+j < 47) = (j < 47) by exact propext (by omega),show 1+j+x=j+(x+1) by omega]
        · rw [hU]; exact hd
private lemma loH (H : Finset (ZMod 47)) (h4 : H.card = 4) (h0 : 0 ∈ H)
    (hh : loRunH = true) :
    ∃ d, loFilter ((d >>> 1) &&& 8388607) = true ∧
      ∀ i, 1 ≤ i → i ≤ 23 → d.testBit i = decide (loD H i % 2 = 1) := by
  have he : loU H 1 = {0} := by
    ext y
    have hy : y.val < 1 ↔ y = 0 := by simp
    simp only [loU,Finset.mem_filter,Finset.mem_singleton,hy]
    exact ⟨And.right, fun h => ⟨h.symm ▸ h0,h⟩⟩
  have hf : ∀ i : ℕ, i < 47 → (47-i=48 ∨ 46-i=48) → (i:ZMod 47) ∈ H := by
    intro i hi ha;omega
  obtain ⟨z,d,hc,_,hd⟩ := loWalk H 48 (fun _ d => loFilter ((d >>> 1) &&& 8388607))
    hf 46 3 1 2 (2^46) 0 rfl (by rw [he,h4];rfl)
    (by
      intro j
      rw [show (2:ℕ).testBit j = decide (1=j) from Nat.testBit_two_pow (n:=1),decide_eq_true_eq]
      constructor
      · intro h; subst j; simp [h0]
      · intro h;omega)
    (by
      intro j
      rw [Nat.testBit_two_pow,decide_eq_true_eq]
      constructor
      · intro h; subst j; norm_num [h0]
      · intro h;omega)
    (by
      intro i hi hi'
      rw [he,Nat.zero_testBit]
      have hz : (i:ZMod 47) ≠ 0 := by
        have e := ZMod.val_natCast_of_lt (n:=47) (a:=i) (by omega)
        intro h;rw [h,ZMod.val_zero] at e;omega
      simp [loD,Finset.filter_singleton,hz]) hh
  exact ⟨d,hc,hd⟩

private lemma loB (S : Finset (ZMod 47)) (h7 : S.card = 7) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 15)
    (h2 : (t:ZMod 47) ∈ S) (h3 : (t:ZMod 47)+1 ∈ S)
    (hh : loRunB t = true) :
    ∃ z d : ℕ, loCond z d = true ∧ (∀ i < 47, z.testBit i = true ↔ (i : ZMod 47) ∈ S) ∧
      ∀ i, 1 ≤ i → i ≤ 23 → d.testBit i = decide (loD S i % 2 = 1) := by
  have he : loU S 2 = {0,1} := by
    ext y
    simp only [loU,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨_,hy⟩
      rcases show y.val = 0 ∨ y.val = 1 by omega with h|h
      · left;rw [← ZMod.natCast_zmod_val y,h,Nat.cast_zero]
      · right;rw [← ZMod.natCast_zmod_val y,h,Nat.cast_one]
    · rintro (rfl|rfl) <;> simp [h0,h1,show (1:ZMod 47).val=1 by decide]
  have hf : ∀ i : ℕ, i < 47 → (47-i=46-t ∨ 46-i=46-t) → (i:ZMod 47) ∈ S := by
    intro i hi ha
    rcases show i=t ∨ i=t+1 by omega with rfl|h
    · exact h2
    · rw [h,Nat.cast_add,Nat.cast_one];exact h3
  refine loWalk S (46-t) loCond hf 45 5 2 6 (2^45 ||| 2^46) (2^1 ||| 2^46) rfl
    (by rw [he,h7];decide) ?_ ?_ ?_ hh
  · intro j
    rw [show (6:ℕ) = 2^1 ||| 2^2 by rfl,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl) <;> norm_num [h0,h1]
    · intro h;omega
  · intro j
    rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl) <;> norm_num [h0,h1]
    · intro h;omega
  · intro i hi hi'
    rw [he]
    exact (show ∀ i : Fin 24, 1 ≤ i.val →
      ((2^1 ||| 2^46 : ℕ).testBit i.val = decide (loD (n:=47) {0,1} i.val % 2 = 1)) by
        decide +kernel) ⟨i,by omega⟩ hi
private def loMove (B : Finset (ZMod 47)) (a z : ZMod 47) :=
  Finset.univ.filter (fun i : ZMod 47 => a+z*i ∈ B)

private lemma loMmem (B : Finset (ZMod 47)) (a z i : ZMod 47) :
    i ∈ loMove B a z ↔ a + z*i ∈ B := by simp [loMove]

private lemma loMcard (B : Finset (ZMod 47)) (a z : ZMod 47) (hz : z ≠ 0) :
    (loMove B a z).card = B.card := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  refine Finset.card_bij (fun i _ => a+z*i) (fun _ hi => (loMmem _ _ _ _).mp hi) ?_ ?_
  · intro x _ y _ h
    exact mul_left_cancel₀ hz (add_left_cancel h)
  · intro x hx
    have he : a+z*((x-a)/z) = x := by rw [mul_div_cancel₀ _ hz];abel
    exact ⟨_,(loMmem _ _ _ _).mpr (he.symm ▸ hx),he⟩

private lemma loMd (B : Finset (ZMod 47)) (a z : ZMod 47) (hz : z ≠ 0) (k : ZMod 47) :
    loD (loMove B a z) k = loD B (z*k) := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  let U := B.filter fun i => i+z*k ∈ B
  have e : (loMove B a z).filter (fun i => i+k ∈ loMove B a z) = loMove U a z := by
    ext i
    simp only [Finset.mem_filter,loMmem,U,mul_add,add_assoc]
  exact (congrArg Finset.card e).trans (loMcard U a z hz)

private lemma loNat (a b : ℕ) (ha : a < 47) (x : ℕ) :
    (↑((a+(b+47-a)*x) % 47) : ZMod 47) = ↑a + (↑b-↑a)*↑x := by
  rw [← ZMod.val_natCast (n:=47),ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (show a ≤ b+47 by omega),Nat.cast_add,ZMod.natCast_self,add_zero]

private lemma loRead (S : Finset (ZMod 47)) (h7 : S.card=7) (m : ℕ)
    (hm : ∀ i < 47, m.testBit i = true ↔ (i : ZMod 47) ∈ S)
    (ht : loList m = true) :
    ∃ a z : ZMod 47, z ≠ 0 ∧ ∃ t : ℕ, (loMove S a z).image ZMod.val = (loBalls t).toFinset := by
  have all (t : ℕ) : ((loBalls t).toFinset.card = 7 ∧ ∀ i ∈ loBalls t, i < 47) := by
    unfold loBalls
    split <;> decide
  let r := loGuess m
  let a := r % 64
  let b := (r/64) % 64
  let t := r/4096
  simp only [loList,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at ht
  obtain ⟨⟨⟨ha,hb⟩,hne⟩,hh⟩ := ht
  change a < 47 at ha
  change b < 47 at hb
  change a ≠ b at hne
  have hz : (b : ZMod 47) - ↑a ≠ 0 := by
    intro he
    apply hne
    have ev := congrArg ZMod.val (sub_eq_zero.mp he).symm
    rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at ev
  refine ⟨a,(b:ZMod 47)-a,hz,t,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i hi
    have hi' : i ∈ loBalls t := List.mem_toFinset.mp hi
    have he := (hm _ (Nat.mod_lt _ (show 0<47 by decide))).mp (hh i hi')
    change (↑((a+(b+47-a)*i) % 47) : ZMod 47) ∈ S at he
    rw [loNat a b ha] at he
    exact Finset.mem_image.mpr ⟨i,(loMmem _ _ _ _).mpr he,ZMod.val_natCast_of_lt ((all t).2 i hi')⟩
  · rw [Finset.card_image_of_injective _ (ZMod.val_injective 47),loMcard _ _ _ hz,h7,(all t).1]
private lemma loN47 (n : ℕ) [NeZero n] (hn : n=47)
    (S : Finset ℕ) (hs : ∀ y ∈ S, y < n)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      x ≠ y → (x:ZMod n)-y = (a:ZMod n)-b → x = a ∧ y = b)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h7 : S.card=7) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  apply loScan n S hs hd _ _ 2 _ _ _ (by omega)
  · have e : S.filter (fun y => 2 ≤ y) = (S.erase 0).erase 1 := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [e, Finset.card_erase_of_mem (by simp [h1]),Finset.card_erase_of_mem h0,h7]
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨1,h1,by decide,by norm_num⟩
    · exact ⟨0,h0,by decide,by norm_num⟩
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨0,h0,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_zero]⟩
    · exact ⟨1,h1,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self];norm_num⟩
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨1,h1,0,h0,by decide,by decide,by simp⟩
    · exact ⟨0,h0,1,h1,by decide,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_zero]⟩

private lemma loNormalize47 (n : ℕ) [NeZero n] (hn : n=47)
    (B : Finset (ZMod n)) (h7 : B.card = 7)
    (hd : ∀ z : ZMod n, z ≠ 0 → loD B z ≤ 1)
    (z : ZMod n) (hz : Function.Injective (fun x => z*x)) (hp : 0 < loD B z) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,haz⟩ := Finset.mem_filter.mp ha
  let f := fun x : ℕ => a + z*(x:ZMod n)
  let S := (Finset.range n).filter fun x => f x ∈ B
  have hS (x) (hx : x ∈ S) := Finset.mem_filter.mp hx
  have hl (x) (hx : x ∈ S) := Finset.mem_range.mp (hS x hx).1
  have hi : Set.InjOn f S := by
    intro x hx y hy e
    have q : (x:ZMod n) = y := hz (add_left_cancel e)
    simpa [ZMod.val_natCast_of_lt (hl x hx),ZMod.val_natCast_of_lt (hl y hy)] using congrArg ZMod.val q
  have he : S.image f = B := by
    ext b
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (hS x hx).2
    · intro h
      obtain ⟨t,ht⟩ := Finite.surjective_of_injective hz (b-a)
      have e : f t.val = b := by
        change z*t = b-a at ht
        simp [f,ht]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr t.val_lt, by rwa [e]⟩, e⟩
  refine loN47 n hn S hl ?_ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [f] using ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [f] using haz⟩)
    (by rw [← Finset.card_image_of_injOn hi,he,h7])
  intro x hx y hy u hu v hv hxy e
  have e' : f x - f y = f u - f v := by
    unfold f
    linear_combination z * e
  have dn : f x-f y ≠ 0 := sub_ne_zero.mpr fun eq => hxy (hi hx hy eq)
  have yv : y = v := by
    apply hi hy hv
    apply Finset.card_le_one.mp (hd _ dn)
    · exact Finset.mem_filter.mpr ⟨(hS _ hy).2,by simpa using (hS _ hx).2⟩
    · exact Finset.mem_filter.mpr ⟨(hS _ hv).2,by rw [e'];simpa using (hS _ hu).2⟩
  subst v
  exact ⟨hi hx hu (by linear_combination e'),rfl⟩

private def loRat : Finset ℕ := {1,2,3,4,5,6,7,9,10,11,13,15}

private lemma loQuad (B : Finset (ZMod 47)) (d x y : ZMod 47)
    (hd : d ≠ 0) (hne : x ≠ y) (hx : x ∈ B) (hy : y ∈ B)
    (hxd : x+d ∈ B) (hyd : y+d ∈ B) :
    ∃ a z : ZMod 47, ∃ t ∈ loRat, z ≠ 0 ∧ a ∈ B ∧ a+z ∈ B ∧
      a+z*t ∈ B ∧ a+z*t+z ∈ B := by
  let u := y-x
  have hu : u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hr : ∀ r : ZMod 47, r ≠ 0 → ∃ t ∈ loRat,
      r = t ∨ r = -(t:ZMod 47) ∨ r*t = 1 ∨ r*t = -1 := by decide +kernel
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have hd' : u/d*d = u := div_mul_cancel₀ u hd
  obtain ⟨t,ht,h|h|h|h⟩ := hr (u/d) (div_ne_zero hu hd)
  · have e : x+d*t=y := by unfold u at *; linear_combination hd' - d*h
    exact ⟨x,d,t,ht,hd,hx,hxd,by rw [e];exact hy,by rw [e]; exact hyd⟩
  · have e : y+d*t=x := by unfold u at *; linear_combination d*h - hd'
    exact ⟨y,d,t,ht,hd,hy,hyd,by rw [e];exact hx,by rw [e];exact hxd⟩
  · have e : u*t=d := by linear_combination d*h-(t:ZMod 47)*hd'
    refine ⟨x,u,t,ht,hu,hx,?_,by rw [e];exact hxd,?_⟩
    · simpa [u] using hy
    · rw [e,show x+d+u=y+d by unfold u;abel]
      exact hyd
  · have e : u*t= -d := by linear_combination d*h-(t:ZMod 47)*hd'
    refine ⟨x+d,u,t,ht,hu,hxd,?_,?_,?_⟩
    · rw [show x+d+u=y+d by unfold u;abel];exact hyd
    · rw [e];simpa using hx
    · rw [e];simpa [u] using hy

private lemma loShape (B : Finset (ZMod 47)) (h7 : B.card=7)
    (hc : loFind 47 (47-2) 5 (2^1 ||| 2^2) (2^(47-2) ||| 2^(47-1)) (2^1 ||| 2^(47-1)) = false) :
    ∃ a z : ZMod 47, ∃ t ∈ loRat, z ≠ 0 ∧ a ∈ B ∧ a+z ∈ B ∧
      a+z*t ∈ B ∧ a+z*t+z ∈ B := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  by_cases hh : ∀ d : ZMod 47, d ≠ 0 → loD B d ≤ 1
  · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
    have hn : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hp : 0 < loD B (y-x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,by simpa using hy⟩⟩
    have h := loNormalize47 47 (by decide) B h7 hh (y-x) (fun _ _ h => mul_left_cancel₀ hn h) hp
    rw [hc] at h
    exact False.elim (Bool.false_ne_true h)
  · push Not at hh
    obtain ⟨d,hn,hd⟩ := hh
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hd
    obtain ⟨hx,hxd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyd⟩ := Finset.mem_filter.mp hy
    exact loQuad B d x y hn hxy hx hy hxd hyd
private lemma loParity47 (v w : ℕ → ℕ)
    (h0 : v 0 = 7) (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hw : ((Finset.range 47).filter fun x => w x = 1).card = 7)
    (hv : ((Finset.range 47).filter fun x => v x = 0).card + 43 = 47)
    (hc : ∀ h ∈ Finset.range 47, (∑ x ∈ Finset.range 47, v x * v ((x+h) % 47)) =
        ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47)) :
    let B := Finset.univ.filter fun x : ZMod 47 => w x.val = 1
    let H := Finset.univ.filter fun x : ZMod 47 => v x.val = 0
    B.card = 7 ∧ H.card = 4 ∧ ∀ z, decide (loD B z % 2=1) = !decide (loD H z % 2=1) := by
  intro B H
  have hB : B.card = 7 := by
    rw [← hw,Finset.card_filter,Finset.card_filter]
    exact loVal (fun i => if w i = 1 then 1 else 0)
  have hH : H.card +43=47 := by
    rw [Finset.card_filter] at hv
    rw [Finset.card_filter,loVal (fun i => if v i = 0 then 1 else 0)]
    exact hv
  let j := fun x : ZMod 47 => if x ∈ H then (1:ZMod 2) else 0
  have hBW (x : ZMod 47) : (w x.val : ZMod 2) = if x ∈ B then 1 else 0 := by
    have ha := h2 x.val (Finset.mem_range.mpr x.val_lt)
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
    generalize w x.val = t at *
    interval_cases t <;> norm_num; decide
  have hHV (x : ZMod 47) : (v x.val : ZMod 2) = 1+j x := by
    simp only [j,H,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hz : x.val = 0
    · rw [hz,h0];decide
    have ha := h1 x.val (Finset.mem_range.mpr x.val_lt) hz
    generalize v x.val = t at *
    interval_cases t <;> norm_num; decide
  refine ⟨hB,by omega,?_⟩
  intro z
  have he := hc z.val (Finset.mem_range.mpr z.val_lt)
  rw [← loVal (n:=47), ← loVal (n:=47)] at he
  have hp := congrArg (fun m : ℕ => (m:ZMod 2)) he
  simp only [Nat.cast_sum, Nat.cast_mul, ← ZMod.val_add, hBW,hHV, ← loBX B z] at hp
  have hh : (loD H z: ZMod 2) = ∑ x : ZMod 47, j x * j (x+z) := loBX H z
  have hu : (∑ x : ZMod 47, j (x+z)) = ∑ x : ZMod 47, j x :=
    Equiv.sum_comp (Equiv.addRight z) j
  simp only [add_mul,mul_add,one_mul,mul_one,Finset.sum_add_distrib,← hh,hu] at hp
  have hn' : (∑ _ : ZMod 47, (1:ZMod 2)) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    decide
  rw [hn'] at hp
  have ht : ∀ a b t : ZMod 2, (1+t)+(t+a)=b → decide (b.val=1) = !decide (a.val=1) := by decide
  simpa only [ZMod.val_natCast] using ht _ _ _ hp


private lemma loMerge (S H : Finset (ZMod 47)) (m d f : ℕ)
    (hd : ∀ i, 1 ≤ i → i ≤ 23 → d.testBit i = decide (loD S i % 2 = 1))
    (hf : ∀ i, 1 ≤ i → i ≤ 23 → f.testBit i = decide (loD H i % 2 = 1))
    (hp : ∀ i : ZMod 47, decide (loD S i % 2=1) = !decide (loD H i % 2=1))
    (hc : loCond m d = true)
    (hh : loFilter ((f >>> 1) &&& 8388607) = true) : loList m = true := by
  have he : (((d >>> 1) &&& 8388607) ^^^ 8388607) = ((f >>> 1) &&& 8388607) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (8388607:ℕ)=2^23-1 by rfl]
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 23
    · simp only [hd (1+i) (by omega) (by omega),hf (1+i) (by omega) (by omega),hp,hi,decide_true]
      simp
    · simp [hi]
  simp only [loCond,he,hh,Bool.not_true,Bool.false_or] at hc
  exact hc

private lemma loLink (w : ℕ → ℕ) (A D : ZMod 47) :
    ((Finset.range 47).filter fun x => w ((A.val+((A+D).val+47-A.val)*x) % 47) = 1) =
    (loMove (Finset.univ.filter fun i : ZMod 47 => w i.val=1) A D).image ZMod.val := by
  ext i
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨hi,hw⟩
    refine ⟨i,?_,ZMod.val_natCast_of_lt hi⟩
    rw [loMmem,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have h := loNat A.val (A+D).val A.val_lt i
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_sub_cancel_left] at h
    rw [← h,ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]
    exact hw
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.val_lt,?_⟩
    rw [loMmem,Finset.mem_filter] at hx
    have h := congrArg ZMod.val (loNat A.val (A+D).val A.val_lt x.val)
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_sub_cancel_left,
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))] at h
    rw [h]
    exact hx.2

lemma lo47 (v w : ℕ → ℕ) (hv : (∑ x ∈ Finset.range 47, v x)=49)
    (hw : (∑ x ∈ Finset.range 47, w x)=49) (h0 : v 0 = 7)
    (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v x * v ((x+h) % 47) =
      ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47))
    :
    ∃ a b : ℕ, a < 47 ∧ b < 47 ∧ a ≠ b ∧
      ((Finset.range 47).filter fun x => w ((a+(b+47-a)*x) % 47) = 1) ∈
      ({{0,1,2,3,8,17,37},{0,1,2,4,27,36,41},{0,1,2,6,9,19,33},
        {0,1,2,6,9,21,31},{0,1,2,6,13,20,23}} : Finset (Finset ℕ)) := by
  have hBcheck : ∀ t ∈ loRat, loRunB t = true := by
    intro t ht
    simp only [loRat,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact loAll1
    · exact loAll2
    · exact loAll3
    · exact loAll4
    · exact loAll5
    · exact loAll6
    · exact loAll7
    · exact loAll9
    · exact loAll10
    · exact loAll11
    · exact loAll13
    · exact loAll15
  have hHcheck := loAllH
  have hsid := lo47NoSidon
  obtain ⟨hW,hV⟩ := count161 47 v w (by decide) hv hw h0 h1 h2 (hc 0 (by decide))
  let B := Finset.univ.filter fun x : ZMod 47 => w x.val=1
  let H := Finset.univ.filter fun x : ZMod 47 => v x.val=0
  obtain ⟨h7,h4,hp⟩ := loParity47 v w h0 h1 h2 hW hV hc
  obtain ⟨a,z,t,ht,hz,ha,haz,hat,hatt⟩ := loShape B h7 hsid
  obtain ⟨ht',ht''⟩ := (show ∀ t ∈ loRat, 1 ≤ t ∧ t ≤ 15 by decide) t ht
  let S := loMove B a z
  have hs : S.card = 7 := (loMcard B a z hz).trans h7
  obtain ⟨m,d,hm,hb,hd⟩ := loB S hs (by simpa [S,loMmem] using ha)
    (by simpa [S,loMmem] using haz) t ht' ht'' ((loMmem _ _ _ _).mpr hat)
    (by simpa [S,loMmem,mul_add,← add_assoc] using hatt) (hBcheck t ht)
  obtain ⟨b,hbb⟩ := Finset.card_pos.mp (show 0 < H.card by rw [show H.card=4 from h4]; decide)
  let T := loMove H b z
  have hh : T.card=4 := (loMcard H b z hz).trans h4
  obtain ⟨f,hf,hft⟩ := loH T hh (by simpa [T,loMmem] using hbb) hHcheck
  have hp' : ∀ i : ZMod 47, decide (loD S i % 2=1) = !decide (loD T i % 2=1) := by
    intro i
    rw [show loD S i = loD B (z*i) from loMd _ _ _ hz i,
      show loD T i = loD H (z*i) from loMd _ _ _ hz i]
    exact hp _
  obtain ⟨c,u,hu,r,hr⟩ := loRead S hs m hb (loMerge S T m d f hd hft hp' hm hf)
  let A := a+z*c
  let D := z*u
  have hm' : loMove S c u = loMove B A D := by
    ext i
    simp only [S,A,D,loMmem,mul_add,add_assoc,mul_assoc]
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  refine ⟨A.val,(A+D).val,A.val_lt,(A+D).val_lt,?_,?_⟩
  · intro e
    have ee : A = A+D := ZMod.val_injective 47 e
    exact mul_ne_zero hz hu (add_left_cancel (show A+D=A+0 by rw [← ee,add_zero]))
  · rw [loLink,← hm',hr]
    unfold loBalls
    split <;> decide +kernel
